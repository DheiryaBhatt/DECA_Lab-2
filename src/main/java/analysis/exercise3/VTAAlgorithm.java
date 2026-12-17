package analysis.exercise3;

import analysis.CallGraph;
import analysis.CallGraphAlgorithm;
import analysis.exercise1.CHAAlgorithm;
import java.util.*;
import java.util.stream.Collectors;
import javax.annotation.Nonnull;
import org.graphstream.algorithm.TarjanStronglyConnectedComponents;
import org.graphstream.graph.Graph;
import org.graphstream.graph.Node;
import org.graphstream.graph.implementations.MultiGraph;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import sootup.core.jimple.basic.Local;
import sootup.core.jimple.basic.Value;
import sootup.core.jimple.common.expr.AbstractInstanceInvokeExpr;
import sootup.core.jimple.common.expr.AbstractInvokeExpr;
import sootup.core.jimple.common.expr.JCastExpr;
import sootup.core.jimple.common.expr.JInterfaceInvokeExpr;
import sootup.core.jimple.common.expr.JNewExpr;
import sootup.core.jimple.common.expr.JVirtualInvokeExpr;
import sootup.core.jimple.common.ref.JFieldRef;
import sootup.core.jimple.common.ref.JParameterRef;
import sootup.core.jimple.common.ref.JThisRef;
import sootup.core.jimple.common.stmt.JAssignStmt;
import sootup.core.jimple.common.stmt.JIdentityStmt;
import sootup.core.jimple.common.stmt.JReturnStmt;
import sootup.core.jimple.common.stmt.Stmt;
import sootup.core.signatures.MethodSignature;
import sootup.core.signatures.MethodSubSignature;
import sootup.core.types.ClassType;
import sootup.core.types.UnknownType;
import sootup.java.core.JavaSootMethod;
import sootup.java.core.views.JavaView;

public class VTAAlgorithm extends CallGraphAlgorithm {

  private final Logger log = LoggerFactory.getLogger("VTA");

  /**
   * TypeAssignmentGraph identifies nodes by object identity, so every node must always be
   * represented by the same object. We use a synthetic Local named after a unique key, e.g.
   * "local:<method>#r0". (Local#equals compares names, so nodes of different methods stay apart.)
   */
  private final Map<String, Value> nodes = new HashMap<>();

  private ChaResolver cha;
  private TypeAssignmentGraph tag;

  @Nonnull
  @Override
  protected String getAlgorithm() {
    return "VTA";
  }

  @Override
  protected void populateCallGraph(@Nonnull JavaView view, @Nonnull CallGraph cg) {
    nodes.clear();

    // 1. Initialise with CHA: it gives us the possible callees of every call site.
    cha = new ChaResolver();
    cha.constructCallGraph(view);

    // 2. Build the type assignment graph over all methods.
    tag = new TypeAssignmentGraph();
    view.getClasses().stream()
        .flatMap(c -> c.getMethods().stream())
        .filter(JavaSootMethod::hasBody)
        .forEach(this::addMethodToGraph);

    // 3. Propagate the allocated types through the graph.
    propagate();

    // 4. Build the call graph, keeping only targets that match the receiver's types.
    Deque<MethodSignature> worklist = new ArrayDeque<>();
    getEntryPoints(view)
        .forEach(
            entry -> {
              if (!cg.hasNode(entry)) {
                cg.addNode(entry);
                worklist.add(entry);
              }
            });

    while (!worklist.isEmpty()) {
      MethodSignature caller = worklist.poll();
      Optional<JavaSootMethod> method = view.getMethod(caller);
      if (!method.isPresent() || !method.get().hasBody()) continue;

      for (Stmt stmt : method.get().getBody().getStmts()) {
        if (!stmt.containsInvokeExpr()) continue;
        for (MethodSignature callee : resolve(view, caller, stmt.getInvokeExpr())) {
          if (!cg.hasNode(callee)) {
            cg.addNode(callee);
            worklist.add(callee);
          }
          if (!cg.hasEdge(caller, callee)) {
            cg.addEdge(caller, callee);
          }
        }
      }
    }
  }

  /** CHA targets, restricted to the types reaching the receiver for virtual/interface calls. */
  private Set<MethodSignature> resolve(
      JavaView view, MethodSignature caller, AbstractInvokeExpr invoke) {
    Set<MethodSignature> chaTargets = cha.targetsOf(view, invoke);
    if (!(invoke instanceof JVirtualInvokeExpr || invoke instanceof JInterfaceInvokeExpr)) {
      return chaTargets; // static and special calls have a single target
    }

    Value receiver = node(caller, ((AbstractInstanceInvokeExpr) invoke).getBase());
    Set<MethodSignature> targets = new HashSet<>();
    if (!tag.containsNode(receiver)) return targets;

    MethodSubSignature subSig = invoke.getMethodSignature().getSubSignature();
    for (ClassType type : tag.getNodeTags(receiver)) {
      MethodSignature impl = cha.implementationIn(view, type, subSig);
      if (impl != null && chaTargets.contains(impl)) {
        targets.add(impl);
      }
    }
    return targets;
  }

  // ---------------------------------------------------------------------------------------------
  // Type assignment graph
  // ---------------------------------------------------------------------------------------------

  private void addMethodToGraph(JavaSootMethod method) {
    MethodSignature sig = method.getSignature();
    for (Stmt stmt : method.getBody().getStmts()) {
      if (stmt instanceof JIdentityStmt) {
        // r1 := @parameter0  /  r0 := @this
        JIdentityStmt id = (JIdentityStmt) stmt;
        Value target = node(sig, id.getLeftOp());
        if (id.getRightOp() instanceof JParameterRef) {
          addFlow(paramNode(sig, ((JParameterRef) id.getRightOp()).getIndex()), target);
        } else if (id.getRightOp() instanceof JThisRef) {
          addFlow(thisNode(sig), target);
        }

      } else if (stmt instanceof JAssignStmt) {
        JAssignStmt assign = (JAssignStmt) stmt;
        Value target = node(sig, assign.getLeftOp());
        Value right = assign.getRightOp();
        if (right instanceof JNewExpr) {
          // x = new C: the only place where types enter the graph
          tag.addNode(target);
          tag.tagNode(target, ((JNewExpr) right).getType());
        } else if (right instanceof JCastExpr) {
          addFlow(node(sig, ((JCastExpr) right).getOp()), target);
        } else if (right instanceof AbstractInvokeExpr) {
          // x = foo(): whatever foo returns flows into x
          for (MethodSignature callee : cha.targetsOf(view, (AbstractInvokeExpr) right)) {
            addFlow(returnNode(callee), target);
          }
        } else {
          addFlow(node(sig, right), target);
        }

      } else if (stmt instanceof JReturnStmt) {
        addFlow(node(sig, ((JReturnStmt) stmt).getOp()), returnNode(sig));
      }

      if (stmt.containsInvokeExpr()) {
        // arguments flow into the parameters, the receiver into "this" of every possible callee
        AbstractInvokeExpr invoke = stmt.getInvokeExpr();
        for (MethodSignature callee : cha.targetsOf(view, invoke)) {
          for (int i = 0; i < invoke.getArgs().size(); i++) {
            addFlow(node(sig, invoke.getArgs().get(i)), paramNode(callee, i));
          }
          if (invoke instanceof AbstractInstanceInvokeExpr) {
            addFlow(node(sig, ((AbstractInstanceInvokeExpr) invoke).getBase()), thisNode(callee));
          }
        }
      }
    }
  }

  private void addFlow(Value source, Value target) {
    if (source == null || target == null || source == target) return;
    tag.addNode(source);
    tag.addNode(target);
    tag.addEdge(source, target);
  }

  /** Graph node for a local or a field (fields: one node per field); null for anything else. */
  private Value node(MethodSignature method, Value value) {
    if (value instanceof Local) return node("local:" + method + "#" + ((Local) value).getName());
    if (value instanceof JFieldRef) return node("field:" + ((JFieldRef) value).getFieldSignature());
    return null;
  }

  private Value paramNode(MethodSignature method, int index) {
    return node("param:" + method + "#" + index);
  }

  private Value thisNode(MethodSignature method) {
    return node("this:" + method);
  }

  private Value returnNode(MethodSignature method) {
    return node("return:" + method);
  }

  private Value node(String key) {
    return nodes.computeIfAbsent(key, k -> new Local(k, UnknownType.getInstance()));
  }

  // ---------------------------------------------------------------------------------------------
  // Propagation
  // ---------------------------------------------------------------------------------------------

  /**
   * Pushes the types along the edges until nothing changes. Nodes in the same strongly connected
   * component always end up with the same types, so we propagate between whole components.
   */
  private void propagate() {
    tag.annotateScc();

    Map<Object, List<Value>> members = new HashMap<>();
    for (Value value : nodes.values()) {
      if (tag.containsNode(value)) {
        members.computeIfAbsent(tag.getSccIndex(value), k -> new ArrayList<>()).add(value);
      }
    }

    // start with the types of the allocation sites
    Map<Object, Set<ClassType>> sccTypes = new HashMap<>();
    for (Pair<Value, Set<ClassType>> tagged : tag.getTaggedNodes()) {
      sccTypes
          .computeIfAbsent(tag.getSccIndex(tagged.first), k -> new HashSet<>())
          .addAll(tagged.second);
    }

    Deque<Object> worklist = new ArrayDeque<>(sccTypes.keySet());
    while (!worklist.isEmpty()) {
      Object scc = worklist.poll();
      for (Value node : members.get(scc)) {
        for (Value successor : tag.getTargetsFor(node)) {
          Object succScc = tag.getSccIndex(successor);
          if (!succScc.equals(scc)
              && sccTypes.computeIfAbsent(succScc, k -> new HashSet<>()).addAll(sccTypes.get(scc))) {
            worklist.add(succScc);
          }
        }
      }
    }

    // write the result back onto the individual nodes
    sccTypes.forEach(
        (scc, types) -> members.get(scc).forEach(node -> types.forEach(t -> tag.tagNode(node, t))));

    if (Boolean.getBoolean("vta.draw")) {
      tag.draw(); // debugging aid, opens a window: run with -Dvta.draw=true
    }
  }

  /** Gives access to the class-hierarchy based resolution of our CHA implementation. */
  private static class ChaResolver extends CHAAlgorithm {
    Set<MethodSignature> targetsOf(JavaView view, AbstractInvokeExpr invoke) {
      return resolveTargets(view, invoke);
    }

    MethodSignature implementationIn(JavaView view, ClassType type, MethodSubSignature sub) {
      return findImplementation(view, type, sub);
    }
  }

  static class Pair<A, B> {
    final A first;
    final B second;

    public Pair(A first, B second) {
      this.first = first;
      this.second = second;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) return true;
      if (o == null || getClass() != o.getClass()) return false;

      Pair<?, ?> pair = (Pair<?, ?>) o;

      if (!Objects.equals(first, pair.first)) return false;
      return Objects.equals(second, pair.second);
    }

    @Override
    public int hashCode() {
      int result = first != null ? first.hashCode() : 0;
      result = 31 * result + (second != null ? second.hashCode() : 0);
      return result;
    }

    @Override
    public String toString() {
      return "(" + first + ", " + second + ')';
    }
  }

  /**
   * You can use this class to represent your type assignment graph. We do not use this data
   * structure in tests, so you are free to use something else. However, we use this data structure
   * in our solution and it instantly supports collapsing strong-connected components.
   */
  private class TypeAssignmentGraph {
    private final Graph graph;
    private final TarjanStronglyConnectedComponents tscc = new TarjanStronglyConnectedComponents();

    public TypeAssignmentGraph() {
      this.graph = new MultiGraph("tag");
    }

    private boolean containsNode(Value value) {
      return graph.getNode(createId(value)) != null;
    }

    private boolean containsEdge(Value source, Value target) {
      return graph.getEdge(createId(source) + "-" + createId(target)) != null;
    }

    private String createId(Value value) {
      if (value instanceof JFieldRef) return value.toString();
      return Integer.toHexString(System.identityHashCode(value));
    }

    public void addNode(Value value) {
      if (!containsNode(value)) {
        Node node = graph.addNode(createId(value));
        node.setAttribute("value", value);
        node.setAttribute("ui.label", value);
        node.setAttribute("tags", new HashSet<ClassType>());
      }
    }

    public void tagNode(Value value, ClassType classTag) {
      if (containsNode(value)) {
        getNodeTags(value).add(classTag);
      }
    }

    public Set<Pair<Value, Set<ClassType>>> getTaggedNodes() {
      return graph.getNodeSet().stream()
          .map(
              n -> new Pair<Value, Set<ClassType>>(n.getAttribute("value"), n.getAttribute("tags")))
          .filter(p -> p.second.size() > 0)
          .collect(Collectors.toSet());
    }

    public Set<ClassType> getNodeTags(Value val) {
      return graph.getNode(createId(val)).getAttribute("tags");
    }

    public void addEdge(Value source, Value target) {
      if (!containsEdge(source, target)) {
        Node sourceNode = graph.getNode(createId(source));
        Node targetNode = graph.getNode(createId(target));
        if (sourceNode == null || targetNode == null)
          log.error(
              "Could not find one of the nodes. Source: "
                  + sourceNode
                  + " - Target: "
                  + targetNode);
        graph.addEdge(createId(source) + "-" + createId(target), sourceNode, targetNode, true);
      }
    }

    public Set<Value> getTargetsFor(Value initialNode) {
      if (!containsNode(initialNode)) return Collections.emptySet();
      Node source = graph.getNode(createId(initialNode));
      Collection<org.graphstream.graph.Edge> edges = source.getLeavingEdgeSet();
      return edges.stream()
          .map(e -> (Value) e.getTargetNode().getAttribute("value"))
          .collect(Collectors.toSet());
    }

    /** Use this method to start the SCC computation. */
    public void annotateScc() {
      tscc.init(graph);
      tscc.compute();
    }

    /**
     * Retrieve the index assigned by the SCC algorithm
     *
     * @param value
     * @return
     */
    public Object getSccIndex(Value value) {
      if (!containsNode(value)) return null;
      return graph.getNode(createId(value)).getAttribute(tscc.getSCCIndexAttribute());
    }

    /** Use this method to inspect your type assignment graph */
    public void draw() {
      graph.display();
    }
  }
}
