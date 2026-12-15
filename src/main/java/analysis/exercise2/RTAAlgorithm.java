package analysis.exercise2;

import analysis.CallGraph;
import analysis.Edge;
import analysis.exercise1.CHAAlgorithm;
import java.util.ArrayDeque;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import javax.annotation.Nonnull;
import sootup.core.jimple.common.expr.AbstractInvokeExpr;
import sootup.core.jimple.common.expr.JInterfaceInvokeExpr;
import sootup.core.jimple.common.expr.JNewExpr;
import sootup.core.jimple.common.expr.JSpecialInvokeExpr;
import sootup.core.jimple.common.expr.JStaticInvokeExpr;
import sootup.core.jimple.common.expr.JVirtualInvokeExpr;
import sootup.core.jimple.common.ref.JStaticFieldRef;
import sootup.core.jimple.common.stmt.JAssignStmt;
import sootup.core.jimple.common.stmt.Stmt;
import sootup.core.model.SootMethod;
import sootup.core.signatures.FieldSignature;
import sootup.core.signatures.MethodSignature;
import sootup.core.typehierarchy.TypeHierarchy;
import sootup.core.types.ClassType;
import sootup.java.core.JavaSootClass;
import sootup.java.core.JavaSootMethod;
import sootup.java.core.views.JavaView;

public class RTAAlgorithm extends CHAAlgorithm {

  @Nonnull
  @Override
  protected String getAlgorithm() {
    return "RTA";
  }

  @Override
  protected void populateCallGraph(@Nonnull JavaView view, @Nonnull CallGraph cg) {
    Analysis analysis = new Analysis(view, cg);
    getEntryPoints(view).forEach(entry -> {
      analysis.enqueue(entry);
      if (view.getMethod(entry).filter(SootMethod::isStatic).isPresent()) {
        analysis.addInitializers(entry, entry.getDeclClassType());
      }
    });
    analysis.run();
  }

  private static final class Analysis {
    private final JavaView view;
    private final CallGraph graph;
    private final TypeHierarchy hierarchy;
    private final Deque<MethodSignature> worklist = new ArrayDeque<>();
    private final Set<ClassType> instantiatedTypes = new HashSet<>();
    private final Map<ClassType, Set<ClassType>> compatibleReceivers = new HashMap<>();
    private final Map<ClassType, Set<Edge<MethodSignature, MethodSignature>>> virtualCalls =
        new HashMap<>();

    private Analysis(JavaView view, CallGraph graph) {
      this.view = view;
      this.graph = graph;
      this.hierarchy = view.getTypeHierarchy();
    }

    private void run() {
      while (!worklist.isEmpty()) {
        MethodSignature caller = worklist.removeFirst();
        view.getMethod(caller).filter(SootMethod::hasBody).ifPresent(method -> {
          for (Stmt stmt : method.getBody().getStmts()) {
            if (stmt instanceof JAssignStmt && ((JAssignStmt) stmt).getRightOp() instanceof JNewExpr) {
              ClassType allocatedType = ((JNewExpr) ((JAssignStmt) stmt).getRightOp()).getType();
              recordAllocation(allocatedType);
              addInitializers(caller, allocatedType);
            }
            if (stmt.containsFieldRef() && stmt.getFieldRef() instanceof JStaticFieldRef) {
              FieldSignature field = stmt.getFieldRef().getFieldSignature();
              ClassType owner = fieldOwner(field.getDeclClassType(), field)
                  .orElse(field.getDeclClassType());
              addInitializers(caller, owner);
            }
            if (stmt.containsInvokeExpr()) {
              recordCall(caller, stmt.getInvokeExpr());
            }
          }
        });
      }
    }

    private void recordCall(MethodSignature caller, AbstractInvokeExpr invoke) {
      MethodSignature called = invoke.getMethodSignature();
      if (invoke instanceof JVirtualInvokeExpr || invoke instanceof JInterfaceInvokeExpr) {
        ClassType declaredType = called.getDeclClassType();
        Edge<MethodSignature, MethodSignature> site = new Edge<>(caller, called);
        if (virtualCalls.computeIfAbsent(declaredType, key -> new HashSet<>()).add(site)) {
          for (ClassType receiver : compatibleReceivers.getOrDefault(
              declaredType, Collections.emptySet())) {
            addVirtualTarget(site, receiver);
          }
        }
      } else if (invoke instanceof JStaticInvokeExpr || invoke instanceof JSpecialInvokeExpr) {
        MethodSignature target = ("<init>".equals(called.getName())
                ? view.getMethod(called)
                : resolveDirect(called))
            .map(SootMethod::getSignature)
            .orElse(called);
        addEdge(caller, target);
        if (invoke instanceof JStaticInvokeExpr) {
          addInitializers(caller, target.getDeclClassType());
        }
      }
    }

    private void recordAllocation(ClassType allocatedType) {
      if (!instantiatedTypes.add(allocatedType)) {
        return;
      }
      Stream.concat(classLineage(allocatedType), interfacesOf(allocatedType))
          .distinct()
          .forEach(declaredType -> {
            compatibleReceivers.computeIfAbsent(declaredType, key -> new HashSet<>())
                .add(allocatedType);
            for (Edge<MethodSignature, MethodSignature> site :
                virtualCalls.getOrDefault(declaredType, Collections.emptySet())) {
              addVirtualTarget(site, allocatedType);
            }
          });
    }

    private void addVirtualTarget(Edge<MethodSignature, MethodSignature> site, ClassType receiver) {
      MethodSignature called = site.target;
      Optional<JavaSootMethod> implementation = classLineage(receiver)
          .map(type -> methodAt(type, called))
          .filter(Optional::isPresent)
          .map(Optional::get)
          .filter(method -> !method.isPrivate() && !method.isStatic())
          .findFirst();
      if (!implementation.isPresent()) {
        implementation = defaultMethod(receiver, called);
      }
      if (implementation.isPresent()) {
        implementation.filter(method -> !method.isAbstract())
            .ifPresent(method -> addEdge(site.source, method.getSignature()));
      } else if (!view.getClass(called.getDeclClassType()).isPresent()) {
        addEdge(site.source, called);
      }
    }

    private Optional<JavaSootMethod> resolveDirect(MethodSignature called) {
      ClassType owner = called.getDeclClassType();
      Optional<JavaSootMethod> method = classLineage(owner)
          .map(type -> methodAt(type, called))
          .filter(Optional::isPresent)
          .map(Optional::get)
          .findFirst();
      return method.isPresent() ? method : defaultMethod(owner, called);
    }

    private Optional<JavaSootMethod> defaultMethod(ClassType receiver, MethodSignature called) {
      Set<JavaSootMethod> declarations = interfacesOf(receiver)
          .map(type -> methodAt(type, called))
          .filter(Optional::isPresent)
          .map(Optional::get)
          .filter(method -> !method.isPrivate() && !method.isStatic())
          .collect(Collectors.toSet());
      return declarations.stream()
          .filter(method -> !method.isAbstract())
          .filter(method -> declarations.stream().noneMatch(other ->
              interfacesOf(other.getSignature().getDeclClassType())
                  .anyMatch(method.getSignature().getDeclClassType()::equals)))
          .findFirst();
    }

    private Optional<JavaSootMethod> methodAt(ClassType owner, MethodSignature called) {
      return view.getMethod(view.getIdentifierFactory()
          .getMethodSignature(owner, called.getSubSignature()));
    }

    private Stream<ClassType> classLineage(ClassType type) {
      return Stream.concat(Stream.of(type),
          hierarchy.contains(type) ? hierarchy.superClassesOf(type) : Stream.empty());
    }

    private Stream<ClassType> interfacesOf(ClassType type) {
      return hierarchy.contains(type) ? hierarchy.implementedInterfacesOf(type) : Stream.empty();
    }

    private Optional<ClassType> fieldOwner(ClassType type, FieldSignature field) {
      Optional<JavaSootClass> candidate = view.getClass(type);
      if (!candidate.isPresent()) {
        return Optional.empty();
      }
      JavaSootClass cls = candidate.get();
      if (cls.getField(field.getSubSignature()).isPresent()) {
        return Optional.of(type);
      }
      for (ClassType parent : cls.getInterfaces()) {
        Optional<ClassType> owner = fieldOwner(parent, field);
        if (owner.isPresent()) {
          return owner;
        }
      }
      return cls.getSuperclass().flatMap(parent -> fieldOwner(parent, field));
    }

    private void addInitializers(MethodSignature caller, ClassType type) {
      Optional<JavaSootClass> owner = view.getClass(type);
      if (!owner.isPresent()) {
        return;
      }
      Stream<ClassType> initialized = owner.get().isInterface() ? Stream.of(type)
          : Stream.concat(classLineage(type), interfacesOf(type).filter(this::declaresDefaultMethod));
      initialized.forEach(initializedType -> {
        MethodSignature initializer = view.getIdentifierFactory().getMethodSignature(
            initializedType, "<clinit>", "void", Collections.emptyList());
        if (!caller.equals(initializer) && view.getMethod(initializer).isPresent()) {
          addEdge(caller, initializer);
        }
      });
    }

    private boolean declaresDefaultMethod(ClassType type) {
      return view.getClass(type).map(iface -> iface.getMethods().stream()
          .anyMatch(method -> !method.isAbstract() && !method.isStatic() && !method.isPrivate()))
          .orElse(false);
    }

    private void enqueue(MethodSignature method) {
      if (!graph.hasNode(method)) {
        graph.addNode(method);
        worklist.addLast(method);
      }
    }

    private void addEdge(MethodSignature caller, MethodSignature target) {
      enqueue(target);
      if (!graph.hasEdge(caller, target)) {
        graph.addEdge(caller, target);
      }
    }
  }
}
