package analysis.exercise1;

import analysis.CallGraph;
import analysis.CallGraphAlgorithm;

import java.util.*;
import javax.annotation.Nonnull;

import sootup.core.types.ClassType;
import sootup.java.core.JavaSootClass;
import sootup.core.model.SootMethod;
import sootup.core.signatures.MethodSignature;
import sootup.core.signatures.MethodSubSignature;
import sootup.core.jimple.common.expr.AbstractInvokeExpr;
import sootup.core.jimple.common.expr.JInterfaceInvokeExpr;
import sootup.core.jimple.common.expr.JVirtualInvokeExpr;
import sootup.java.core.views.JavaView;
import sootup.core.jimple.common.stmt.Stmt;
import sootup.java.core.JavaSootMethod;

public class CHAAlgorithm extends CallGraphAlgorithm {

    private final Map<ClassType, Set<ClassType>> directSubtypes = new HashMap<>();


    @Nonnull
    @Override
    protected String getAlgorithm() {
        return "CHA";
    }

    @Override
    protected void populateCallGraph(@Nonnull JavaView view, @Nonnull CallGraph cg) {
        buildClassHierarchy(view);

        Deque<MethodSignature> worklist = new ArrayDeque<>();
        getEntryPoints(view).forEach(entry -> {
            if (!cg.hasNode(entry)) {
                cg.addNode(entry);
                worklist.add(entry);
            }
        });

        while (!worklist.isEmpty()) {
            MethodSignature caller = worklist.poll();
            Optional<JavaSootMethod> callerMethod = view.getMethod(caller);
            if (!callerMethod.isPresent() || !callerMethod.get().hasBody()) {
                continue;
            }
            for (Stmt stmt : callerMethod.get().getBody().getStmts()) {
                if (!stmt.containsInvokeExpr()) {
                    continue;
                }
                AbstractInvokeExpr invoke = stmt.getInvokeExpr();
                for (MethodSignature callee : resolveTargets(view, invoke)) {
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

    protected void buildClassHierarchy(JavaView view) {
        directSubtypes.clear();
        for (JavaSootClass c : view.getClasses()) {
            ClassType type = c.getType();
            c.getSuperclass().ifPresent(sup -> addSubtype(sup, type));
            for (ClassType itf : c.getInterfaces()) {
                addSubtype(itf, type);
            }
        }
    }


    private void addSubtype(ClassType parent, ClassType child) {
        directSubtypes.computeIfAbsent(parent, k -> new HashSet<>()).add(child);
    }

    protected Set<ClassType> getSubtypesOf(ClassType type) {
        Set<ClassType> result = new HashSet<>();
        Deque<ClassType> todo = new ArrayDeque<>();
        todo.add(type);
        while (!todo.isEmpty()) {
            ClassType current = todo.poll();
            for (ClassType sub : directSubtypes.getOrDefault(current, Collections.emptySet())) {
                if (result.add(sub)) {
                    todo.add(sub);
                }
            }
        }

        return result;
    }

    protected MethodSignature findImplementation(
            JavaView view, ClassType start, MethodSubSignature subSignature) {
        Optional<? extends ClassType> current = Optional.of(start);
        while (current.isPresent()) {
            Optional<JavaSootClass> cls = view.getClass(current.get());
            if (!cls.isPresent()) {
                return null;
            }
            Optional<? extends SootMethod> m = cls.get().getMethod(subSignature);
            if (m.isPresent()) {
                return m.get().getSignature();
            }
            current = cls.get().getSuperclass();
        }
        return null;
    }
    protected Set<MethodSignature> resolveTargets(JavaView view, AbstractInvokeExpr invoke) {
        MethodSignature called = invoke.getMethodSignature();
        Set<MethodSignature> targets = new HashSet<>();

        if (invoke instanceof JVirtualInvokeExpr || invoke instanceof JInterfaceInvokeExpr) {
            // polymorphic: the declared type plus all of its subtypes
            ClassType declaredType = called.getDeclClassType();
            Set<ClassType> candidates = getSubtypesOf(declaredType);
            candidates.add(declaredType);
            for (ClassType candidate : candidates) {
                MethodSignature impl = findImplementation(view, candidate, called.getSubSignature());
                if (impl != null) {
                    targets.add(impl);
                }
            }
        } else {
            // static or special: exactly one target
            MethodSignature impl =
                    findImplementation(view, called.getDeclClassType(), called.getSubSignature());
            if (impl != null) {
                targets.add(impl);
            }
        }

        if (targets.isEmpty()) {
            // class not in our program (e.g. a Java library): keep the call as written
            targets.add(called);
        }
        return targets;
    }
}


