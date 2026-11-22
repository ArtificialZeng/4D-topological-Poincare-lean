import ARCAssembly
import Lean

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      let ci ← getConstInfo n
      unless ← Meta.isDefEq ci.type expected do
        throwError "Exact type mismatch for {n}: {ci.type}"
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected a theorem: {n}"
    check ``assemblyTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, AssemblyTarget U))
    check ``arcSiteLeaf_of_connector
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ConnectorTarget U → ArcSiteLeaf U))
    check ``i2GeometryW_of_connector
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ConnectorTarget U → i2GeometryW R))
    check ``arcSiteLeaf_of_connector_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
    check ``targetEndTrace_regular
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
        {A : ArcRequest X} {N : NeatFrontier U X} (C : TargetCollar N A),
        ∃ J : Set ℝ, IsOpen J ∧ (1:ℝ) ∈ J ∧
          ContMDiffOn 𝓘(ℝ) nativeModel ∞ (realAmbient (targetEndTrace C)) J ∧
          mfderiv 𝓘(ℝ) nativeModel (realAmbient (targetEndTrace C)) 1 ≠ 0))
  let env := (← getEnv).setExporting false
  for (caller, suppliers) in #[
      (``Assembly.joined_regular, #[``smooth_glue, ``targetEndTrace_regular]),
      (``Assembly.joined_injective, #[``injective_glue, ``Connector.intersection]),
      (``arcSiteLeaf_of_connector, #[``arcSiteLeaf_of_connector_assembly, ``assemblyTarget_holds]),
      (``i2GeometryW_of_connector, #[``i2GeometryW_of_arc, ``arcSiteLeaf_of_connector])] do
    let some body := (env.find? caller).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body: {caller}"
    let constants := body.getUsedConstants
    for supplier in suppliers do
      unless constants.contains supplier do
        throwError "Missing direct supplier {supplier} in {caller}"
  logInfo "Exact types and original supplier applications verified"

  let owned : Array Name := #[`ARCAssemblyTarget, `ARCAssemblyParameter, `ARCAssemblyJoin, `ARCAssembly]
  let mut counts : Std.HashMap Name Nat := {}
  let mut roots : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected owned declaration: {n}"
        counts := counts.insert m (counts.getD m 0 + 1)
        roots := roots.push n
  for m in owned do
    let count := counts.getD m 0
    if count == 0 then throwError "Missing owned module: {m}"
    logInfo m!"OWNED_MODULE {m} declarations={count}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut pending := roots.toList
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    unless seen.contains n do
      let some ci := env.find? n | throwError "Unresolved dependency: {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial dependency: {n}"
      seen := seen.insert n
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some value := ci.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo v => pending := v.all ++ v.ctors ++ pending
      | .ctorInfo v => pending := v.induct :: pending
      | .recInfo v =>
        pending := v.all ++ pending
        for rule in v.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "Unexpected transitive axiom: {n}"
        axioms := axioms.insert n
      | _ => pure ()
  logInfo m!"ARCAssemblyAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

#print axioms assemblyTarget_holds
#print axioms arcSiteLeaf_of_connector
#print axioms i2GeometryW_of_connector

end Poincare4D.H1.Handle.H1I2.ARCTransport
