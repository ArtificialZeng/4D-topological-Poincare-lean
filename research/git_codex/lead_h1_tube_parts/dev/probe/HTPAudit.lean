import HTPCenterNormal
import HTPRadialPatch
import Lean

/-! Throwing audit. T1 has the frozen type; T2a/T2b are explicitly still open.
Every owned declaration and its complete constant closure are checked. -/
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ha_flowRegularityTarget U)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved T1 expected type"
    let info ← getConstInfo `Poincare4D.H1.Handle.ha_flowRegularityTarget_holds
    unless ← Meta.isDefEq info.type expected do throwError "T1 exact frozen type mismatch"
  liftIO <| IO.println "T1_EXACT_FROZEN_TYPE PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name :=
    #[`HTPFlow, `HTPCenter, `HTPCenterNormal, `HTPRadial, `HTPRadialPatch]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`Poincare4D.H1.Handle.ha_centerChartTarget,
      `Poincare4D.H1.Handle.ha_radialFieldTarget] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen open target is not a definition: {n}"
    if (env.find? (n.appendAfter "_holds")).isSome then
      throwError "Unexpected unreviewed target proof: {n}_holds"
  liftIO <| IO.println "T2a_T2b_STILL_OPEN PASS"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Owned axioms rejected: {n}: {axs}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println s!"AUDIT_MODULE_CONSTANTS {counts.getD env.mainModule 0}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown constant in closure of {root}: {name}"
      unless seen.contains name do
        seen := seen.insert name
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
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

end Poincare4D.H1.Handle
