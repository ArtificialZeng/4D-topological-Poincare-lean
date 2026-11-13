import HTPCenterNormal
import HTPRadialPatch
import HTP2RadialSection
import HTP2RadialInChart
import HTP2RadialGlue
import HTP2RadialInterior
import HTP2RadialHalf
import HTP2Radial
import HTP2CenterInterior
import HTP2CenterCoordinates
import HTP2CenterSplit
import HTP2EndProduct
import HTP2EndTop
import HTP2CenterSubtype
import HTP2CenterHalfTransfer
import HTP2CenterHalf
import HTP2Center
import Lean

/-! Cumulative throwing audit: exact frozen T1, T2a, T2b types, all owned declarations,
and their complete constant closure. Only the standard three axioms are allowed. -/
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
    #[`HTPFlow, `HTPCenter, `HTPCenterNormal, `HTPRadial, `HTPRadialPatch, `HTP2RadialSection, `HTP2RadialInChart, `HTP2RadialGlue, `HTP2RadialInterior, `HTP2RadialHalf, `HTP2Radial, `HTP2CenterInterior, `HTP2CenterCoordinates, `HTP2CenterSplit, `HTP2EndProduct, `HTP2EndTop, `HTP2CenterSubtype, `HTP2CenterHalfTransfer, `HTP2CenterHalf, `HTP2Center]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftTermElabM do
    let expected ← Term.elabTerm
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ha_radialFieldTarget U)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved T2b type"
    let info ← getConstInfo `Poincare4D.H1.Handle.ha_radialFieldTarget_holds
    unless ← Meta.isDefEq info.type expected do throwError "T2b exact frozen type mismatch"
  liftIO <| IO.println "T2b_EXACT_FROZEN_TYPE PASS"
  liftTermElabM do
    let expected ← Term.elabTerm
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ha_centerChartTarget U)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved T2a type"
    let info ← getConstInfo `Poincare4D.H1.Handle.ha_centerChartTarget_holds
    unless ← Meta.isDefEq info.type expected do throwError "T2a exact frozen type mismatch"
  liftIO <| IO.println "T2a_EXACT_FROZEN_TYPE PASS"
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
