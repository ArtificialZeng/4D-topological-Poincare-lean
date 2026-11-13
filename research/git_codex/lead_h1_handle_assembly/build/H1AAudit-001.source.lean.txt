import H1AChain
import Lean

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

#print axioms handleCollarTarget_holds
#print axioms ht_oneCoreTubularTarget_holds
#print axioms handleTubularTarget_holds_unconditional
#print axioms handleNeatTargetR2_of_normalForm

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type {n}"
      let ci ← getConstInfo n
      unless ← Meta.isDefEq ci.type expected do throwError "Exact type mismatch {n}"
    check `Poincare4D.H1.Handle.handleCollarTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, handleCollarTarget U))
    check `Poincare4D.H1.Handle.ht_oneCoreTubularTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, ht_oneCoreTubularTarget U))
    check `Poincare4D.H1.Handle.handleTubularTarget_holds_unconditional
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, handleTubularTarget U))
    check `Poincare4D.H1.Handle.handleModelExistsTargetR21_of_normalForm
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        handleNormalFormTarget U → handleModelExistsTargetR21 U))
    check `Poincare4D.H1.Handle.handleNeatTargetR2_attach_of_normalForm
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        handleNormalFormTarget U → handleNeatTargetR2 U .attach))
    check `Poincare4D.H1.Handle.handleNeatTargetR2_of_normalForm
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        handleNormalFormTarget U → ∀ mode, handleNeatTargetR2 U mode))
    check `Poincare4D.H1.Handle.handleTubularTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ht_singleSiteTubularTarget U → handleTubularTarget U))
    check `Poincare4D.H1.Handle.HM.modelRetractTarget_holds (← `(modelRetractTarget))
  liftIO <| IO.println "EXACT_SIX_TYPES_CLOSED_HA0A_HA0B PASS"
  let env := (← getEnv).setExporting false
  let provenance : Array (Name × Name) := #[
    (`Poincare4D.H1.Handle.handleCollarTarget, `H1HandleTargetR21),
    (`Poincare4D.H1.Handle.handleTubularTarget, `H1HandleTargetR21),
    (`Poincare4D.H1.Handle.handleNormalFormTarget, `H1HandleTargetR21),
    (`Poincare4D.H1.Handle.ht_oneCoreTubularTarget, `HTCollar),
    (`Poincare4D.H1.Handle.hcCompactLevelCollarsTarget, `HCCollar),
    (`Poincare4D.H1.Handle.handleCollarTarget_holds_of_compactLevelCollars, `HCCollar),
    (`Poincare4D.H1.Handle.hcCompactLevelCollarsTarget_holds, `HLFMain),
    (`Poincare4D.H1.Handle.ha_flowRegularityTarget_holds, `HTPFlow),
    (`Poincare4D.H1.Handle.ha_centerChartTarget_holds, `HTP2Center),
    (`Poincare4D.H1.Handle.ha_radialFieldTarget_holds, `HTP2Radial),
    (`Poincare4D.H1.Handle.ha_shrinkTubeTarget_holds, `HTAShrink),
    (`Poincare4D.H1.Handle.ha_adaptTubeTarget_holds, `HTAAdapt),
    (`Poincare4D.H1.Handle.ht_oneCoreTubularTarget_of_parts, `HA4Tube),
    (`Poincare4D.H1.Handle.handleTubularTarget_iff_oneCore, `HTEquivalence),
    (`Poincare4D.H1.Handle.handleTubularTarget_holds, `HTMain),
    (`Poincare4D.H1.Handle.handleNeatModelTargetR21_holds, `HMNeatR21),
    (`Poincare4D.H1.Handle.HM.modelRetractTarget_holds, `HMRetract2),
    (`Poincare4D.H1.Handle.handleGlueTarget_holds, `HGMain),
    (`Poincare4D.H1.Handle.handleModelExistsTargetR21_of_split, `H1HandleReduceR21),
    (`Poincare4D.H1.Handle.handleNeatTargetR2_attach_of_splitR21, `H1HandleReduceR21),
    (`Poincare4D.H1.Handle.handleNeatTargetR2_of_attach, `H1HandleReduceR2),
    (`Poincare4D.H1.Handle.handleCollarTarget_holds, `H1ASuppliers),
    (`Poincare4D.H1.Handle.ht_oneCoreTubularTarget_holds, `H1ASuppliers),
    (`Poincare4D.H1.Handle.handleTubularTarget_holds_unconditional, `H1ASuppliers),
    (`Poincare4D.H1.Handle.handleModelExistsTargetR21_of_normalForm, `H1AChain),
    (`Poincare4D.H1.Handle.handleNeatTargetR2_attach_of_normalForm, `H1AChain),
    (`Poincare4D.H1.Handle.handleNeatTargetR2_of_normalForm, `H1AChain)]
  for (n, expected) in provenance do
    let some _ := env.find? n | throwError "Unknown provenance constant {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Unknown provenance module {n}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == expected do throwError "Provenance mismatch {n} expected {expected} actual {actual}"
    liftIO <| IO.println s!"PROVENANCE {n} {actual} PASS"
  let modules : Array Name := #[`H1ASuppliers, `H1AChain]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if modules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected {n}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in modules do
    unless counts.getD m 0 == 3 do throwError "Expected exactly three assembly declarations in {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0} PASS"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown closure constant of {root} {name}"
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
          unless allowed.contains name do throwError "Rejected closure axiom {name}"
          axioms := axioms.insert name
        | _ => pure ()
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size} ROOTS {roots.size} AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

end Poincare4D.H1.Handle
