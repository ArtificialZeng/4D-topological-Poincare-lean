import HA4Tube
import Lean
/-! Throwing audit of HA1Mixed, HA2Statements, HA3Flow, HA3Collar, HA4Tube: exact types of the
terminals, open statements are definitions with no proof constant, every owned declaration is safe,
and the whole constant closure is known and uses only `propext`, `Classical.choice`, `Quot.sound`. -/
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
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "Exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.HandleSiteR2.placement_ne_mixed
      (← `(∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] {U : Opens P}
        {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode} (S : HandleSiteR2 X N mode)
        (s : Side), S.placement ≠ .mixed s))
    check `Poincare4D.H1.Handle.ht_oneCoreTubularTarget_iff_nonMixed
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ht_oneCoreTubularTarget U ↔ ha_oneCoreTubularNonMixed U))
    check `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget_of_levelField
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ha_levelFieldTarget U → hcCompactLevelCollarsTarget U))
    check `Poincare4D.H1.Handle.ht_oneCoreTubularTarget_of_parts
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ha_flowRegularityTarget U → ha_centerChartTarget U → ha_radialFieldTarget U →
        ha_shrinkTubeTarget U → ha_adaptTubeTarget U → ht_oneCoreTubularTarget U))
    check `Poincare4D.H1.Handle.handleCollar_and_tubular_of_parts
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ha_localLevelFieldTarget U → ha_glueLevelFieldTarget U → ha_flowRegularityTarget U →
        ha_centerChartTarget U → ha_radialFieldTarget U → ha_shrinkTubeTarget U →
        ha_adaptTubeTarget U → handleCollarTarget U ∧ handleTubularTarget U))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`HA1Mixed, `HA2Statements, `HA3Flow, `HA3Collar, `HA4Tube]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let ns : Name := `Poincare4D.H1.Handle
  let openStatements : Array Name := #[`ha_levelFieldTarget, `ha_localLevelFieldTarget,
    `ha_glueLevelFieldTarget, `ha_flowRegularityTarget, `ha_centerChartTarget,
    `ha_radialFieldTarget, `ha_shrinkTubeTarget, `ha_adaptTubeTarget,
    `hcCompactLevelCollarsTarget, `ht_oneCoreTubularTarget, `handleCollarTarget,
    `handleTubularTarget]
  for s in openStatements do
    match env.find? (ns ++ s) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Open statement is not an explicit definition: {s}"
    -- upstream `handleTubularTarget_holds` is a CONDITIONAL theorem of the Codex scope (its
    -- hypothesis is `ht_singleSiteTubularTarget U`); the name check is for the other statements.
    if s != `handleTubularTarget && (env.find? (ns ++ (s.appendAfter "_holds"))).isSome then
      throwError "Unexpected unconditional proof constant: {s}_holds"
  liftIO <| IO.println s!"OPEN_STATEMENTS_ARE_DEFINITIONS {openStatements.size} PASS"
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
