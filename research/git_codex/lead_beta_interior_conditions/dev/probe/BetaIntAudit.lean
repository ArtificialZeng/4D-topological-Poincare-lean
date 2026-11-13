import BetaIntCounter
import Lean

set_option autoImplicit false
open Set Topology
namespace Poincare4D.BetaInterior.TypeAudit
open FiniteBranchingPlumbingTower PlacementContract ActualBetaDesign BetaLocalization

theorem exact_surjective {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentation D) {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X,Y))
    (model_eq : ∀ x, q x = realizedBetaMap B r (m x)) : Function.Surjective q :=
  interior_surjective B r m q model_eq

theorem exact_open_source {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentation D) {X : Type} [MetricSpace X] (m : X ≃ₜ D.Retained) :
    IsOpen (m ⁻¹' B.Interior) := interior_open_source B m

theorem exact_consumer {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentation D) {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X,Y))
    (model_eq : ∀ x, q x = realizedBetaMap B r (m x)) :
    BetaInteriorGeometry B → InteriorConditions q (m ⁻¹' B.Interior) :=
  interiorConditions_of_geometry B r m q model_eq

theorem exact_equivalence {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentation D) {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X,Y))
    (model_eq : ∀ x, q x = realizedBetaMap B r (m x)) :
    BetaInteriorGeometry B ↔ InteriorConditions q (m ⁻¹' B.Interior) :=
  geometry_iff_interiorConditions B r m q model_eq
end Poincare4D.BetaInterior.TypeAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods : Array Name := #[`BetaIntFromFields, `BetaIntFieldsTarget, `BetaIntCounter]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in mods do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {m}"
  for (n,_) in env.constants.map₂.toList do
    if (`Poincare4D.BetaInterior.TypeAudit).isPrefixOf n then owned := owned.push n
  for (name,module) in #[
      (`Poincare4D.ActualBetaDesign.BetaPresentation, `ActualBetaDecomposition),
      (`Poincare4D.PlacementContract.SBDefiningData, `PlacementGeometry),
      (`Poincare4D.BetaLocalization.InteriorConditions, `BetaGeneralAdapter)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing upstream {name}"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "Rebound upstream {name}"
  for (actual,witness) in #[
      (`Poincare4D.BetaInterior.interior_surjective, `Poincare4D.BetaInterior.TypeAudit.exact_surjective),
      (`Poincare4D.BetaInterior.interior_open_source, `Poincare4D.BetaInterior.TypeAudit.exact_open_source),
      (`Poincare4D.BetaInterior.interiorConditions_of_geometry, `Poincare4D.BetaInterior.TypeAudit.exact_consumer),
      (`Poincare4D.BetaInterior.geometry_iff_interiorConditions, `Poincare4D.BetaInterior.TypeAudit.exact_equivalence)] do
    let some a := env.find? actual | throwError "Unknown exact target {actual}"
    let some b := env.find? witness | throwError "Unknown type witness {witness}"
    let ok ← liftTermElabM <| Meta.isDefEq a.type b.type
    unless ok do throwError "Exact type mismatch: {actual}"
    logInfo m!"EXACT_TYPE {actual}: {a.type}"
  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    logInfo m!"OWNED_EXACT_TYPE {n}: {ci.type}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  -- Explicit complete closure, including types, proof/opaque bodies, and recursor RHSs.
  -- Unknown constants are errors; collectAxioms is not the sole closure check.
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axSeen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_IN_CONSTANT_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "FORBIDDEN_AXIOM_IN_CLOSURE {n}"
        axSeen := axSeen.insert n
      for d in ci.type.getUsedConstants do
        unless seen.contains d do pending := pending.push d
      if let some body := ci.value? (allowOpaque := true) then
        for d in body.getUsedConstants do
          unless seen.contains d do pending := pending.push d
      if let .recInfo rv := ci then
        for rule in rv.rules do
          for d in rule.rhs.getUsedConstants do
            unless seen.contains d do pending := pending.push d
  logInfo m!"BETA_INT_OWNED_SAFE_STD3_PASS count={owned.size}"
  logInfo m!"BETA_INT_EXPLICIT_CLOSURE_PASS count={seen.size} axioms={axSeen.toList}"
  logInfo "NO_FULL_PRESENTATION_COUNTEREXAMPLE; FOUR_FULL_FIELD_CLAUSES_UNRESOLVED; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.BetaInterior.interior_open_source
#print axioms Poincare4D.BetaInterior.interior_surjective
#print axioms Poincare4D.BetaInterior.interiorConditions_of_geometry
#print axioms Poincare4D.BetaInterior.geometry_iff_interiorConditions
#print axioms Poincare4D.BetaInterior.Counter.quotient_open_source_insufficient
