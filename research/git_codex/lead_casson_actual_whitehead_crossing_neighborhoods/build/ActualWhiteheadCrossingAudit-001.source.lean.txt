import ActualWhiteheadCrossingComplement
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Lean Elab Command Set Metric Real Topology Filter
open BingShrinking.Whitehead
open ActualDesignOpenCharts (toPair)


run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``originalCleanCrossingBase_open `ActualWhiteheadCrossingIsolation (← `(
    ∀ (b : Bool) (u : ℝ),
      IsOpen ((annularProjectedCore b '' (originalStraightPhaseRoom u ∪ originalHookPhaseRoom)ᶜ)ᶜ)))
  check ``source_phase_of_cleanCrossingBase `ActualWhiteheadCrossingIsolation (← `(
    ∀ {b : Bool} {u : ℝ} {s : Real.Angle}, annularProjectedCore b s ∈ originalCleanCrossingBase b u →
      (∃ r ∈ originalStraightRoom, s = (annularStraightPhase u r : Real.Angle)) ∨
      (∃ w ∈ originalHookRoom, s = (annularHookPhase w : Real.Angle))))
  check ``exists_original_crossing_room `ActualWhiteheadCrossingBase (← `(
    ∀ (b : Bool) {u : ℝ}, (u = 1 ∨ u = -1) → ∃ δ, OriginalCrossingRoom b u δ))
  check ``original_crossing_box_source_fiber `ActualWhiteheadCrossingFibers (← `(
    ∀ {b : Bool} {u δ : ℝ}, (u = 1 ∨ u = -1) → OriginalCrossingRoom b u δ →
      ∀ (q : ℝ × ℝ), q ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ → ∀ (s : Real.Angle),
        annularProjectedCore b s = crossingBaseWrite u q ↔
          (q.2 = 0 ∧ s = crossingStraightSource u q.1) ∨
          (q.1 = 0 ∧ s = crossingHookSource u q.2)))
  check ``actualCrossingBoxChart `ActualWhiteheadCrossingPair (← `(
    ∀ {b : Bool} {u δ : ℝ}, OriginalCrossingRoom b u δ →
      actualCrossingBox b u δ ≃ₜ standardCrossingBox δ))
  check ``actual_straight_wire_read `ActualWhiteheadCrossingWires (← `(
    ∀ {b : Bool} {u δ x : ℝ}, (u = 1 ∨ u = -1) → OriginalCrossingRoom b u δ →
      x ∈ Icc (-δ) δ →
      crossingPhysicalWrite b u ((x,0),(if b then -u else u)/4) =
        annularSignedCore b (crossingStraightSource u x)))
  check ``actual_hook_wire_read `ActualWhiteheadCrossingWires (← `(
    ∀ {b : Bool} {u δ y : ℝ}, OriginalCrossingRoom b u δ →
      y ∈ Icc (-δ) δ →
      crossingPhysicalWrite b u ((0,y),0) = annularSignedCore b (crossingHookSource u y)))
  check ``actualPrototypeCrossingChart `ActualWhiteheadCrossingComplement (← `(
    ∀ {b : Bool} {u δ : ℝ}, (u = 1 ∨ u = -1) → OriginalCrossingRoom b u δ →
      {p : SignedPrototypeCoreComplement b // toPair p.val ∈ actualCrossingBox b u δ} ≃ₜ
        {q : standardCrossingBox δ // q.val ∉ standardCrossingWires b u}))
  check ``original_two_crossing_neighborhoods `ActualWhiteheadCrossingComplement (← `(
    ∀ (b : Bool), ∃ d₁ d₂, OriginalCrossingRoom b 1 d₁ ∧ OriginalCrossingRoom b (-1) d₂ ∧
      IsOpen (actualPrototypeCrossingNeighborhood b 1 d₁) ∧
      IsOpen (actualPrototypeCrossingNeighborhood b (-1) d₂) ∧
      Disjoint (actualPrototypeCrossingNeighborhood b 1 d₁) (actualPrototypeCrossingNeighborhood b (-1) d₂) ∧
      Nonempty (actualPrototypeCrossingNeighborhood b 1 d₁ ≃ₜ
        {q : standardCrossingBox d₁ // q.val ∉ standardCrossingWires b 1}) ∧
      Nonempty (actualPrototypeCrossingNeighborhood b (-1) d₂ ≃ₜ
        {q : standardCrossingBox d₂ // q.val ∉ standardCrossingWires b (-1)})))

  let owned := #[`ActualWhiteheadCrossingIsolation, `ActualWhiteheadCrossingBase,
    `ActualWhiteheadCrossingFibers, `ActualWhiteheadCrossingPair,
    `ActualWhiteheadCrossingWires, `ActualWhiteheadCrossingComplement]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`ActualWhiteheadAnnularMarkedCrossings, ``original_annular_core_exact_cross_fiber),
      (`ActualWhiteheadAnnularMarkedCrossings, ``original_annular_straight_real_read),
      (`ActualWhiteheadAnnularMarkedCrossings, ``original_annular_hook_real_read),
      (`ActualWhiteheadAnnularBranches, ``original_annular_straight_source),
      (`ActualWhiteheadAnnularBranches, ``original_annular_hook_source),
      (`ActualWhiteheadAnnularCore, ``annularSignedCore),
      (`ActualWhiteheadAnnularProjection, ``annularCrossPhase),
      (`ActualWhiteheadCoreExteriorDeformation, ``signedPrototypeCore),
      (`ActualWhiteheadExteriorCoverDomain, ``injective_toPair_parameter),
      (`ActualWhiteheadLiftedTube, ``zeroTubeParam)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWhiteheadCrossingAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms original_crossing_box_source_fiber
#print axioms original_two_crossing_neighborhoods

end Poincare4D.ActualDesignDatum
