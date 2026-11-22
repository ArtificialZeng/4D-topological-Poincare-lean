import ActualRootRimObstruction
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Lean Elab Command Set Metric FiniteBranchingPlumbingTower GlobalSelfPlumbing
open ArbitraryFinite (CompactHandle)
open ActualSignedRamifiedDesignBridge (unglued)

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
  check ``actualCap_normalRim_iff `ActualRootRimObstruction (← `(
    ∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℕ)
      (x : CompactHandle q), x ∈ unglued q →
      (‖((cap sign k q x).2 : ℂ)‖ = normalRadius ↔ ‖(x.2 : ℂ)‖ = normalRadius)))
  check ``actualNode_normalRim_iff `ActualRootRimObstruction (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d)
      (x : NodeHandle T d v), x ∈ unglued (T.kinkCount d v) →
      (nodeEmbedding T d v x ∈ actualRootPositiveRim T ↔ ‖(x.2 : ℂ)‖ = normalRadius)))
  check ``actualRegion_exists_rimPair `ActualRootRimObstruction (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
      ∃ x y : RootHandle T, x ∈ region T (d+1) v ∧ y ∈ region T (d+1) v ∧
        x ∈ actualRootPositiveRim T ∧ y ∈ actualRootPositiveRim T ∧ 0 < dist x y))
  check ``actualRegion_fixed_rim_separation `ActualRootRimObstruction (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
      ∃ ε : ℝ, 0 < ε ∧ ∀ e : RootHandle T ≃ₜ RootHandle T,
        (∀ x ∈ actualRootPositiveRim T, e x = x) →
        ∃ x ∈ e '' region T (d+1) v, ∃ y ∈ e '' region T (d+1) v,
          x ∈ actualRootPositiveRim T ∧ y ∈ actualRootPositiveRim T ∧ ε ≤ dist x y))
  check ``actualRegion_no_relative_small_ball `ActualRootRimObstruction (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)),
      ∃ ε : ℝ, 0 < ε ∧ ∀ e : RootHandle T ≃ₜ RootHandle T,
        (∀ x ∈ actualRootPositiveRim T, e x = x) →
        ∀ c : RootHandle T, ¬ e '' region T (d+1) v ⊆ closedBall c ε))
  check ``actualRegion_no_relative_interior `ActualRootRimObstruction (← `(
    ∀ (T : LevelTree) (d : ℕ) (v : Vertex T (d+1))
      (e : RootHandle T ≃ₜ RootHandle T),
      (∀ x ∈ actualRootPositiveRim T, e x = x) →
      ¬ e '' region T (d+1) v ⊆ (actualRootPositiveRim T)ᶜ))

  let owned := #[`ActualRootRimObstruction]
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
      (`ActualSignedCoface, ``ActualSignedRamifiedDesignBridge.finitePair_childPoint_mem_boundary_iff),
      (`ActualWholeChildCaps, ``cap_eq_childPoint_rescale),
      (`ActualWholeChildCaps, ``range_cap_subset_unglued),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps, ``cap),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``nodeEmbedding),
      (`Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions, ``region)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualRootRimAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms actualNode_normalRim_iff
#print axioms actualRegion_no_relative_small_ball
#print axioms actualRegion_no_relative_interior

end Poincare4D.CassonDesignRealization.ArbitraryTree
