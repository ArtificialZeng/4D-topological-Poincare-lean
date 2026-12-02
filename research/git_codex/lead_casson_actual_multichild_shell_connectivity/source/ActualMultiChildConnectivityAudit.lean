import ActualAntichainShellOverlap
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDepthDesign (stdPath ancestor stdPath_ancestor relStd_succ_interior
  isOpen_image_interiorP nested_or_disjoint)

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
  check ``literalPortChild_frontier_pathConnected `ActualMultiChildShellConnectivity (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      IsPathConnected (frontier (range (stdPath T (n+1) ((T.children n).symm ⟨v,k⟩))))))
  check ``multiChildShell_pathConnected `ActualMultiChildShellConnectivity (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n),
      PathConnectedSpace ↥(range (stdPath T n v) \ ⋃ j : Fin (T.kinkCount n v),
        interior (range (stdPath T (n+1) ((T.children n).symm ⟨v,j⟩))))))
  check ``shellStrictDescendant `ActualFiniteAntichainShell (← `(
    ∀ (T : LevelTree), (Σ n : ℕ, Vertex T n) → (Σ n : ℕ, Vertex T n) → Prop))
  check ``shellStrictDescendant_tubeInterior `ActualFiniteAntichainShell (← `(
    ∀ (T : LevelTree) {a b : ShellVertex T}, shellStrictDescendant T a b →
      shellVertexTube T b ⊆ interior (shellVertexTube T a)))
  check ``shellVertexTube_disjoint_of_incomparable `ActualFiniteAntichainShell (← `(
    ∀ (T : LevelTree) {a b : ShellVertex T}, a ≠ b →
      (¬ shellStrictDescendant T a b) → (¬ shellStrictDescendant T b a) →
      Disjoint (shellVertexTube T a) (shellVertexTube T b)))
  check ``actualAntichainShell_pathConnected `ActualFiniteAntichainShell (← `(
    ∀ (T : LevelTree) (root : ShellVertex T) (leaves : Finset (ShellVertex T)),
      (∀ a ∈ leaves, shellStrictDescendant T root a) →
      (∀ a ∈ leaves, ∀ b ∈ leaves, a ≠ b → ¬ shellStrictDescendant T a b) →
      PathConnectedSpace ↥(range (stdPath T root.1 root.2) \
        ⋃ a ∈ leaves, interior (range (stdPath T a.1 a.2)))))
  check ``actualAntichainShell_inter_multiChildShell `ActualAntichainShellOverlap (← `(
    ∀ (T : LevelTree) (root : ShellVertex T) (leaves : Finset (ShellVertex T)) (a : ShellVertex T),
      a ∈ leaves → (∀ w ∈ leaves, shellStrictDescendant T root w) →
      (∀ w ∈ leaves, ∀ z ∈ leaves, w ≠ z → ¬ shellStrictDescendant T w z) →
      actualAntichainShell T root leaves ∩ multiChildShell T a.1 a.2 = frontier (shellVertexTube T a)))
  check ``actualAntichainShell_union_multiChildShell `ActualAntichainShellOverlap (← `(
    ∀ (T : LevelTree) (root : ShellVertex T) (leaves : Finset (ShellVertex T)) (a : ShellVertex T),
      a ∈ leaves → (∀ w ∈ leaves, shellStrictDescendant T root w) →
      (∀ w ∈ leaves, ∀ z ∈ leaves, w ≠ z → ¬ shellStrictDescendant T w z) →
      actualAntichainShell T root leaves ∪ multiChildShell T a.1 a.2 =
        shellVertexTube T root \ ((⋃ b ∈ leaves, ⋃ _ : b ≠ a, interior (shellVertexTube T b)) ∪
          ⋃ j, interior (portChildTube T a.1 a.2 j))))

  let owned := #[`ActualFiniteShellCutConnectivity, `ActualMultiChildShellConnectivity,
    `ActualFiniteAntichainShell, `ActualAntichainShellOverlap]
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
      (`ActualUnaryShellPathConnected, ``closedExterior_pathConnected_of_frontier),
      (`ActualUnaryShellPathConnected, ``actualParameters_pathConnected),
      (`ActualUnaryShellPathConnected, ``innerBoundaryParameters_pathConnected),
      (`ActualMultiChildShellSets, ``portChildTube_subset_parent),
      (`ActualMultiChildShellSets, ``portChildTube_disjoint),
      (`ActualMultiChildShellPeripheral, ``multiChildInnerMark_range),
      (`DepthTubes, ``stdPath_ancestor),
      (`DepthTubes, ``relStd_succ_interior),
      (`DepthTubes, ``isOpen_image_interiorP),
      (`DepthTubes, ``nested_or_disjoint)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualMultiChildConnectivityAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms multiChildShell_pathConnected
#print axioms actualAntichainShell_pathConnected
#print axioms actualAntichainShell_inter_multiChildShell
#print axioms actualAntichainShell_union_multiChildShell

end Poincare4D.ActualFrontier
