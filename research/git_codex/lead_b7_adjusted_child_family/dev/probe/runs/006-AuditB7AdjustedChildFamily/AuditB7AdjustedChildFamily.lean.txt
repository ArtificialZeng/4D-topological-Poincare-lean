import B7AdjustedChildFamily
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
open Poincare4D
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (Stage GeometricTower RootTorus rootMark blockIn physicalBoundary lowerSpine)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SmoothStageLead.SeamCompression B7BBranch

#check (theorem42AdjustedChildFamily :
  ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (lam : PortIndex Q 0 → ℝ) (hpos : ∀ a, 0 < lam a) (hlt : ∀ a, lam a < 1),
    Theorem42AdjustedChildFamily C (theorem42ChildReembeddings h41 G pin) lam hpos hlt)

#check (theorem42RootSeam : ∀ (Q : LevelTree), PortIndex Q 0 → SeamIndex Q 3)
#check (fun (Q : LevelTree) (a : PortIndex Q 0) =>
  (show (theorem42RootSeam Q a).d = 0 ∧
    (theorem42RootSeam Q a).w = (Q.children 0).symm a ∧
    seamPort (theorem42RootSeam Q a) = a from ⟨rfl, rfl, seamPort_theorem42RootSeam Q a⟩))

#check (fun {n : ℕ} (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) (p : FiniteKinkPorts.OuterTorus n) =>
  (show (compressMark lam hp hl p).1 = p.1 ∧
    ((compressMark lam hp hl p).2 : ℂ) = lam • (p.2 : ℂ) from ⟨rfl, rfl⟩))

section
variable {Q : LevelTree} {G : GeometricTower Q 3} {pin : BlockPin G}
variable {B : StageBase Q 3} {s : SeamIndex Q 3} {a : PortIndex Q 0}
variable (C : SeamCollar B s) (J : Reembedding (theorem42Branches G pin a).tower 2)
variable (lam : ℝ) (hpos : 0 < lam) (hlt : lam < 1)
variable (K : AdjustedChild C J lam hpos hlt)

#check (K.map : C(Stage J.tree 2, Stage Q 3))
#check (K.height_pos : 0 < K.height)
#check (K.height_lt : K.height < C.ε)
#check (K.embedding : IsEmbedding K.map)
#check (K.range_subset : range K.map ⊆ branchSet Q 2 a)
#check (K.avoids_boundary : Disjoint (range K.map) (physicalBoundary Q 3))
#check (K.root_eq : ∀ p : RootTorus J.tree, K.map (rootMark J.tree 2 p) =
  blockIn Q 3 0 (Nat.zero_le _) a.1
    (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1, k⟩) a.2
      (compressMark lam hpos hlt (castTorus (J.into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)) p))))
#check (K.original_spine_eq : ∀ (i : ℕ) (hi : i ≤ 1),
  (theorem42Branches G pin a).reembeddingInto J '' lowerSpine J.tower.spines ⟨i, by omega⟩ =
    branchSet Q 2 a ∩ lowerSpine G.spines ⟨i + 1, by omega⟩)
#check (K.spine_fixed : ∀ (i : ℕ) (hi : i ≤ 1) (x : Stage J.tree 2),
  x ∈ lowerSpine J.tower.spines ⟨i, by omega⟩ →
    K.map x = (theorem42Branches G pin a).reembeddingInto J x)
#check (K.spine_eq : ∀ (i : ℕ) (hi : i ≤ 1),
  K.map '' lowerSpine J.tower.spines ⟨i, by omega⟩ =
    branchSet Q 2 a ∩ lowerSpine G.spines ⟨i + 1, by omega⟩)
end

section
variable {Q : LevelTree} {G : GeometricTower Q 3} {pin : BlockPin G}
variable {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
variable (D : Theorem42ChildReembeddings (theorem42Branches G pin))
variable (lam : PortIndex Q 0 → ℝ) (hpos : ∀ a, 0 < lam a) (hlt : ∀ a, lam a < 1)
variable (F : Theorem42AdjustedChildFamily C D lam hpos hlt)

#check (F.pairwise_disjoint : Pairwise (fun a b : PortIndex Q 0 =>
  Disjoint (range (F.child a).map) (range (F.child b).map)))
#check (F.original_negligible : ∀ a, (D.J a).into.Negligible (theorem42Branches G pin a).tower.spines)
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7AdjustedChild, `B7AdjustedChildFamily] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7BBranch
  for n in #[`adjustChild, `theorem42AdjustedChildFamily, `seamPort_theorem42RootSeam,
      `branchSet_pairwise_disjoint] do
    unless owned.contains (ns ++ n) do throwError "Missing owned result {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  let provenance := #[
    (`Poincare4D.B7BBranch.compressedReembedding_rootMark, `B7BBranchBoundary),
    (`Poincare4D.B7BBranch.compressedReembedding_disjoint_boundary, `B7BBranchBoundary),
    (`Poincare4D.B7BBranch.isEmbedding_compressedReembedding, `B7BBranchBoundary),
    (`Poincare4D.B7BBranch.canonical_off_strip, `B7BPastedBranch),
    (`Poincare4D.B7BBranch.pasted_on_strip, `B7BPastedBranch),
    (`Poincare4D.B7A.exists_strip_protects_branch_spines, `B7ProtectedSpines),
    (`Poincare4D.B7A.into_rootMark_eq, `B7TopologicalSubTower),
    (`Poincare4D.Row4Design.TopologicalSubTower.reembeddingInto_spine_eq, `B7TopologicalSubTower),
    (`Poincare4D.Row4Design.theorem42ChildReembeddings, `B7TopologicalSubTower),
    (`Poincare4D.Row4Design.Theorem42ChildReembeddings.negligible, `B7TopologicalSubTower),
    (`Poincare4D.B7A.into_mem_region, `B7ASpines),
    (`Poincare4D.B7A.into_range, `B7AMap)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in provenance do
    unless seen.contains n do throwError "Required dependency absent from closure: {n}"
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toArray}"
  logInfo m!"B7_ADJUSTED_CHILD_FAMILY_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.size}"
