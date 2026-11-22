import B7BBranchBoundary
import B7TopologicalSubTower
import B7ProtectedSpines

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7BBranch

open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (Stage GeometricTower RootTorus rootMark blockIn physicalBoundary lowerSpine)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SmoothStageLead.SeamCompression

variable {Q : LevelTree} {G : GeometricTower Q 3} {pin : BlockPin G}
variable {B : StageBase Q 3} {s : SeamIndex Q 3}

/-- The exact compressed image of a child over one original port, with its marked and spine data. -/
structure AdjustedChild {a : PortIndex Q 0} (C : SeamCollar B s)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (lam : ℝ) (hpos : 0 < lam) (hlt : lam < 1) where
  height : ℝ
  height_pos : 0 < height
  height_lt : height < C.ε
  map : C(Stage J.tree 2, Stage Q 3)
  embedding : IsEmbedding map
  range_subset : range map ⊆ branchSet Q 2 a
  avoids_boundary : Disjoint (range map) (physicalBoundary Q 3)
  root_eq : ∀ p : RootTorus J.tree, map (rootMark J.tree 2 p) =
    blockIn Q 3 0 (Nat.zero_le _) a.1
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
        (fun k => childCount Q 0 ⟨a.1, k⟩) a.2
        (compressMark lam hpos hlt
          (castTorus (J.into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)) p)))
  original_spine_eq : ∀ (i : ℕ) (hi : i ≤ 1),
    (theorem42Branches G pin a).reembeddingInto J '' lowerSpine J.tower.spines ⟨i, by omega⟩ =
      branchSet Q 2 a ∩ lowerSpine G.spines ⟨i + 1, by omega⟩
  spine_fixed : ∀ (i : ℕ) (hi : i ≤ 1) (x : Stage J.tree 2),
    x ∈ lowerSpine J.tower.spines ⟨i, by omega⟩ →
      map x = (theorem42Branches G pin a).reembeddingInto J x
  spine_eq : ∀ (i : ℕ) (hi : i ≤ 1),
    map '' lowerSpine J.tower.spines ⟨i, by omega⟩ =
      branchSet Q 2 a ∩ lowerSpine G.spines ⟨i + 1, by omega⟩

private theorem castTorus_compressMark {n k : ℕ} (e : n = k)
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) (p : FiniteKinkPorts.OuterTorus n) :
    castTorus e (compressMark lam hp hl p) = compressMark lam hp hl (castTorus e p) := by
  subst k
  rfl

/-- Construct the actual adjustment. The port equality transports the indexed child and all its markings. -/
def adjustChild (G : GeometricTower Q 3) (pin : BlockPin G)
    {a : PortIndex Q 0} (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hpos : 0 < lam) (hlt : lam < 1) : AdjustedChild C J lam hpos hlt := by
  subst a
  let a := seamPort s
  let P := theorem42Branches G pin a
  let H := B7A.exists_strip_protects_branch_spines G pin C hs
  let h := H.choose
  let hh := H.choose_spec.choose
  let hhε := H.choose_spec.choose_spec.choose
  have hprotect := H.choose_spec.choose_spec.choose_spec
  let K := compressedReembedding C hh hhε hpos hlt hs J
  have horig (i : ℕ) (hi : i ≤ 1) :
      P.reembeddingInto J '' lowerSpine J.tower.spines ⟨i, by omega⟩ =
        branchSet Q 2 a ∩ lowerSpine G.spines ⟨i + 1, by omega⟩ :=
    P.reembeddingInto_spine_eq J (by decide) (by decide) agree i hi
  have hfix (i : ℕ) (hi : i ≤ 1) (x : Stage J.tree 2)
      (hx : x ∈ lowerSpine J.tower.spines ⟨i, by omega⟩) :
      K x = P.reembeddingInto J x := by
    let y := J.into.into x
    have hOrig : B7A.into Q a 2 y ∈ branchSet Q 2 a ∩ lowerSpine G.spines ⟨i + 1, by omega⟩ := by
      rw [← horig i hi]
      exact mem_image_of_mem (P.reembeddingInto J) hx
    have hhost : B7A.into Q a 2 y ∈ range (B7A.into Q a 2) ∩ lowerSpine G.spines ⟨i + 1, by omega⟩ := by
      rw [B7A.into_range]
      exact hOrig
    by_cases hstrip : B7A.into Q a 2 y ∈ closedStripImage C h
    · let z : branchSet Q 2 a := ⟨B7A.into Q a 2 y, hOrig.1⟩
      obtain ⟨q, hq, he⟩ := hstrip
      have hk : z.val ∈ closedStripImage C h := ⟨q, hq, he⟩
      have hz := (hprotect ⟨i, by omega⟩ q hq (he.symm ▸ hhost)).2 lam hpos hlt
      have heq : (⟨z.val, hk⟩ : ↑(closedStripImage C h)) = ⟨C.Γ q, q, hq, rfl⟩ :=
        Subtype.ext he.symm
      change (pasted C hh hhε hpos hlt hs z).val = z.val
      calc
        _ = compressionMap C hh hhε hpos hlt ⟨z.val, hk⟩ :=
          pasted_on_strip C hh hhε hpos hlt hs z hk
        _ = C.Γ q := (congrArg (compressionMap C hh hhε hpos hlt) heq).trans hz
        _ = z.val := he
    · exact canonical_off_strip C hh hhε hpos hlt hs y hstrip
  refine {
    height := h
    height_pos := hh
    height_lt := hhε
    map := K
    embedding := isEmbedding_compressedReembedding C hh hhε hpos hlt hs J
    range_subset := ?_
    avoids_boundary := compressedReembedding_disjoint_boundary C hh hhε hpos hlt hs J
    root_eq := ?_
    original_spine_eq := horig
    spine_fixed := hfix
    spine_eq := fun i hi => (image_congr (hfix i hi)).trans (horig i hi)
  }
  · rintro _ ⟨x, rfl⟩
    let y := J.into.into x
    have hy : B7A.into Q a 2 y ∈ branchSet Q 2 a := by
      rw [← B7A.into_range]
      exact mem_range_self y
    exact (pasted C hh hhε hpos hlt hs ⟨B7A.into Q a 2 y, hy⟩).property
  · intro p
    change compressedReembedding C hh hhε hpos hlt hs J (rootMark J.tree 2 p) = _
    rw [compressedReembedding_rootMark, B7A.into_rootMark_eq, castTorus_compressMark, castTorus_trans]

end Poincare4D.B7BBranch
