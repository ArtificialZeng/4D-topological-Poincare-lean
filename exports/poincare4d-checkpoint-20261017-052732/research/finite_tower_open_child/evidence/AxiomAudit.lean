import Poincare4D.FiniteActualPlumbingTower
import Poincare4D.AdjunctionOffTrace

/-! The last child's complement of its original outer attaching mark is an
actual open subspace of each finite signed plumbing stage. The next protected
attaching map factors continuously through this subspace. The tower and its
topology are the existing recursive ordinary adjunctions; no atlas is input. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.FiniteActualTower.OpenChild

open Set Topology GlobalSelfPlumbing
open DifferentialGeometry.Topology

abbrev Away (sign : ℕ → Bool) (n : ℕ) :=
  AdjunctionOffTrace.CellAway (outerMark (sign n))

def inclusion (sign : ℕ → Bool) (n : ℕ) : Away sign n → Linear.Stage sign n :=
  Linear.lastInclusion sign n ∘ Subtype.val

theorem inclusion_apply (sign : ℕ → Bool) (n : ℕ) (x : Away sign n) :
    inclusion sign n x = Linear.lastInclusion sign n x.val := rfl

theorem inclusion_zero (sign : ℕ → Bool) (x : Away sign 0) :
    inclusion sign 0 x = x.val := rfl

theorem inclusion_succ (sign : ℕ → Bool) (n : ℕ) (x : Away sign (n + 1)) :
    inclusion sign (n + 1) x =
      AdjunctionOffTrace.cellAwayMap (outerMark (sign (n + 1)))
        (Linear.attachingMap sign n) x := rfl

theorem isOpenEmbedding_inclusion (sign : ℕ → Bool) (n : ℕ) :
    IsOpenEmbedding (inclusion sign n) := by
  cases n with
  | zero =>
    change IsOpenEmbedding (Subtype.val : Away sign 0 → Space (sign 0))
    exact (isClosedEmbedding_outerMark (sign 0)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  | succ n =>
    exact AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (outerMark (sign (n + 1)))
      (Linear.attachingMap sign n) (Linear.isClosedEmbedding_attachingMap sign n).injective
      (isClosedEmbedding_outerMark (sign (n + 1))).isClosed_range

theorem continuous_inclusion (sign : ℕ → Bool) (n : ℕ) :
    Continuous (inclusion sign n) := (isOpenEmbedding_inclusion sign n).continuous

theorem isOpen_range_inclusion (sign : ℕ → Bool) (n : ℕ) :
    IsOpen (range (inclusion sign n)) := (isOpenEmbedding_inclusion sign n).isOpen_range

theorem range_inclusion (sign : ℕ → Bool) (n : ℕ) :
    range (inclusion sign n) =
      Linear.lastInclusion sign n '' (range (outerMark (sign n)))ᶜ := by
  rw [inclusion, range_comp, Subtype.range_coe]

theorem lastInclusion_mem_range_inclusion_iff (sign : ℕ → Bool) (n : ℕ)
    (x : Space (sign n)) :
    Linear.lastInclusion sign n x ∈ range (inclusion sign n) ↔
      x ∉ range (outerMark (sign n)) := by
  constructor
  · rintro ⟨y, hy⟩
    have he : y.val = x := (Linear.isClosedEmbedding_lastInclusion sign n).injective hy
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem preimage_range_inclusion (sign : ℕ → Bool) (n : ℕ) :
    Linear.lastInclusion sign n ⁻¹' range (inclusion sign n) =
      (range (outerMark (sign n)))ᶜ := by
  ext x
  exact lastInclusion_mem_range_inclusion_iff sign n x

def outerTrace (sign : ℕ → Bool) (n : ℕ) : Set (Linear.Stage sign n) :=
  range (Linear.lastInclusion sign n ∘ outerMark (sign n))

theorem range_inclusion_eq_diff_trace (sign : ℕ → Bool) (n : ℕ) :
    range (inclusion sign n) = range (Linear.lastInclusion sign n) \ outerTrace sign n := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.val, rfl⟩, ?_⟩
    rintro ⟨a, ha⟩
    exact x.property ⟨a, (Linear.isClosedEmbedding_lastInclusion sign n).injective ha⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    rintro ⟨a, rfl⟩
    exact hx ⟨a, rfl⟩

theorem outerTrace_succ (sign : ℕ → Bool) (n : ℕ) :
    outerTrace sign (n + 1) =
      range (Linear.step sign n ∘ Linear.attachingMap sign n) := by
  unfold outerTrace
  congr 1
  exact funext (Linear.attaching_coherence sign n)

theorem preimage_image_inclusion_succ (sign : ℕ → Bool) (n : ℕ)
    (S : Set (Away sign (n + 1))) :
    adjunctionMk (outerMark (sign (n + 1))) (Linear.attachingMap sign n) ⁻¹'
      (inclusion sign (n + 1) '' S) = Sum.inl '' (Subtype.val '' S) :=
  AdjunctionOffTrace.preimage_image_cellAwayMap (outerMark (sign (n + 1)))
    (Linear.attachingMap sign n) (Linear.isClosedEmbedding_attachingMap sign n).injective S

theorem range_inclusion_succ (sign : ℕ → Bool) (n : ℕ) :
    range (inclusion sign (n + 1)) = (range (Linear.step sign n))ᶜ := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨a, ha, _⟩ := (adjunction_cell_eq_lower_iff
      (outerMark (sign (n + 1))) (Linear.attachingMap sign n)
      (Linear.isClosedEmbedding_attachingMap sign n).injective x.val y).mp hy.symm
    exact x.property ⟨a, ha⟩
  · change q ∉ range (Linear.step sign n) → _
    induction q using Quot.ind with
    | mk z =>
      cases z with
      | inl x =>
        intro hq
        refine ⟨⟨x, ?_⟩, rfl⟩
        rintro ⟨a, rfl⟩
        exact hq ⟨Linear.attachingMap sign n a, (Linear.attaching_coherence sign n a).symm⟩
      | inr y =>
        intro hq
        exact (hq ⟨y, rfl⟩).elim

theorem attachMap_mem_away (sign : ℕ → Bool) (n : ℕ) (a : OuterTorus) :
    BoundaryTubeMarking.attachMap (sign n) a ∉ range (outerMark (sign n)) := by
  rintro ⟨b, hb⟩
  exact BoundaryTubeMarking.attachMap_ne_outerMark (sign n) a b hb.symm

def mark (sign : ℕ → Bool) (n : ℕ) : C(OuterTorus, Away sign n) :=
  ⟨fun a => ⟨BoundaryTubeMarking.attachMap (sign n) a, attachMap_mem_away sign n a⟩,
    (BoundaryTubeMarking.attachMapContinuous (sign n)).continuous.subtype_mk _⟩

theorem mark_val (sign : ℕ → Bool) (n : ℕ) (a : OuterTorus) :
    (mark sign n a).val = BoundaryTubeMarking.attachMap (sign n) a := rfl

theorem isClosedEmbedding_mark (sign : ℕ → Bool) (n : ℕ) :
    IsClosedEmbedding (mark sign n) :=
  IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (BoundaryTubeMarking.isClosedEmbedding_attachMap (sign n))

theorem inclusion_mark (sign : ℕ → Bool) (n : ℕ) (a : OuterTorus) :
    inclusion sign n (mark sign n a) = Linear.attachingMap sign n a := rfl

theorem inclusion_comp_mark (sign : ℕ → Bool) (n : ℕ) :
    inclusion sign n ∘ mark sign n = Linear.attachingMap sign n := rfl

theorem range_attachingMap_subset_range_inclusion (sign : ℕ → Bool) (n : ℕ) :
    range (Linear.attachingMap sign n) ⊆ range (inclusion sign n) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨mark sign n a, rfl⟩

theorem attachingMap_open_neighborhood (sign : ℕ → Bool) (n : ℕ) :
    IsOpen (range (inclusion sign n)) ∧
      range (Linear.attachingMap sign n) ⊆ range (inclusion sign n) :=
  ⟨isOpen_range_inclusion sign n, range_attachingMap_subset_range_inclusion sign n⟩

end Poincare4D.FiniteActualTower.OpenChild

#print axioms Poincare4D.FiniteActualTower.OpenChild.Away
#print axioms Poincare4D.FiniteActualTower.OpenChild.inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.inclusion_apply
#print axioms Poincare4D.FiniteActualTower.OpenChild.inclusion_zero
#print axioms Poincare4D.FiniteActualTower.OpenChild.inclusion_succ
#print axioms Poincare4D.FiniteActualTower.OpenChild.isOpenEmbedding_inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.continuous_inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.isOpen_range_inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.range_inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.lastInclusion_mem_range_inclusion_iff
#print axioms Poincare4D.FiniteActualTower.OpenChild.preimage_range_inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.outerTrace
#print axioms Poincare4D.FiniteActualTower.OpenChild.range_inclusion_eq_diff_trace
#print axioms Poincare4D.FiniteActualTower.OpenChild.outerTrace_succ
#print axioms Poincare4D.FiniteActualTower.OpenChild.preimage_image_inclusion_succ
#print axioms Poincare4D.FiniteActualTower.OpenChild.range_inclusion_succ
#print axioms Poincare4D.FiniteActualTower.OpenChild.attachMap_mem_away
#print axioms Poincare4D.FiniteActualTower.OpenChild.mark
#print axioms Poincare4D.FiniteActualTower.OpenChild.mark_val
#print axioms Poincare4D.FiniteActualTower.OpenChild.isClosedEmbedding_mark
#print axioms Poincare4D.FiniteActualTower.OpenChild.inclusion_mark
#print axioms Poincare4D.FiniteActualTower.OpenChild.inclusion_comp_mark
#print axioms Poincare4D.FiniteActualTower.OpenChild.range_attachingMap_subset_range_inclusion
#print axioms Poincare4D.FiniteActualTower.OpenChild.attachingMap_open_neighborhood
