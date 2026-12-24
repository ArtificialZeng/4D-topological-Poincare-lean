import Submission.P4D.Port436
import Submission.P4D.OrderedManifoldCells
import Submission.P4D.OrderedManifoldCellOverlap
import Submission.P4D.OrderedCellTrace
import Submission.P4D.LowIndexCut
import Submission.P4D.OriginalTopcellHoleFamily

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells

namespace DS057OriginalPerforatedCarrier

/-- The selected original top faces: relative faces of cardinality five. -/
def TopFaces (S L : Geometry.SimplicialComplex ℝ Euclidean4) : Set (Finset Euclidean4) :=
  {s | s ∈ S.faces ∧ s ∉ L.faces ∧ s.card = 5}

/-- The index of a selected top face in the actual order. -/
noncomputable def topIndex {S L : Geometry.SimplicialComplex ℝ Euclidean4} {n : ℕ}
    (order : Fin n ≃ ↥(S.faces \ L.faces)) (s : TopFaces S L) : Fin n :=
  order.symm ⟨s.val, s.property.1, s.property.2.1⟩

theorem topIndex_val {S L : Geometry.SimplicialComplex ℝ Euclidean4} {n : ℕ}
    (order : Fin n ≃ ↥(S.faces \ L.faces)) (s : TopFaces S L) :
    (order (topIndex order s)).val = s.val :=
  congrArg Subtype.val (order.apply_symm_apply _)

/-- The original lower trace of a selected top face is exactly its intersection with
the low-prefix carrier.  This is independent of the top-cell charts `c` and the radii
`ρ`: it only uses the actual order, the DS054 cut and the actual whole cells. -/
theorem carrier_inter_top_cell
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (m : ℕ)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (s : TopFaces S L) :
    manifoldCarrier R S L order χ D m ∩ (χ '' cell R s.val) =
      χ '' lowerTrace R s.val := by
  classical
  set i := topIndex order s with hi
  have hival : (order i).val = s.val := topIndex_val order s
  have hcard5 : (order i).val.card = 5 := by rw [hival]; exact s.property.2.2
  have hige : m ≤ i.val := by
    by_contra hlt
    rw [not_le] at hlt
    have h4 : (order i).val.card ≤ 4 := (hcut i).mp hlt
    omega
  have hDisji : Disjoint (χ '' cell R (order i).val) D := hDisj i
  have hmono : manifoldCarrier R S L order χ D m ⊆ manifoldCarrier R S L order χ D i.val :=
    manifoldCarrier_mono R S L order χ D hige
  apply Subset.antisymm
  · intro y hy
    rw [Set.mem_inter_iff] at hy
    have hmem : y ∈ manifoldCarrier R S L order χ D i.val ∩ (χ '' cell R s.val) :=
      ⟨hmono hy.1, hy.2⟩
    have hmem' : y ∈ manifoldCarrier R S L order χ D i.val ∩
        (χ '' cell R (order i).val) := by
      simpa only [hival] using hmem
    rw [manifoldCarrier_inter_cell R S L order χ D hSR hLS he hCell i hDisji] at hmem'
    simpa only [hival] using hmem'
  · intro y hy
    rw [Set.mem_inter_iff]
    constructor
    · obtain ⟨x, hx, rfl⟩ := hy
      unfold lowerTrace at hx
      obtain ⟨hxcell, hxU⟩ := hx
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hxU
      obtain ⟨⟨htne, htsub⟩, hxt⟩ := Set.mem_iUnion.mp ht
      have htS : t ∈ S.faces := S.down_closed s.property.1 htsub.le htne
      have htprev : t ∈ previousFaces S L order m := by
        by_cases htL : t ∈ L.faces
        · exact Or.inl htL
        · have htcard : t.card ≤ 4 := by
            have h1 : t.card < s.val.card := Finset.card_lt_card htsub
            rw [s.property.2.2] at h1
            omega
          let a : ↥(S.faces \ L.faces) := ⟨t, htS, htL⟩
          have hja : (order (order.symm a)).val = t :=
            congrArg Subtype.val (order.apply_symm_apply a)
          have hjlow : (order.symm a).val < m := by
            rw [hcut (order.symm a)]
            rw [hja]
            exact htcard
          exact Or.inr ⟨order.symm a, hjlow, hja⟩
      rw [manifoldCarrier]
      refine Or.inr ⟨x, ?_, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨t, htprev, hxt⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      unfold lowerTrace at hx
      exact Set.mem_image_of_mem _ (inter_subset_left hx)


/-- The original closed holes avoid the original `D`. -/
theorem original_disjoint_closedHole
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (hsrc : ∀ s, (c s).source = univ)
    (hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (hρ : ∀ s, 0 < ρ s) (hρhalf : ∀ s, ρ s < 1/2) :
    Disjoint D (⋃ s : TopFaces S L, χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))) := by
  classical
  rw [Set.disjoint_left]
  intro y hyD hyU
  obtain ⟨s, hyS⟩ := Set.mem_iUnion.mp hyU
  obtain ⟨w, hw, hwy⟩ := hyS
  obtain ⟨z, hz, hwz⟩ := hw
  have hzcell : c s z ∈ cell R s.val := by
    rw [← hunit s]
    refine ⟨z, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    linarith [hρhalf s]
  have hmem : χ (c s z) ∈ χ '' cell R (order (topIndex order s)).val := by
    rw [topIndex_val order s]
    exact ⟨c s z, hzcell, rfl⟩
  rw [hwz, hwy] at hmem
  exact (Set.disjoint_left.mp (hDisj (topIndex order s))) hmem hyD

/-- Deleting only the open holes leaves the original set unchanged. -/
theorem original_sdiff_holes
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (hsrc : ∀ s, (c s).source = univ)
    (hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (hρ : ∀ s, 0 < ρ s) (hρhalf : ∀ s, ρ s < 1/2) :
    D \ (⋃ s : TopFaces S L, χ '' (c s '' ball (0 : Euclidean4) (ρ s))) = D := by
  classical
  have hdisj := original_disjoint_closedHole R S L hSR hLS order he χ D hCell hDisj c hsrc
    hunit hsphere ρ hρ hρhalf
  apply Set.Subset.antisymm
  · exact Set.diff_subset
  · intro y hy
    refine ⟨hy, ?_⟩
    intro hyt
    have hyclosed : y ∈ ⋃ s : TopFaces S L,
        χ '' (c s '' closedBall (0 : Euclidean4) (ρ s)) := by
      obtain ⟨s, hyS⟩ := Set.mem_iUnion.mp hyt
      obtain ⟨w, hw, hwy⟩ := hyS
      obtain ⟨z, hz, hwz⟩ := hw
      refine Set.mem_iUnion.mpr ⟨s, ?_⟩
      rw [← hwy, ← hwz]
      exact ⟨c s z, ⟨z, ball_subset_closedBall hz, rfl⟩, rfl⟩
    exact (Set.disjoint_left.mp hdisj) hy hyclosed

#print axioms DS057OriginalPerforatedCarrier.carrier_inter_top_cell
#print axioms DS057OriginalPerforatedCarrier.original_disjoint_closedHole
#print axioms DS057OriginalPerforatedCarrier.original_sdiff_holes
