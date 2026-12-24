import Submission.P4D.Port436
import Submission.P4D.ActualPerforatedCompactExtension
import Mathlib.Topology.Compactness.LocallyCompact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual compact coordinate pieces covering a compact manifold region.
The pieces stay inside a prescribed open region. This supplies the finite
chart list for an annular stage, rather than assuming a covering list. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D

namespace LashofCompactChartPieces

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]

theorem exists_compact_chart_piece {V : Set M} (hV : IsOpen V)
    {x : M} (hx : x ∈ V) :
    ∃ (χ : OpenPartialHomeomorph Euclidean4 M) (C : Set Euclidean4),
      IsCompact C ∧ C ⊆ χ.source ∧ χ '' C ⊆ V ∧
      x ∈ χ '' interior C := by
  let e := chartAt Euclidean4 x
  let χ := e.symm
  have hxsrc : x ∈ e.source := mem_chart_source _ _
  have hxtrg : e x ∈ χ.source := e.map_source hxsrc
  have hW : IsOpen (χ.source ∩ χ ⁻¹' V) :=
    ContinuousOn.isOpen_inter_preimage χ.continuousOn χ.open_source hV
  have hxW : e x ∈ χ.source ∩ χ ⁻¹' V := by
    refine ⟨hxtrg,?_⟩
    change e.symm (e x) ∈ V
    rw [e.left_inv hxsrc]
    exact hx
  obtain ⟨C,hC,hxC,hCW⟩ := exists_compact_subset hW hxW
  refine ⟨χ,C,hC,(fun z hz => (hCW hz).1),?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    exact (hCW hz).2
  · exact ⟨e x,hxC,e.left_inv hxsrc⟩

/-- Every compact region has an actual finite compact-coordinate chart cover
inside any prescribed open neighborhood, with an interior cover as well. -/
theorem exists_finite_compact_chart_cover (T V : Set M)
    (hT : IsCompact T) (hV : IsOpen V) (hTV : T ⊆ V) :
    ∃ (ι : Type) (_ : Fintype ι)
      (χ : ι → OpenPartialHomeomorph Euclidean4 M) (C : ι → Set Euclidean4),
      (∀ i, IsCompact (C i)) ∧
      (∀ i, C i ⊆ (χ i).source) ∧
      (∀ i, χ i '' C i ⊆ V) ∧
      T ⊆ ⋃ i, χ i '' interior (C i) := by
  classical
  choose χ C hC hsrc hsub hx using
    fun x : T => exists_compact_chart_piece hV (hTV x.property)
  have hopen : ∀ x : T, IsOpen (χ x '' interior (C x)) := fun x =>
    (χ x).isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans (hsrc x))
  have hcover : T ⊆ ⋃ x : T, χ x '' interior (C x) := by
    intro x hxT
    exact mem_iUnion.mpr ⟨⟨x,hxT⟩,hx ⟨x,hxT⟩⟩
  obtain ⟨s,hs⟩ := hT.elim_finite_subcover
    (fun x : T => χ x '' interior (C x)) hopen hcover
  refine ⟨↥s,inferInstance,(fun i => χ i.val),(fun i => C i.val),
    (fun i => hC i.val),(fun i => hsrc i.val),(fun i => hsub i.val),?_⟩
  intro x hxT
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hxT)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩

/-- The precise finite list consumed by one exhaustion step. These are
original inverse atlas charts, with compact coordinate pieces inside the
next prescribed exhaustion interior. -/
theorem exists_annular_chart_pieces (K : CompactExhaustion M) (n : ℕ) :
    ∃ (k : ℕ) (χ : Fin k → OpenPartialHomeomorph Euclidean4 M)
      (C : Fin k → Set Euclidean4),
      (∀ i, IsCompact (C i)) ∧
      (∀ i, C i ⊆ (χ i).source) ∧
      (∀ i, χ i '' C i ⊆ interior (K (n+3))) ∧
      K (n+2) ⊆ ⋃ i, χ i '' C i := by
  classical
  obtain ⟨ι,hι,χ,C,hC,hsrc,hsub,hcover⟩ := exists_finite_compact_chart_cover
    (K (n+2)) (interior (K (n+3))) (K.isCompact _) isOpen_interior
    (K.subset_interior_succ (n+2))
  let : Fintype ι := hι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,(fun i => χ (e.symm i)),(fun i => C (e.symm i)),
    (fun i => hC _),(fun i => hsrc _),(fun i => hsub _),?_⟩
  intro x hx
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp (hcover hx)
  refine mem_iUnion.mpr ⟨e i,?_⟩
  simpa only [Equiv.symm_apply_apply] using
    (show χ i y ∈ χ i '' C i from ⟨y,interior_subset hy,rfl⟩)

end LashofCompactChartPieces

#print axioms LashofCompactChartPieces.exists_compact_chart_piece
#print axioms LashofCompactChartPieces.exists_finite_compact_chart_cover
#print axioms LashofCompactChartPieces.exists_annular_chart_pieces
