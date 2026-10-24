import BoundaryTransitionsTopology

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryTransitions
open Set Topology Function
open scoped ContDiff
open ActualFiniteRegularBoundaryAtlas
open ActualClosedReadoutTransitionsNext (Index change)
open ActualClosedReadoutTransitionsProof (readout_relation change_contDiff)

variable {n : ℕ} {sign : Fin n → Bool} (C D : RegularChart sign)
  [Nonempty C.domain] [Nonempty D.domain]

theorem refinement_subset (r : RefinementIndex n) : refinement C D r ⊆ overlap C D :=
  fun _ hx => hx.1

/-- The source and target physical piece labels and affine label cover every
actual overlap point, without assuming a successful coordinate identity. -/
theorem refinement_covers : (⋃ r : RefinementIndex n, refinement C D r) = overlap C D := by
  apply Subset.antisymm
  · exact iUnion_subset (refinement_subset C D)
  · intro x hx
    obtain ⟨i,hi⟩ := C.pieces_cover (sourceParam C x).val (sourceParam C x).property
    obtain ⟨j,hj⟩ := D.pieces_cover (targetParam D (pointMap C x)).val (targetParam D (pointMap C x)).property
    have hv := C.physical i (sourceParam C x) hi
    change PhysicalReadout sign (pointMap C x) (C.extension i (param C (sourceParam C x))) at hv
    rw [param_sourceParam C hx.1] at hv
    have hw := D.physical j (targetParam D (pointMap C x)) hj
    change PhysicalReadout sign (D.map (targetParam D (pointMap C x))) (D.extension j (coordChange C D x)) at hw
    rw [map_targetParam D hx.2] at hw
    obtain ⟨k,hk⟩ := readout_relation sign (pointMap C x) _ _ hv hw
    exact mem_iUnion.mpr ⟨(i,j,k),hx,hi,hj,hk⟩

/-- Closedness is in the original overlap subtype, including its boundary. -/
theorem refinement_closed (r : RefinementIndex n) :
    IsClosed {x : overlap C D | x.val ∈ refinement C D r} := by
  have hsrc : Continuous (fun x : overlap C D => sourceParam C x.val) :=
    continuousOn_iff_continuous_domRestrict.mp ((sourceParam_continuous C).mono inter_subset_left)
  have htar : Continuous (fun x : overlap C D => targetParam D (pointMap C x.val)) :=
    continuousOn_iff_continuous_domRestrict.mp (targetPoint_continuous C D)
  have hT : Continuous (fun x : overlap C D => coordChange C D x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (coordChange_continuous C D)
  have h1 := (C.closed_piece r.1).preimage (continuous_subtype_val.comp hsrc)
  have h2 := (D.closed_piece r.2.1).preimage (continuous_subtype_val.comp htar)
  have h3 := isClosed_eq ((D.smooth r.2.1).continuous.comp hT)
    ((change_contDiff sign r.2.2).continuous.comp
      ((C.smooth r.1).continuous.comp (continuous_subtype_val : Continuous (fun x : overlap C D => x.val))))
  have hset : {x : overlap C D | x.val ∈ refinement C D r} =
      (fun x : overlap C D => (sourceParam C x.val).val) ⁻¹' C.piece r.1 ∩
      ((fun x : overlap C D => (targetParam D (pointMap C x.val)).val) ⁻¹' D.piece r.2.1 ∩
      {x : overlap C D | D.extension r.2.1 (coordChange C D x.val) =
        change sign r.2.2 (C.extension r.1 x.val)}) := by
    ext x
    change (x.val ∈ overlap C D ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    exact and_iff_right x.property
  rw [hset]
  exact h1.inter (h2.inter h3)

/-- Full closed-piece smoothness of the ACTUAL topological coordinate change.
No rank, continuity or physical-coordinate success is supplied by the caller. -/
theorem refinement_smooth (r : RefinementIndex n) (x : E) (hx : x ∈ refinement C D r) :
    ContDiffWithinAt ℝ ∞ (coordChange C D) (refinement C D r) x := by
  apply ActualBoundaryPieceInverses.relative_transition hx
    (regularChart_inverse sign D r.2.1 (targetParam D (pointMap C x)) hx.2.2.1)
    (((change_contDiff sign r.2.2).comp (C.smooth r.1)).contDiffAt)
    (((coordChange_continuous C D).mono (refinement_subset C D r)) x hx)
  exact fun _ hy => hy.2.2.2

end Poincare4D.ActualFiniteBoundaryTransitions
