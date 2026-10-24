import BoundaryDimensionRaw
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryDimension
open Set MeasureTheory
open ActualFiniteRegularBoundaryAtlas ActualFiniteBoundaryTransitions

variable {n : ℕ} {sign : Fin n → Bool} (C D : RegularChart sign)
  [Nonempty C.domain] [Nonempty D.domain]

/-- Arbitrary subsets, including the non-convex refined corner pieces. The
current differentiable Hausdorff-dimension theorem needs no convexity. -/
theorem coordChange_dimH_le (S : Set E) (hS : S ⊆ overlap C D) :
    dimH (coordChange C D '' S) ≤ dimH S := by
  have hcover : S = ⋃ r : RefinementIndex n, S ∩ refinement C D r := by
    rw [← inter_iUnion,refinement_covers C D,inter_eq_left.mpr hS]
  have hd (r : RefinementIndex n) :
      DifferentiableOn ℝ (coordChange C D) (S ∩ refinement C D r) := by
    intro x hx
    exact ((refinement_smooth C D r x hx.2).mono inter_subset_right).differentiableWithinAt (by simp)
  calc
    dimH (coordChange C D '' S) = dimH (⋃ r : RefinementIndex n,
        coordChange C D '' (S ∩ refinement C D r)) := by
      conv_lhs => rw [hcover,image_iUnion]
    _ = ⨆ r : RefinementIndex n, dimH (coordChange C D '' (S ∩ refinement C D r)) := dimH_iUnion _
    _ ≤ dimH S := iSup_le fun r => (hd r).dimH_image_le.trans (dimH_mono inter_subset_left)

theorem coordChange_reverse_image (S : Set E) (hS : S ⊆ overlap C D) :
    coordChange D C '' (coordChange C D '' S) = S := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    rwa [coordChange_inverse C D (hS hz)]
  · intro hx
    exact ⟨coordChange C D x,⟨x,hx,rfl⟩,coordChange_inverse C D (hS hx)⟩

/-- The actual original coordinate homeomorphism preserves Hausdorff dimension. -/
theorem coordChange_dimH_eq (S : Set E) (hS : S ⊆ overlap C D) :
    dimH (coordChange C D '' S) = dimH S := by
  apply le_antisymm (coordChange_dimH_le C D S hS)
  have himage : coordChange C D '' S ⊆ overlap D C := by
    rintro _ ⟨x,hx,rfl⟩
    exact coordChange_mapsTo C D (hS hx)
  have h := coordChange_dimH_le D C (coordChange C D '' S) himage
  rwa [coordChange_reverse_image C D S hS] at h

theorem boundaryDimensionTarget_holds : boundaryDimensionTarget :=
  ⟨boundaryTransitionsTarget_holds,fun _ _ C D _ _ S hS => coordChange_dimH_eq C D S hS⟩

theorem exact_consumer : boundaryDimensionTarget := exactRaw boundaryDimensionTarget_holds

end Poincare4D.ActualFiniteBoundaryDimension
