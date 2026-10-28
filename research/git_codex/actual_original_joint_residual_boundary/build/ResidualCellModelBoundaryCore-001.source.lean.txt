import NativeSourceSphereCoordinates

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualBoundary
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual

theorem image_slice {α β : Type} (f : α → β) (S : Set α) (D : Set β) :
    f '' S∩D=f '' (S∩f ⁻¹' D) := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hD⟩
    exact ⟨x,⟨hx,hD⟩,rfl⟩
  · rintro ⟨x,⟨hx,hD⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hD⟩

/-- Boundary overlaps in the literal original native chart, AND pointwise
marking of every original source circle and both ordered self branches. -/
theorem residualModelBoundaryTarget_holds : residualModelBoundaryTarget := by
  intro X _ _ _ _ cap g S C J hWhole
  have hSource := residualSourceBoundaryTarget_holds X cap g S C J hWhole
  have hPieces (i : JointIndex cap g S C) :
      (((cap '' capResidual J)∪(g '' opposingResidual J))∩
        jointCells J.mixed J.capSelf J.opposingSelf i)=
      (cap '' allCapBoundary J i)∪(g '' allOpposingBoundary J i) := by
    rw [union_inter_distrib_right,image_slice cap (capResidual J),
      image_slice g (opposingResidual J),(hSource i).1,(hSource i).2]
  constructor
  · intro i
    rw [hPieces i,image_union]
    rcases i with p|qc|qg
    · exact congrArg₂ (fun A B : Set (ℂ × ℂ) => A∪B)
        (native_left_sphere_image (J.mixed.localData p))
        (native_right_sphere_image (J.mixed.localData p))
    · change _ '' (cap '' (_∪_))∪_ '' (g '' ∅)=_
      rw [image_union,image_union,image_empty,image_empty,union_empty]
      exact congrArg₂ (fun A B : Set (ℂ × ℂ) => A∪B)
        (native_left_sphere_image (J.capSelf.localData qc).localData)
        (native_right_sphere_image (J.capSelf.localData qc).localData)
    · change _ '' (cap '' ∅)∪_ '' (g '' (_∪_))=_
      rw [image_union,image_union,image_empty,image_empty,empty_union]
      exact congrArg₂ (fun A B : Set (ℂ × ℂ) => A∪B)
        (native_left_sphere_image (J.opposingSelf.localData qg).localData)
        (native_right_sphere_image (J.opposingSelf.localData qg).localData)
  · refine ⟨?_,?_,?_⟩
    · intro p
      exact ⟨native_left_sphere_coordinates (J.mixed.localData p),
        native_right_sphere_coordinates (J.mixed.localData p)⟩
    · intro q
      exact ⟨native_left_sphere_coordinates (J.capSelf.localData q).localData,
        native_right_sphere_coordinates (J.capSelf.localData q).localData⟩
    · intro q
      exact ⟨native_left_sphere_coordinates (J.opposingSelf.localData q).localData,
        native_right_sphere_coordinates (J.opposingSelf.localData q).localData⟩

end Poincare4D.ActualOriginalResidualBoundary
#print axioms Poincare4D.ActualOriginalResidualBoundary.residualModelBoundaryTarget_holds
