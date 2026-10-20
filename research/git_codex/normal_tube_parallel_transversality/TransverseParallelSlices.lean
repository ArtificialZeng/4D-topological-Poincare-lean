import TubeMeetingChainRule
import ParallelSliceNormalFrame
import NormalProjectionComplement

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming TransverseSphereIntersections OriginalSmoothSphereTubes

section Algebra
variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem isCompl_reflect_equiv (C : A≃ₗ[ℝ] B) (p q : Submodule ℝ A)
    (h : IsCompl (p.map C.toLinearMap) (q.map C.toLinearMap)) : IsCompl p q := by
  have h' := Submodule.isCompl_map C.symm h
  have hi (s : Submodule ℝ A) : (s.map C.toLinearMap).map C.symm.toLinearMap=s := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      change C.symm (C z)∈s
      rw [C.symm_apply_apply]
      exact hz
    · intro hx
      exact ⟨C x,⟨x,hx,rfl⟩,C.symm_apply_apply x⟩
  rw [hi,hi] at h'
  exact h'
end Algebra

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : CellBoundary 3→X) (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)

/-- Real normal regularity implies true complementarity of the ORIGINAL
sphere's df and the SAME tube parallel slice's df in their actual common
physical tangent fiber. DS091 supplies precisely the finite-dimensional
normal-projection complement lemma; no rank/complement certificate is input. -/
theorem parallel_slice_transverse_of_regular_value (a : NormalBall r)
    (hreg : ∀v : normalDomain O f hf,normalReading O T f hf v=a.val→
      Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T f hf) v))
    (u v : CellBoundary 3) (h : normalSlice O T a u=f v) :
    MeetTransverseAt (normalSlice O T a) f u v h := by
  obtain ⟨hv,hw⟩ := normalCoordinates_at_meeting O T f hf a u v h
  let v' : normalDomain O f hf := ⟨v,hv⟩
  have hn : normalReading O T f hf v'=a.val := by
    change (normalCoordinates O T f hf v').1.val=a.val
    rw [hw]
  have hs := representedNormalDerivative_surjective_fst O T f hf v' (hreg v' hn)
  have ht := (surjective_fst_comp_iff_isCompl_inr_range (representedNormalDerivative O T f hf v')).mp hs
  let C := coordinateTubeDerivativeAt O T (a,u)
  have hm := Submodule.isCompl_map C.toLinearEquiv ht
  have hleft : (C.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2)).range=
      (ContinuousLinearMap.inr ℝ E2 E2).range.map C.toLinearEquiv.toLinearMap := by
    convert representDerivative_range (ContinuousLinearEquiv.refl ℝ E2) C
      (ContinuousLinearMap.inr ℝ E2 E2) using 1
    rfl
  have hright : (C.toContinuousLinearMap.comp (representedNormalDerivative O T f hf v')).range=
      (representedNormalDerivative O T f hf v').range.map C.toLinearEquiv.toLinearMap := by
    convert representDerivative_range (ContinuousLinearEquiv.refl ℝ E2) C
      (representedNormalDerivative O T f hf v') using 1
    rfl
  rw [←hleft,←hright] at hm
  change IsCompl
    ((coordinateTubeDerivativeAt O T (a,u)).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2)).range
    ((coordinateTubeDerivativeAt O T (a,u)).toContinuousLinearMap.comp (representedNormalDerivative O T f hf v')).range at hm
  rw [←representedSliceDerivative O T a u,represented_meeting_chain_rule O T f hf a u v' h hw,
    representDerivative_range,representDerivative_range] at hm
  exact isCompl_reflect_equiv (chartTangentEquiv (𝓡∂ 4) (normalSlice O T a u)).toLinearEquiv _ _ hm

variable [T2Space X]

include hf in
/-- The genuine local transversality producer: arbitrary small actual normal
slices of the ENTIRE original S2, from Sard and true tube geometry. No
transverse-position/regular-value/finite-set hypothesis is supplied. -/
theorem exists_small_transverse_parallel_slice (hr : 0<r) {ε : ℝ} (hε : 0<ε) :
    ∃a : NormalBall r,‖a.val‖<ε ∧
      ∀u v (h : normalSlice O T a u=f v),MeetTransverseAt (normalSlice O T a) f u v h := by
  obtain ⟨a,ha,hreg⟩ := exists_small_regular_normal_value hr O T f hf hε
  exact ⟨a,ha,parallel_slice_transverse_of_regular_value O T f hf a hreg⟩

include hf in
/-- Direct finite-meeting consumer with the original f's actual existing
frame. The NEW slice's frame, smoothness and closed embedding are internally
constructed at exactly the produced a in the SAME original tube. -/
theorem exists_small_finite_transverse_parallel_slice (hr : 0<r)
    (Cf : ContinuousNormalFrame f) {ε : ℝ} (hε : 0<ε) :
    ∃a : NormalBall r,‖a.val‖<ε ∧
      (∀u v (h : normalSlice O T a u=f v),MeetTransverseAt (normalSlice O T a) f u v h) ∧
      {q : CellBoundary 3×CellBoundary 3 | normalSlice O T a q.1=f q.2}.Finite ∧
      (range (normalSlice O T a)∩range f).Finite := by
  obtain ⟨a,ha,ht⟩ := exists_small_transverse_parallel_slice O T f hf hr hε
  refine ⟨a,ha,ht,?_,?_⟩
  · exact finite_transverse_parameter_meetings _ _ (normalSlice_smooth O T a) hf
      (normalSlice_closedEmbedding O T a) (parallelSliceFrame O T a) Cf ht
  · exact finite_transverse_sphere_intersection _ _ (normalSlice_smooth O T a) hf
      (normalSlice_closedEmbedding O T a) (parallelSliceFrame O T a) Cf ht

end Poincare4D.NormalTubeParallelTransversality
