import FootProductMapCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)
  (I : FootCoordinateInverse E) (R : ProductTargetRoom E I)

/-- Differentiate the TRUE product identity on the ENTIRE new open room.
The actual inverse differential is forced, not a matching-jet assumption. -/
theorem productChange_zero_derivative (z : ℂ) (hz : z∈R.base) :
    fderiv ℝ (productChange E I) (z,0)=
      (E.derivative ⟨z,R.base_subset hz⟩).symm.toContinuousLinearMap.comp (standardFootLinear E) := by
  let G := actualAnnularCoordinate right e F.H
  let K := productChange E I
  have hIn : (z,(0:ℂ))∈R.base ×ˢ ball (0:ℂ) R.radius := ⟨hz,mem_ball_self R.radius_pos⟩
  have hK : HasFDerivAt K (fderiv ℝ K (z,0)) (z,0) :=
    ((productChange_smooth E I R).contDiffAt
      ((R.base_open.prod isOpen_ball).mem_nhds hIn)).differentiableAt (by simp) |>.hasFDerivAt
  have hG : HasFDerivAt G (E.derivative ⟨z,R.base_subset hz⟩).toContinuousLinearMap (K (z,0)) := by
    have hPoint : K (z,0)=(z,0) := productChange_zero E I R z hz
    rw [hPoint,E.derivative_eq]
    exact ((foot_coordinate_smooth E.room).contDiffAt ((footDomain_open E).mem_nhds
      ⟨R.base_subset hz,mem_ball_self E.room.normalRadius_pos⟩)).differentiableAt (by simp) |>.hasFDerivAt
  have heq : (G ∘ K) =ᶠ[𝓝 (z,(0:ℂ))] standardFootProduct E :=
    Filter.eventuallyEq_of_mem ((R.base_open.prod isOpen_ball).mem_nhds hIn)
      (fun p hp => productChange_identity E I R p hp)
  have hc := (hG.comp (z,0) hK).unique
    ((standardFootProduct_hasFDeriv E (z,0)).congr_of_eventuallyEq heq)
  apply ContinuousLinearMap.ext
  intro v
  apply (E.derivative ⟨z,R.base_subset hz⟩).injective
  have hv := congrArg (fun M : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => M v) hc
  change (E.derivative ⟨z,R.base_subset hz⟩) (fderiv ℝ K (z,0) v)=
    (E.derivative ⟨z,R.base_subset hz⟩)
      ((E.derivative ⟨z,R.base_subset hz⟩).symm (standardFootLinear E v))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hv

lemma productChange_native_normal (z : ℂ) (hz : z∈R.base) (w : ℂ) :
    (mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (productChange E I) (z,0) (0,w)).2=
      (E.normal ⟨z,R.base_subset hz⟩).symm (centerNormal E w) := by
  change ((show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv (IPlane.prod IPlane)
    (IPlane.prod IPlane) (productChange E I) (z,0)) (0,w)).2=_
  rw [product_native_derivative,productChange_zero_derivative E I R z hz]
  change ((E.derivative ⟨z,R.base_subset hz⟩).symm (0,centerNormal E w)).2=_
  exact (E.inverse_eq ⟨z,R.base_subset hz⟩ (centerNormal E w)).symm

end Poincare4D.ActualOriginalFootProduct
