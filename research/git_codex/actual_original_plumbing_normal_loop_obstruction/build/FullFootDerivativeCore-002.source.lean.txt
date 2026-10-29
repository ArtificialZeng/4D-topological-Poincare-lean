import FullFootRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualNormalTransition ActualOriginalAnnularNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootRoom F e N center r coordRadius right)

lemma foot_coordinate_smooth : ContDiffOn ℝ ∞ (actualAnnularCoordinate right e F.H)
    (E.base ×ˢ ball (0:ℂ) E.normalRadius) := by
  have h : ContMDiffOn ICoord ICoord ∞ (e ∘ F.H)
      (E.base ×ˢ ball (0:ℂ) E.normalRadius) := by
    unfold ICoord
    nth_rw 1 [modelWithCornersSelf_prod]
    nth_rw 1 [←chartedSpaceSelf_prod]
    exact E.smooth_transition
  exact (outputNormalization right).contDiff.comp_contDiffOn h.contDiffOn

lemma foot_coordinate_local (z : E.base) :
    IsLocalDiffeomorphAt ICoord ICoord ∞ (actualAnnularCoordinate right e F.H) (z.val,0) := by
  have hIn : (z.val,(0:ℂ))∈E.base ×ˢ ball (0:ℂ) E.normalRadius :=
    ⟨z.property,mem_ball_self E.normalRadius_pos⟩
  have h : IsLocalDiffeomorphAt ICoord ICoord ∞ (e ∘ F.H) (z.val,0) := by
    unfold ICoord
    nth_rw 1 [modelWithCornersSelf_prod]
    nth_rw 1 [←chartedSpaceSelf_prod]
    exact E.local_diffeomorph ⟨(z.val,0),hIn⟩
  exact IsLocalDiffeomorphAt.comp ICoord (ℂ × ℂ) h
    ((outputNormalization right).toDiffeomorph.isLocalDiffeomorph ((e ∘ F.H) (z.val,0)))

/-- The actual real derivative, not a chosen unrelated splitting. -/
def footDerivative (z : E.base) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (foot_coordinate_local E z).mfderivToContinuousLinearEquiv (by simp)

lemma footDerivative_eq (z : E.base) :
    (footDerivative E z).toContinuousLinearMap=
      fderiv ℝ (actualAnnularCoordinate right e F.H) (z.val,0) := by
  change (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
    mfderiv ICoord ICoord (actualAnnularCoordinate right e F.H) (z.val,0)) = _
  rw [mfderiv_eq_fderiv]
  rfl

lemma foot_normalized_zero (z : ℂ) (hz : z∈E.base) :
    actualAnnularCoordinate right e F.H (z,0)=(z-center,0) := by
  rw [actualAnnularCoordinate,E.zero_formula z hz]
  cases right <;> simp [outputNormalization,axisValue]

/-- Equality on the whole OPEN annulus supplies the horizontal derivative. -/
lemma footDerivative_horizontal (z : E.base) (a : ℂ) :
    footDerivative E z (a,0)=(a,0) := by
  let G := actualAnnularCoordinate right e F.H
  have hOpen : IsOpen (E.base ×ˢ ball (0:ℂ) E.normalRadius) :=
    E.base_open.prod isOpen_ball
  have hIn : (z.val,(0:ℂ))∈E.base ×ˢ ball (0:ℂ) E.normalRadius :=
    ⟨z.property,mem_ball_self E.normalRadius_pos⟩
  have hG : HasFDerivAt G (footDerivative E z).toContinuousLinearMap (z.val,0) := by
    rw [footDerivative_eq]
    exact ((foot_coordinate_smooth E).contDiffAt (hOpen.mem_nhds hIn)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp := hG.comp z.val (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
  have heq : (fun y : ℂ => G (y,0)) =ᶠ[𝓝 z.val] (fun y : ℂ => (y-center,0)) :=
    Filter.eventuallyEq_of_mem (E.base_open.mem_nhds z.property)
      (fun y hy => foot_normalized_zero E y hy)
  have hlin : HasFDerivAt (fun y : ℂ => (y-center,0))
      (ContinuousLinearMap.inl ℝ ℂ ℂ) z.val := by
    convert! (((hasFDerivAt_id z.val).sub_const center).prodMk
      (hasFDerivAt_const (0:ℂ) z.val)) using 1
  have hh := hcomp.unique (hlin.congr_of_eventuallyEq heq)
  exact congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L a) hh

lemma footDerivative_continuous :
    Continuous (fun z : E.base => (footDerivative E z).toContinuousLinearMap) := by
  have hOpen : IsOpen (E.base ×ˢ ball (0:ℂ) E.normalRadius) :=
    E.base_open.prod isOpen_ball
  have hf := (foot_coordinate_smooth E).continuousOn_fderiv_of_isOpen hOpen (by simp)
  have h := hf.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun z => ⟨z.property,mem_ball_self E.normalRadius_pos⟩)
  exact h.congr (fun z => (footDerivative_eq E z).symm)

end Poincare4D.ActualOriginalPlumbingNormalLoop
