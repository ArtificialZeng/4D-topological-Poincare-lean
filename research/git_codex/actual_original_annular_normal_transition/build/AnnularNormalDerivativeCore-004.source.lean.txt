import AnnularNormalTransitionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAnnularNormalTransition
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (A : AnnularOverlap F T e N center r coordRadius right)

lemma actual_coordinate_smooth : ContDiffOn ℝ ∞ (actualAnnularCoordinate right e F.H)
    (sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius) := by
  have h : ContMDiffOn ICoord ICoord ∞ (e ∘ F.H)
      (sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius) := by
    unfold ICoord
    nth_rw 1 [modelWithCornersSelf_prod]
    nth_rw 1 [←chartedSpaceSelf_prod]
    exact A.smooth_transition
  exact (outputNormalization right).contDiff.comp_contDiffOn h.contDiffOn

lemma actual_coordinate_local (z : sourceAnnulus center r A.width) :
    IsLocalDiffeomorphAt ICoord ICoord ∞ (actualAnnularCoordinate right e F.H) (z.val,0) := by
  have hIn : (z.val,(0:ℂ))∈sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius :=
    ⟨z.property,mem_ball_self A.normalRadius_pos⟩
  have h : IsLocalDiffeomorphAt ICoord ICoord ∞ (e ∘ F.H) (z.val,0) := by
    unfold ICoord
    nth_rw 1 [modelWithCornersSelf_prod]
    nth_rw 1 [←chartedSpaceSelf_prod]
    exact A.local_diffeomorph ⟨(z.val,0),hIn⟩
  exact IsLocalDiffeomorphAt.comp ICoord (ℂ × ℂ) h
    ((outputNormalization right).toDiffeomorph.isLocalDiffeomorph ((e ∘ F.H) (z.val,0)))

/-- The actual real derivative, not a chosen unrelated splitting. -/
def actualDerivative (z : sourceAnnulus center r A.width) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (actual_coordinate_local A z).mfderivToContinuousLinearEquiv (by simp)

lemma actualDerivative_eq (z : sourceAnnulus center r A.width) :
    (actualDerivative A z).toContinuousLinearMap=
      fderiv ℝ (actualAnnularCoordinate right e F.H) (z.val,0) := by
  change (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
    mfderiv ICoord ICoord (actualAnnularCoordinate right e F.H) (z.val,0)) = _
  rw [mfderiv_eq_fderiv]
  rfl

lemma normalized_zero (z : ℂ) (hz : z∈sourceAnnulus center r A.width) :
    actualAnnularCoordinate right e F.H (z,0)=(z-center,0) := by
  rw [actualAnnularCoordinate,A.zero_formula z hz]
  cases right <;> simp [outputNormalization,axisValue]

/-- Equality on the whole OPEN annulus supplies the horizontal derivative. -/
lemma actualDerivative_horizontal (z : sourceAnnulus center r A.width) (a : ℂ) :
    actualDerivative A z (a,0)=(a,0) := by
  let G := actualAnnularCoordinate right e F.H
  have hOpen : IsOpen (sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius) :=
    isOpen_thickening.prod isOpen_ball
  have hIn : (z.val,(0:ℂ))∈sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius :=
    ⟨z.property,mem_ball_self A.normalRadius_pos⟩
  have hG : HasFDerivAt G (actualDerivative A z).toContinuousLinearMap (z.val,0) := by
    rw [actualDerivative_eq]
    exact ((actual_coordinate_smooth A).contDiffAt (hOpen.mem_nhds hIn)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp := hG.comp z.val (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
  have heq : (fun y : ℂ => G (y,0)) =ᶠ[𝓝 z.val] (fun y : ℂ => (y-center,0)) :=
    Filter.eventuallyEq_of_mem (isOpen_thickening.mem_nhds z.property)
      (fun y hy => normalized_zero A y hy)
  have hlin : HasFDerivAt (fun y : ℂ => (y-center,0))
      (ContinuousLinearMap.inl ℝ ℂ ℂ) z.val := by
    convert! (((hasFDerivAt_id z.val).sub_const center).prodMk
      (hasFDerivAt_const (0:ℂ) z.val)) using 1
  have hh := hcomp.unique (hlin.congr_of_eventuallyEq heq)
  exact congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L a) hh

lemma actualDerivative_continuous :
    Continuous (fun z : sourceAnnulus center r A.width => (actualDerivative A z).toContinuousLinearMap) := by
  have hOpen : IsOpen (sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius) :=
    isOpen_thickening.prod isOpen_ball
  have hf := (actual_coordinate_smooth A).continuousOn_fderiv_of_isOpen hOpen (by simp)
  have h := hf.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun z => ⟨z.property,mem_ball_self A.normalRadius_pos⟩)
  exact h.congr (fun z => (actualDerivative_eq A z).symm)

end Poincare4D.ActualOriginalAnnularNormalTransition
