import FullFootNormalCore
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualIntegerFramingObstruction
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (A : AnnularOverlap F T e N center r coordRadius right)
  (D : AnnularNormalTransition center A)
  (E : FullFootNormalData F e N center r coordRadius right)

/-- SAME coordinate derivative determines SAME real normal operator on the
ENTIRE overlap of the old annulus and new full-foot room. -/
theorem full_foot_normal_agreement (z : sourceAnnulus center r A.width) (hz : z.val∈E.room.base) :
    E.normal ⟨z.val,hz⟩=D.normal z := by
  apply ContinuousLinearEquiv.ext
  funext w
  rw [E.normal_eq,D.normal_eq]
  change (((E.derivative ⟨z.val,hz⟩).toContinuousLinearMap) (0,w)).2=
    (((D.derivative z).toContinuousLinearMap) (0,w)).2
  rw [E.derivative_eq,D.derivative_eq]

/-- The actual inverse block's first column is nonzero by invertibility. -/
lemma inverse_first_nonzero (L : ℂ ≃L[ℝ] ℂ) : L.symm 1≠0 := by
  intro h
  have hh : (1:ℂ)=0 := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using congrArg L h
  exact one_ne_zero hh

/-- Old actual selected annular normal operator, not reselected coordinates. -/
def selectedInverseLoop : C(Circle,Punctured) where
  toFun u := ⟨(D.normal (annularCirclePoint A u)).symm 1,inverse_first_nonzero _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h := D.inverse_continuous.comp (annularCirclePoint_continuous A)
    exact h.clm_apply continuous_const

/-- Genuine nonzero extension over ENTIRE original FOOT in SAME free frame. -/
def fullFootInverseExtension : C(closedBall center r,Punctured) where
  toFun z := ⟨(E.normal ⟨z.val,E.room.foot_inside z.property⟩).symm 1,inverse_first_nonzero _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hf : Continuous (fun z : closedBall center r =>
        (⟨z.val,E.room.foot_inside z.property⟩ : E.room.base)) :=
      continuous_subtype_val.subtype_mk _
    exact (E.inverse_continuous.comp hf).clm_apply continuous_const

/-- Exact original source-circle parametrization into the actual closed foot. -/
def footBoundaryMap : C(Circle,closedBall center r) where
  toFun u := ⟨center+r•(u:ℂ),by
    simp [abs_of_pos E.room.radius_pos]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

lemma fullFootInverseExtension_boundary (u : Circle)
    (hz : (annularCirclePoint A u).val∈closedBall center r) :
    fullFootInverseExtension E ⟨(annularCirclePoint A u).val,hz⟩=selectedInverseLoop A D u := by
  apply Subtype.ext
  change (E.normal ⟨(annularCirclePoint A u).val,E.room.foot_inside hz⟩).symm 1=
    (D.normal (annularCirclePoint A u)).symm 1
  rw [full_foot_normal_agreement A D E]

include E in
/-- The convex FOOT is contractible (via its ordinary affine contraction),
not the punctured residual. Actual nonzero extension implies actual loop nullity. -/
theorem selectedInverseLoop_nullhomotopic : (selectedInverseLoop A D).Nullhomotopic := by
  let : ContractibleSpace (closedBall center r) := contractibleSpace_closedBall E.room.radius_pos.le
  have hId := id_nullhomotopic (closedBall center r)
  have hExt : (fullFootInverseExtension E).Nullhomotopic := by
    simpa using hId.comp_right (fullFootInverseExtension E)
  have h := hExt.comp_left (footBoundaryMap E)
  have heq : (fullFootInverseExtension E).comp (footBoundaryMap E)=selectedInverseLoop A D := by
    ext u
    exact congrArg Subtype.val (fullFootInverseExtension_boundary A D E u (footBoundaryMap E u).property)
  rw [heq] at h
  exact h

end Poincare4D.ActualOriginalPlumbingNormalLoop
