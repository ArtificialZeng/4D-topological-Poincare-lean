import AnnularNormalBlockCore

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

/-- Actual original point parameterization of the SAME source circle. -/
def annularCirclePoint (u : Circle) : sourceAnnulus center r A.width :=
  ⟨center + r • (u:ℂ),A.circle_inside (by
    have hr : 0<r := lt_trans A.width_pos A.width_lt
    simp [add_sub_cancel_left,abs_of_pos hr])⟩

lemma annularCirclePoint_continuous : Continuous (annularCirclePoint A) := by
  apply Continuous.subtype_mk
  fun_prop

/-- An actual loop of REAL GL2 normal operators and its inverse, not a loop
with assumed orientation sign or zero winding. -/
def actualNormalCircleLoop (u : Circle) : ℂ ≃L[ℝ] ℂ :=
  actualNormalBlock A (annularCirclePoint A u)

lemma actualNormalCircleLoop_continuous :
    Continuous (fun u : Circle => (actualNormalCircleLoop A u).toContinuousLinearMap) :=
  (actualNormalBlock_continuous A).comp (annularCirclePoint_continuous A)

lemma actualNormalCircleLoop_inverse_continuous :
    Continuous (fun u : Circle => (actualNormalCircleLoop A u).symm.toContinuousLinearMap) :=
  (actualNormalBlock_inverse_continuous A).comp (annularCirclePoint_continuous A)

lemma actualNormalCircleLoop_operator (u : Circle) (w : ℂ) :
    actualNormalCircleLoop A u w=
      (fderiv ℝ (actualAnnularCoordinate right e F.H)
        (center+r•(u:ℂ),0) (0,w)).2 := by
  change actualNormalBlock A (annularCirclePoint A u) w=_
  rw [actualNormalBlock_apply]
  change ((actualDerivative A (annularCirclePoint A u)).toContinuousLinearMap (0,w)).2=_
  rw [actualDerivative_eq]
  rfl

end Poincare4D.ActualOriginalAnnularNormalTransition
