import AnnularNormalDerivativeCore
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

/-- Existing actual-quotient transition algebra supplies invertibility of the
normal block, including its literal inverse; no abstract GL2 success input. -/
def actualNormalBlock (z : sourceAnnulus center r A.width) : ℂ ≃L[ℝ] ℂ :=
  normalChangeEquiv (ContinuousLinearMap.inl ℝ ℂ ℂ) (actualDerivative A z)
    (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)) (actualDerivative_horizontal A z) (fun _ => rfl)

lemma actualNormalBlock_apply (z : sourceAnnulus center r A.width) (w : ℂ) :
    actualNormalBlock A z w=(actualDerivative A z (0,w)).2 := rfl

lemma actualNormalBlock_inverse (z : sourceAnnulus center r A.width) (w : ℂ) :
    (actualNormalBlock A z).symm w=((actualDerivative A z).symm (0,w)).2 := rfl

lemma actualNormalBlock_continuous :
    Continuous (fun z : sourceAnnulus center r A.width => (actualNormalBlock A z).toContinuousLinearMap) := by
  have heq : (fun z : sourceAnnulus center r A.width => (actualNormalBlock A z).toContinuousLinearMap) =
      (fun z => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((actualDerivative A z).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) := by
    funext z; ext w; rfl
  rw [heq]
  have h := actualDerivative_continuous A
  fun_prop

lemma actualNormalBlock_inverse_continuous :
    Continuous (fun z : sourceAnnulus center r A.width => (actualNormalBlock A z).symm.toContinuousLinearMap) := by
  have hInv (z : sourceAnnulus center r A.width) :
      Ring.inverse (actualNormalBlock A z).toContinuousLinearMap =
        (actualNormalBlock A z).symm.toContinuousLinearMap := by
    rw [ContinuousLinearMap.ringInverse_eq_inverse,ContinuousLinearMap.inverse_equiv]
  have hAt (z : sourceAnnulus center r A.width) :
      ContinuousAt Ring.inverse (actualNormalBlock A z).toContinuousLinearMap := by
    convert! NormedRing.inverse_continuousAt
      ((ContinuousLinearEquiv.unitsEquiv ℝ ℂ).symm (actualNormalBlock A z)) using 1
  have hfun : (fun z : sourceAnnulus center r A.width => (actualNormalBlock A z).symm.toContinuousLinearMap) =
      (fun z => Ring.inverse (actualNormalBlock A z).toContinuousLinearMap) :=
    funext (fun z => (hInv z).symm)
  rw [hfun,continuous_iff_continuousAt]
  intro z
  exact (hAt z).comp (f := fun x : sourceAnnulus center r A.width =>
    (actualNormalBlock A x).toContinuousLinearMap)
    ((actualNormalBlock_continuous A).continuousAt (x := z))

/-- All fields refer to the SAME actual annular overlap. -/
def actualAnnularNormalTransition : AnnularNormalTransition center A where
  derivative := actualDerivative A
  derivative_eq := actualDerivative_eq A
  horizontal := actualDerivative_horizontal A
  normal := actualNormalBlock A
  normal_eq := actualNormalBlock_apply A
  inverse_eq := actualNormalBlock_inverse A
  derivative_continuous := actualDerivative_continuous A
  normal_continuous := actualNormalBlock_continuous A
  inverse_continuous := actualNormalBlock_inverse_continuous A

theorem annularNormalTransitionTarget_holds : annularNormalTransitionTarget := by
  intro X _ _ _ _ d S R U F T e N center r coordRadius right A
  exact ⟨actualAnnularNormalTransition A⟩

end Poincare4D.ActualOriginalAnnularNormalTransition
#print axioms Poincare4D.ActualOriginalAnnularNormalTransition.annularNormalTransitionTarget_holds
