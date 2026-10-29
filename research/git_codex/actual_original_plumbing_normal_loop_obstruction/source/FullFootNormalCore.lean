import FullFootDerivativeCore
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

/-- Existing actual-quotient transition algebra supplies invertibility of the
normal block, including its literal inverse; no abstract GL2 success input. -/
def footNormalBlock (z : E.base) : ℂ ≃L[ℝ] ℂ :=
  normalChangeEquiv (ContinuousLinearMap.inl ℝ ℂ ℂ) (footDerivative E z)
    (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)) (footDerivative_horizontal E z) (fun _ => rfl)

lemma footNormalBlock_apply (z : E.base) (w : ℂ) :
    footNormalBlock E z w=(footDerivative E z (0,w)).2 := rfl

lemma footNormalBlock_inverse (z : E.base) (w : ℂ) :
    (footNormalBlock E z).symm w=((footDerivative E z).symm (0,w)).2 := rfl

lemma footNormalBlock_continuous :
    Continuous (fun z : E.base => (footNormalBlock E z).toContinuousLinearMap) := by
  have heq : (fun z : E.base => (footNormalBlock E z).toContinuousLinearMap) =
      (fun z => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((footDerivative E z).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) := by
    funext z; ext w; rfl
  rw [heq]
  have h := footDerivative_continuous E
  fun_prop

lemma footNormalBlock_inverse_continuous :
    Continuous (fun z : E.base => (footNormalBlock E z).symm.toContinuousLinearMap) := by
  have hInv (z : E.base) :
      Ring.inverse (footNormalBlock E z).toContinuousLinearMap =
        (footNormalBlock E z).symm.toContinuousLinearMap := by
    rw [ContinuousLinearMap.ringInverse_eq_inverse,ContinuousLinearMap.inverse_equiv]
  have hAt (z : E.base) :
      ContinuousAt Ring.inverse (footNormalBlock E z).toContinuousLinearMap := by
    convert! NormedRing.inverse_continuousAt
      ((ContinuousLinearEquiv.unitsEquiv ℝ ℂ).symm (footNormalBlock E z)) using 1
  have hfun : (fun z : E.base => (footNormalBlock E z).symm.toContinuousLinearMap) =
      (fun z => Ring.inverse (footNormalBlock E z).toContinuousLinearMap) :=
    funext (fun z => (hInv z).symm)
  rw [hfun,continuous_iff_continuousAt]
  intro z
  exact (hAt z).comp (f := fun x : E.base =>
    (footNormalBlock E x).toContinuousLinearMap)
    ((footNormalBlock_continuous E).continuousAt (x := z))

/-- Actual full-foot certificate retaining SAME full family/chart/parameters. -/
def fullFootNormalData : FullFootNormalData F e N center r coordRadius right where
  room := E
  derivative := footDerivative E
  derivative_eq := footDerivative_eq E
  horizontal := footDerivative_horizontal E
  normal := footNormalBlock E
  normal_eq := footNormalBlock_apply E
  inverse_eq := footNormalBlock_inverse E
  derivative_continuous := footDerivative_continuous E
  normal_continuous := footNormalBlock_continuous E
  inverse_continuous := footNormalBlock_inverse_continuous E

theorem fullFootNormalTarget_holds : fullFootNormalTarget := by
  intro X _ _ _ _ f g A B x y q P S right F hFoot
  obtain ⟨E⟩ := full_foot_room_from_plumbing f g A B x y q P S right F hFoot
  exact ⟨fullFootNormalData E⟩

end Poincare4D.ActualOriginalPlumbingNormalLoop
#print axioms Poincare4D.ActualOriginalPlumbingNormalLoop.fullFootNormalTarget_holds
