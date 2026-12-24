import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ScaleTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AnchoredWhitneyEnvelopes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The initial Casson move supports are prepared much finer than the
second Whitney family. Both three-link carrier-envelope enlargements and
both actual circle-to-framed-disc constructions fit in the scale budget. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Radius of the final disc-disc Whitney geometry, before one envelope enlargement. -/
def p1aPreparedDiscWhitneyRadius (η : ControlRadius) : ControlRadius :=
  chainControlRadius (p1aFineStage3Radius η) 3 (by omega)

/-- Radius of the cleaned disc/dual families, chosen to allow another
actual Whitney circle construction. -/
def p1aPreparedCassonRadius (η : ControlRadius) : ControlRadius :=
  stage3WhitneySourceRadius (p1aPreparedDiscWhitneyRadius η)

/-- Radius of initial mixed Whitney carriers, before their three-link
per-sheet enlargement. -/
def p1aPreparedMixedWhitneyRadius (η : ControlRadius) : ControlRadius :=
  chainControlRadius (p1aPreparedCassonRadius η) 3 (by omega)

def p1aPreparedBalancedRadius (η : ControlRadius) : ControlRadius :=
  stage3WhitneySourceRadius (p1aPreparedMixedWhitneyRadius η)

def p1aPreparedGeometricRadius (η : ControlRadius) : ControlRadius :=
  stage3WhitneyInputRadius (p1aPreparedMixedWhitneyRadius η)

lemma stage3WhitneySourceRadius_le_loop (δW : ControlRadius) (t : HalfLine) :
    stage3WhitneySourceRadius δW t ≤ stage3WhitneyLoopRadius δW t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    (chainControlRadius_le_self _ (by omega) t)

lemma stage3WhitneyLoopRadius_le_self (δW : ControlRadius) (t : HalfLine) :
    stage3WhitneyLoopRadius δW t ≤ δW t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (chainControlRadius_le_self _ (by omega) t))

lemma stage3WhitneySourceRadius_le_twoHop (δW : ControlRadius) (t : HalfLine) :
    stage3WhitneySourceRadius δW t ≤ chainControlRadius δW 2 (by omega) t := by
  unfold stage3WhitneySourceRadius stage3WhitneyLoopRadius
  exact (chainControlRadius_le_self _ (by omega) t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t)))

lemma p1aPreparedBalancedRadius_le_casson (η : ControlRadius) (t : HalfLine) :
    p1aPreparedBalancedRadius η t ≤ p1aPreparedCassonRadius η t :=
  (stage3WhitneySourceRadius_le_loop _ t).trans
    ((stage3WhitneyLoopRadius_le_self _ t).trans
      (chainControlRadius_le_self _ (by omega) t))

lemma p1aPreparedGeometricRadius_le_old (η : ControlRadius) (t : HalfLine) :
    p1aPreparedGeometricRadius η t ≤ p1aGeometricRadius η t := by
  have hLip : ∀ x y, |p1aPreparedMixedWhitneyRadius η x - p1aPreparedMixedWhitneyRadius η y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hle : p1aPreparedMixedWhitneyRadius η t ≤ p1aFineStage3Radius η t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((stage3WhitneySourceRadius_le_loop _ t).trans
        ((stage3WhitneyLoopRadius_le_self _ t).trans (chainControlRadius_le_self _ (by omega) t)))
  unfold p1aPreparedGeometricRadius
  rw [stage3WhitneyInputRadius_eq_div _ hLip, p1aGeometricRadius_eq_div]
  linarith [(p1aFineStage3Radius η).pos t]

lemma p1aPreparedGeometricRadius_le_mixedLoop (η : ControlRadius) (t : HalfLine) :
    p1aPreparedGeometricRadius η t ≤
      stage3WhitneyLoopRadius (p1aPreparedMixedWhitneyRadius η) t :=
  stage3WhitneyInputRadius_le_loop _ t

lemma p1aPreparedGeometricRadius_le_discLoop (η : ControlRadius) (t : HalfLine) :
    p1aPreparedGeometricRadius η t ≤
      stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius η) t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    ((p1aPreparedBalancedRadius_le_casson η t).trans
      (stage3WhitneySourceRadius_le_loop _ t))

#print axioms p1aPreparedGeometricRadius_le_old
#print axioms p1aPreparedGeometricRadius_le_discLoop
end Poincare4DModern.Core
