import Poincare4D.SectionZeros
import Poincare4D.NormalGraphCoreFrame

/-! The actual cutoff normal field has the polynomial derivative near its
actual zeros. The eventual equality is proved by the cutoff construction;
it is not supplied as a hypothesis or used to replace the global field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPushOffGerms
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingPushOff
open KinkyPlumbing (planeTwist)
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def actualNormal (negative : Bool) (w z : Plane) : Plane :=
  w*planeTwist (!negative) (NormalSectionConstruction.field z)

theorem actualNormal_eventuallyEq (negative b : Bool) (w : Plane) :
    actualNormal negative w =ᶠ[𝓝 (NormalSectionZeros.zeroPoint b)]
      NormalSectionLocalIndices.normalGraph negative w :=
  NormalSectionZeros.normalField_eventuallyEq_polynomial negative b w

theorem hasFDerivAt_actualNormal_zero (negative b : Bool) (w : Plane) :
    HasFDerivAt (actualNormal negative w)
      (NormalSectionLocalIndices.normalDerivative negative w (NormalSectionZeros.zeroPoint b))
        (NormalSectionZeros.zeroPoint b) :=
  (NormalSectionLocalIndices.hasFDerivAt_normalGraph negative w _).congr_of_eventuallyEq
    (actualNormal_eventuallyEq negative b w)

theorem fderiv_actualNormal_zero (negative b : Bool) (w : Plane) :
    fderiv ℝ (actualNormal negative w) (NormalSectionZeros.zeroPoint b)=
      NormalSectionLocalIndices.normalDerivative negative w (NormalSectionZeros.zeroPoint b) :=
  (hasFDerivAt_actualNormal_zero negative b w).fderiv

def actualGraph (negative : Bool) (w z : Plane) : Ambient := (z,actualNormal negative w z)

theorem hasFDerivAt_actualGraph_zero (negative b : Bool) (w : Plane) :
    HasFDerivAt (actualGraph negative w)
      ((ContinuousLinearMap.id ℝ Plane).prod
        (NormalSectionLocalIndices.normalDerivative negative w (NormalSectionZeros.zeroPoint b)))
          (NormalSectionZeros.zeroPoint b) :=
  (hasFDerivAt_id _).prodMk (hasFDerivAt_actualNormal_zero negative b w)

theorem fderiv_actualGraph_zero (negative b : Bool) (w : Plane) :
    fderiv ℝ (actualGraph negative w) (NormalSectionZeros.zeroPoint b)=
      (ContinuousLinearMap.id ℝ Plane).prod
        (NormalSectionLocalIndices.normalDerivative negative w (NormalSectionZeros.zeroPoint b)) :=
  (hasFDerivAt_actualGraph_zero negative b w).fderiv

/-- Actual ordered derivatives, first the cutoff graph, then the original core. -/
def outsideFrame (negative b : Bool) (w : NormalDisk) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (actualGraph negative (w:Plane)) (NormalSectionZeros.zeroPoint b)).coprod
    (fderiv ℝ (PlumbingPushOffLocalSigns.leftPushOff 0) (NormalSectionZeros.zeroPoint b))

theorem outsideFrame_eq (negative b : Bool) (w : NormalDisk) :
    outsideFrame negative b w=NormalSectionLocalIndices.graphCoreFrame negative (w:Plane)
      (NormalSectionLocalIndices.zeroPoint b) (NormalSectionLocalIndices.zeroPoint b) := by
  rw [outsideFrame,fderiv_actualGraph_zero]
  simp only [NormalSectionLocalIndices.graphCoreFrame,NormalSectionLocalIndices.fderiv_graphMap,
    PlumbingPushOffLocalSigns.fderiv_leftPushOff]
  cases b <;> rfl

theorem det_outsideFrame (negative b : Bool) (w : NormalDisk) :
    (outsideFrame negative b w).toLinearMap.det=
      if negative then ‖(w:Plane)‖^2/9 else -(‖(w:Plane)‖^2/9) := by
  rw [outsideFrame_eq]
  exact NormalSectionLocalIndices.det_intersectionFrame negative b (w:Plane)

theorem bijective_outsideFrame (negative b : Bool) (w : NormalDisk) (hw : (w:Plane)≠0) :
    Function.Bijective (outsideFrame negative b w) := by
  rw [outsideFrame_eq]
  exact NormalSectionLocalIndices.bijective_intersectionFrame negative b (w:Plane) hw

theorem actualNormal_zero (negative b : Bool) (w : Plane) :
    actualNormal negative w (NormalSectionZeros.zeroPoint b)=0 := by
  have hz : NormalSectionConstruction.field (NormalSectionZeros.zeroPoint b)=0 := by
    apply (NormalSectionZeros.field_eq_zero_iff _).mpr
    cases b <;> simp
  simp [actualNormal,hz]

end Poincare4D.CorrectedPushOffGerms
