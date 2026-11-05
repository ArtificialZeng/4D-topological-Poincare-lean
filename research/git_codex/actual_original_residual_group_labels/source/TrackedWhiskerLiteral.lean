import TrackedWhiskerTarget

noncomputable section
set_option autoImplicit false
open Set Topology unitInterval
namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w

theorem trackedWhiskerTarget_iff_literal :
    trackedWhiskerTarget.{u,v,w} ↔
      (∀ (X : Type u) (Y : Type v) (V : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (F : C(unitInterval × X,V)) (g : C(Y,V)) (xBase : X) (yBase : Y)
    (hBase : ∀ t : unitInterval, F (t,xBase)=g yBase)
    (a : C(unitInterval,X)) (b : C(unitInterval,Y))
    (hHit : ∀ t : unitInterval, F (t,a t)=g (b t))
    (p0 : Path xBase (a 0)) (p1 : Path xBase (a 1))
    (q0 : Path yBase (b 0)) (q1 : Path yBase (b 1)),
    let W0 := retainedUnitWhiskers (trackedWhiskerSlice F 0) g xBase yBase (hBase 0)
    let W1 := retainedUnitWhiskers (trackedWhiskerSlice F 1) g xBase yBase (hBase 1)
    whiskeredIntersectionLabel W0 (hHit 0) p0 q0 =
      whiskeredIntersectionLabel W1 (hHit 1) p1 q1) := Iff.rfl

#print axioms trackedWhiskerTarget_iff_literal
end Poincare4D.ActualOriginalResidualGroupLabels
