import GroupLabelAnchor

noncomputable section
set_option autoImplicit false
open Set Topology unitInterval
namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w

/-- The actual time slice of the retained joint sheet map. -/
def trackedWhiskerSlice {X : Type u} {V : Type w}
    [TopologicalSpace X] [TopologicalSpace V]
    (F : C(unitInterval × X,V)) (t : unitInterval) : C(X,V) :=
  ⟨fun x => F (t,x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Actual based labels along a simultaneous source track with a fixed reserved base. -/
def trackedWhiskerTarget : Prop :=
∀ (X : Type u) (Y : Type v) (V : Type w)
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
      whiskeredIntersectionLabel W1 (hHit 1) p1 q1

#print axioms trackedWhiskerTarget
end Poincare4D.ActualOriginalResidualGroupLabels
