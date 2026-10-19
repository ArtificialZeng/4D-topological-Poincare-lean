import Poincare4D.CutGeneratorPieces

/-! A whole transverse cut-generator family with the original positive
circle parametrization, obtained from four actual quarter arcs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Poincare4D.CutGeneratorLift
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualParentKirbyBridge BoundaryPeriodicFamily

def firstPath (negative : Bool) (q : Transverse) :
    Path (cutCocore negative false (middleCocore negative q)) (localLift negative (0,q)) where
  toFun t := firstLift negative (t,q)
  continuous_toFun := (firstLift negative).continuous.comp (continuous_id.prodMk continuous_const)
  source' := firstLift_zero negative q
  target' := firstLift_one negative q

def firstLocalPath (negative : Bool) (q : Transverse) :
    Path (localLift negative (0,q)) (localLift negative (halfTime,q)) where
  toFun t := localLift negative (firstLocalTime t,q)
  continuous_toFun := (localLift negative).continuous.comp
    ((show Continuous firstLocalTime by apply Continuous.subtype_mk; fun_prop).prodMk continuous_const)
  source' := congrArg (fun t : I => localLift negative (t,q))
    (Subtype.ext (by norm_num [firstLocalTime]))
  target' := congrArg (fun t : I => localLift negative (t,q))
    (Subtype.ext (by norm_num [firstLocalTime]))

def lastLocalPath (negative : Bool) (q : Transverse) :
    Path (localLift negative (halfTime,q)) (localLift negative (1,q)) where
  toFun t := localLift negative (lastLocalTime t,q)
  continuous_toFun := (localLift negative).continuous.comp
    ((show Continuous lastLocalTime by apply Continuous.subtype_mk; fun_prop).prodMk continuous_const)
  source' := congrArg (fun t : I => localLift negative (t,q))
    (Subtype.ext (by norm_num [lastLocalTime]))
  target' := congrArg (fun t : I => localLift negative (t,q))
    (Subtype.ext (by norm_num [lastLocalTime]))

def lastPath (negative : Bool) (q : Transverse) :
    Path (localLift negative (1,q)) (cutCocore negative true (middleCocore negative q)) where
  toFun t := lastLift negative (t,q)
  continuous_toFun := (lastLift negative).continuous.comp (continuous_id.prodMk continuous_const)
  source' := lastLift_zero negative q
  target' := lastLift_one negative q

/-- Each of the four pieces has one quarter of the unit-interval time.
The middle two pieces traverse the original local arc at the same speed. -/
def cutPath (negative : Bool) (q : Transverse) :
    Path (cutCocore negative false (middleCocore negative q))
      (cutCocore negative true (middleCocore negative q)) :=
  ((firstPath negative q).trans (firstLocalPath negative q)).trans
    ((lastLocalPath negative q).trans (lastPath negative q))

theorem continuous_firstPath (negative : Bool) :
    Continuous (fun p : Transverse × I => firstPath negative p.1 p.2) :=
  (firstLift negative).continuous.comp continuous_swap

theorem continuous_lastPath (negative : Bool) :
    Continuous (fun p : Transverse × I => lastPath negative p.1 p.2) :=
  (lastLift negative).continuous.comp continuous_swap

theorem continuous_firstLocalPath (negative : Bool) :
    Continuous (fun p : Transverse × I => firstLocalPath negative p.1 p.2) := by
  refine (localLift negative).continuous.comp (show Continuous (fun p : Transverse × I => (firstLocalTime p.2,p.1)) from ?_)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    fun_prop
  · exact continuous_fst

theorem continuous_lastLocalPath (negative : Bool) :
    Continuous (fun p : Transverse × I => lastLocalPath negative p.1 p.2) := by
  refine (localLift negative).continuous.comp (show Continuous (fun p : Transverse × I => (lastLocalTime p.2,p.1)) from ?_)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    fun_prop
  · exact continuous_fst

theorem continuous_cutPath (negative : Bool) :
    Continuous (fun p : Transverse × I => cutPath negative p.1 p.2) :=
  Path.trans_continuous_family _
    (Path.trans_continuous_family _ (continuous_firstPath negative) _ (continuous_firstLocalPath negative)) _
    (Path.trans_continuous_family _ (continuous_lastLocalPath negative) _ (continuous_lastPath negative))

def cutFamily (negative : Bool) : C(I × Transverse,CutSpace negative) :=
  (⟨fun p : Transverse × I => cutPath negative p.1 p.2,
    continuous_cutPath negative⟩ : C(Transverse × I,CutSpace negative)).comp
      (⟨fun p : I × Transverse => (p.2,p.1),continuous_swap⟩ : C(I × Transverse,Transverse × I))

theorem cutFamily_zero (negative : Bool) (q : Transverse) :
    cutFamily negative (0,q) = cutCocore negative false (middleCocore negative q) :=
  (cutPath negative q).source

theorem cutFamily_one (negative : Bool) (q : Transverse) :
    cutFamily negative (1,q) = cutCocore negative true (middleCocore negative q) :=
  (cutPath negative q).target

end Poincare4D.CutGeneratorLift
