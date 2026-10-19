import Poincare4D.CutParent
import Poincare4D.GeneratorCocore

/-! Actual whole transverse arcs lifted into the cut-open one-kink parent.
The four quarter-arcs retain all transverse parameters and the exact two
co-core endpoint copies. No cut-space ball recognition is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutGeneratorLift
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualParentKirbyBridge BoundaryPeriodicFamily

/-- The original local arc before taking the actual parent quotient. -/
def localPatchPoint (negative : Bool) (t : I) (q : Transverse) : LocalPatch negative :=
  GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
    (BoundaryPeriodicLocal.physicalPoint
      (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2))
      (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
        (BoundaryPeriodicLocal.longitudinal_mem negative t)
        (abs_lt.mpr (localTransverse q).1.property)))

theorem localInclusion_localPatchPoint (negative : Bool) (t : I) (q : Transverse) :
    localInclusion negative (localPatchPoint negative t q) =
      (localFamily negative (t,q) : Space negative) := rfl

theorem continuous_localPatchPoint (negative : Bool) :
    Continuous (fun p : I × Transverse => localPatchPoint negative p.1 p.2) := by
  apply (isClosedEmbedding_localInclusion negative).isEmbedding.continuous_iff.mpr
  exact continuous_subtype_val.comp (localFamily negative).continuous

def localLift (negative : Bool) : C(I × Transverse,CutSpace negative) :=
  (cutLocal negative).comp ⟨fun p => localPatchPoint negative p.1 p.2,
    continuous_localPatchPoint negative⟩

theorem fold_localLift (negative : Bool) (t : I) (q : Transverse) :
    fold negative (localLift negative (t,q)) = (localFamily negative (t,q) : Space negative) := rfl

def firstTime (t : I) : I := ⟨(1-(t:ℝ))/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
def lastTime (t : I) : I := ⟨1-(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
def firstLocalTime (t : I) : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
def lastLocalTime (t : I) : I := ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.2.1,t.2.2]⟩

theorem firstTime_side (negative : Bool) (t : I) (q : Transverse) :
    outsidePoint negative (firstTime t) q ∈ halfOutside false := by
  exact BoundaryPeriodicOutside.gamma_re_nonneg
    ⟨(firstTime t).property.1,by dsimp [firstTime]; linarith [t.property.1]⟩ q.1

theorem lastTime_side (negative : Bool) (t : I) (q : Transverse) :
    outsidePoint negative (lastTime t) q ∈ halfOutside true := by
  change (BoundaryPeriodicOutside.gamma (1-(t:ℝ)/2) q.1).re ≤ 0
  rw [BoundaryPeriodicOutside.gamma_reflect]
  simpa using neg_nonpos.mpr (BoundaryPeriodicOutside.gamma_re_nonneg
    (t:=(t:ℝ)/2) ⟨by linarith [t.2.1],by linarith [t.2.2]⟩ (q.1:ℝ))

def firstOutside (negative : Bool) : C(I × Transverse,CutOutside) where
  toFun p := ⟨false,⟨outsidePoint negative (firstTime p.1) p.2,firstTime_side negative p.1 p.2⟩⟩
  continuous_toFun := by
    apply continuous_sigmaMk.comp
    apply Continuous.subtype_mk
    refine (continuous_outsidePoint negative).comp (show Continuous (fun p : I × Transverse => (firstTime p.1,p.2)) from ?_)
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · exact continuous_snd

def lastOutside (negative : Bool) : C(I × Transverse,CutOutside) where
  toFun p := ⟨true,⟨outsidePoint negative (lastTime p.1) p.2,lastTime_side negative p.1 p.2⟩⟩
  continuous_toFun := by
    apply continuous_sigmaMk.comp
    apply Continuous.subtype_mk
    refine (continuous_outsidePoint negative).comp (show Continuous (fun p : I × Transverse => (lastTime p.1,p.2)) from ?_)
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · exact continuous_snd

def firstLift (negative : Bool) : C(I × Transverse,CutSpace negative) :=
  (cutLower negative).comp (firstOutside negative)
def lastLift (negative : Bool) : C(I × Transverse,CutSpace negative) :=
  (cutLower negative).comp (lastOutside negative)

theorem fold_firstLift (negative : Bool) (t : I) (q : Transverse) :
    fold negative (firstLift negative (t,q)) =
      (outsideFamily negative (firstTime t,q) : Space negative) := rfl

theorem fold_lastLift (negative : Bool) (t : I) (q : Transverse) :
    fold negative (lastLift negative (t,q)) =
      (outsideFamily negative (lastTime t,q) : Space negative) := rfl


theorem firstLift_zero (negative : Bool) (q : Transverse) :
    firstLift negative (0,q) = cutCocore negative false (middleCocore negative q) := by
  apply congrArg (cutLower negative)
  apply congrArg (Sigma.mk false)
  apply Subtype.ext
  change outsidePoint negative (firstTime 0) q = cocoreOutside (middleCocore negative q)
  have ht : firstTime 0 = halfTime := Subtype.ext (by norm_num [firstTime])
  rw [ht]
  exact (isClosedEmbedding_outsideInclusion negative).injective
    (cocore_middle_eq_outside negative q).symm

theorem lastLift_one (negative : Bool) (q : Transverse) :
    lastLift negative (1,q) = cutCocore negative true (middleCocore negative q) := by
  apply congrArg (cutLower negative)
  apply congrArg (Sigma.mk true)
  apply Subtype.ext
  change outsidePoint negative (lastTime 1) q = cocoreOutside (middleCocore negative q)
  have ht : lastTime 1 = halfTime := Subtype.ext (by norm_num [lastTime])
  rw [ht]
  exact (isClosedEmbedding_outsideInclusion negative).injective
    (cocore_middle_eq_outside negative q).symm

theorem firstLift_one (negative : Bool) (q : Transverse) :
    firstLift negative (1,q) = localLift negative (0,q) := by
  apply Eq.symm
  apply fold_local_eq_lower_imp negative (localPatchPoint negative 0 q) (firstOutside negative (1,q))
  change (localFamily negative (0,q) : Space negative) =
    (outsideFamily negative (firstTime 1,q) : Space negative)
  have ht : firstTime 1 = 0 := Subtype.ext (by norm_num [firstTime])
  rw [ht]
  exact congrArg Subtype.val (faces_zero negative q)

theorem lastLift_zero (negative : Bool) (q : Transverse) :
    lastLift negative (0,q) = localLift negative (1,q) := by
  apply Eq.symm
  apply fold_local_eq_lower_imp negative (localPatchPoint negative 1 q) (lastOutside negative (0,q))
  change (localFamily negative (1,q) : Space negative) =
    (outsideFamily negative (lastTime 0,q) : Space negative)
  have ht : lastTime 0 = 1 := Subtype.ext (by norm_num [lastTime])
  rw [ht]
  exact congrArg Subtype.val (faces_one negative q)

end Poincare4D.CutGeneratorLift
