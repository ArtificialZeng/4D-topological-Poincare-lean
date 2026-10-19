import Poincare4D.DumbbellBall
import Poincare4D.PeriodicCylinderHalfSpace

/-! Actual full-disk tube folding parameters and exclusion of both complete
feet at all strict interior cut times. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SphereTubeSideChart
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualParentKirbyBridge
abbrev Base := PeriodicCylinderHalfSpace.Base
abbrev Spatial := PeriodicCylinderHalfSpace.Spatial
abbrev S3 := sphere (0:CutParentBall.E4) 1
abbrev Disk (negative : Bool) := CutGeneratorLift.NormalDisk negative

def circleTime (t : I) : Base := (((3/4+(t:ℝ)):ℝ):Base)

theorem circleTime_surjective : Function.Surjective circleTime := by
  intro z
  obtain ⟨t,ht⟩ := unitInterval_to_loopCircle_surjective (z-((3/4:ℝ):Base))
  change ((t:ℝ):Base)=z-((3/4:ℝ):Base) at ht
  refine ⟨t,?_⟩
  change (((3/4+(t:ℝ)):ℝ):Base)=z
  rw [AddCircle.coe_add,ht]
  abel

def sphereBallPoint (x : S3) : closedBall (0:CutParentBall.E4) 1 :=
  ⟨x.val,sphere_subset_closedBall x.property⟩

theorem ballFold_sphereTube (negative : Bool) (t : I) (w : Disk negative) :
    CutParentBall.ballFold negative (sphereBallPoint (CutTubeBoundary.sphereTube negative (t,w))) =
      (ExplicitPeriodicTube.tube negative (circleTime t,w):Space negative) :=
  CutParentBall.ballFold_ballTube negative t w

theorem sphereTube_not_mem_feet (negative : Bool) (t : I)
    (h0 : 0 < (t:ℝ)) (h1 : (t:ℝ) < 1) (w : Disk negative) :
    CutTubeBoundary.sphereTube negative (t,w) ∉
      range (CutParentCocore.sphereCocore negative false) ∪
        range (CutParentCocore.sphereCocore negative true) := by
  intro h
  rcases h with hf | ht
  · have he := (CutTubeBoundary.sphereTube_mem_sphereCocore_iff negative false t w).mp hf
    have hv := congrArg (fun x : I => (x:ℝ)) he
    change (t:ℝ)=0 at hv
    linarith
  · have he := (CutTubeBoundary.sphereTube_mem_sphereCocore_iff negative true t w).mp ht
    have hv := congrArg (fun x : I => (x:ℝ)) he
    change (t:ℝ)=1 at hv
    linarith

end Poincare4D.SphereTubeSideChart
