import Poincare4D.CutTubeBoundary
import Poincare4D.CutCocoreCoordinates

/-! The same actual cut tube as a closed embedded cylinder in S³, with
its complete endpoint disks in the same actual sphere co-core products.
There is no standard-position or framing premise. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutTubeBoundary
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge CutGeneratorLift

/-- The whole actual tube, lifted into the boundary of the same ball. -/
def sphereTube (negative : Bool) :
    C(I × NormalDisk negative,sphere (0 : ClosedCrossBall.E4) 1) where
  toFun p := ⟨CutParentBall.ballTube negative p,ballTube_mem_sphere negative p⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (CutParentBall.ballTube negative).continuous).subtype_mk _

@[simp] theorem sphereTube_apply (negative : Bool) (p : I × NormalDisk negative) :
    (sphereTube negative p : ClosedCrossBall.E4) =
      (CutParentBall.ballTube negative p : ClosedCrossBall.E4) := rfl

theorem isClosedEmbedding_sphereTube (negative : Bool) :
    IsClosedEmbedding (sphereTube negative) := by
  apply (sphereTube negative).continuous.isClosedEmbedding
  intro p q h
  apply (CutParentBall.isClosedEmbedding_ballTube negative).injective
  exact Subtype.ext (congrArg (fun x : sphere (0 : ClosedCrossBall.E4) 1 =>
    (x : ClosedCrossBall.E4)) h)

theorem sphereTube_zero (negative : Bool) (w : NormalDisk negative) :
    sphereTube negative (0,w) =
      CutParentCocore.sphereCocore negative false (tubeCutDisk negative w) := by
  apply Subtype.ext
  exact congrArg (fun x : closedBall (0 : ClosedCrossBall.E4) 1 =>
    (x : ClosedCrossBall.E4)) (CutParentBall.ballTube_zero negative w)

theorem sphereTube_one (negative : Bool) (w : NormalDisk negative) :
    sphereTube negative (1,w) =
      CutParentCocore.sphereCocore negative true (tubeCutDisk negative w) := by
  apply Subtype.ext
  exact congrArg (fun x : closedBall (0 : ClosedCrossBall.E4) 1 =>
    (x : ClosedCrossBall.E4)) (CutParentBall.ballTube_one negative w)

/-- Only the whole corresponding endpoint disk meets either co-core copy. -/
theorem sphereTube_mem_sphereCocore_iff (negative b : Bool) (t : I)
    (w : NormalDisk negative) :
    sphereTube negative (t,w) ∈ range (CutParentCocore.sphereCocore negative b) ↔
      t = (if b then 1 else 0) := by
  rw [←CutParentBall.ballTube_mem_ballCocore_iff negative b t w]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,Subtype.ext (congrArg (fun x : sphere (0 : ClosedCrossBall.E4) 1 =>
      (x : ClosedCrossBall.E4)) hp)⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,Subtype.ext (congrArg (fun x : closedBall (0 : ClosedCrossBall.E4) 1 =>
      (x : ClosedCrossBall.E4)) hp)⟩

theorem sphereTube_intersection_sphereCocore (negative b : Bool) :
    range (sphereTube negative) ∩ range (CutParentCocore.sphereCocore negative b) =
      range (fun w : NormalDisk negative =>
        CutParentCocore.sphereCocore negative b (tubeCutDisk negative w)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t,w⟩,rfl⟩,hm⟩
    have ht := (sphereTube_mem_sphereCocore_iff negative b t w).mp hm
    subst t
    refine ⟨w,?_⟩
    cases b
    · exact (sphereTube_zero negative w).symm
    · exact (sphereTube_one negative w).symm
  · rintro ⟨w,rfl⟩
    refine ⟨?_,⟨tubeCutDisk negative w,rfl⟩⟩
    cases b
    · exact ⟨(0,w),sphereTube_zero negative w⟩
    · exact ⟨(1,w),sphereTube_one negative w⟩

end Poincare4D.CutTubeBoundary
