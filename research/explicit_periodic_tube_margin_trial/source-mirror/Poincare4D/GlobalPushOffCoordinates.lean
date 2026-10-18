import Poincare4D.GlobalPlumbingPushOff
import Poincare4D.PlumbingPushOffLocalSigns
import Poincare4D.GlobalPlumbingInteriorCharts

/-! Actual open source and ambient coordinates for the global disk push-off.
The formulas identify the affine branches on entire open source neighborhoods,
not merely their values at an intersection. No global orientation is asserted. -/
noncomputable section
open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingCore
open Poincare4D.GlobalPlumbingPushOff Poincare4D.GlobalPlumbingInteriorCharts

namespace Poincare4D.GlobalPushOffCoordinates

def sourceChart (r : ℝ) (hr : r ≤ portRadius) (b : Bool) (z : ball (0 : Plane) r) : SourceDisk :=
  sourceHolePoint b ⟨(z : Plane), mem_closedBall_zero_iff.mpr
    ((mem_ball_zero_iff.mp z.2).le.trans hr)⟩

theorem isOpenEmbedding_sourceChart (r : ℝ) (hr : r ≤ portRadius) (b : Bool) :
    IsOpenEmbedding (sourceChart r hr b) := by
  have hm : MapsTo (Homeomorph.addLeft (GlobalSelfPlumbing.center b))
      (ball (0 : Plane) r) (closedBall (0 : Plane) 3) := by
    intro z hz
    exact (sourceChart r hr b ⟨z, hz⟩).2
  exact (Homeomorph.addLeft (GlobalSelfPlumbing.center b)).isOpenEmbedding.restrict hm isOpen_ball

@[simp] theorem sourceChart_zero (r : ℝ) (hr : r ≤ portRadius) (hp : 0 < r) (b : Bool) :
    sourceChart r hr b ⟨0, mem_ball_self hp⟩ = sourceCenter b := by
  apply Subtype.ext
  simp [sourceChart, sourceHolePoint, sourceCenter]

def affineSheet (negative b : Bool) (w z : Plane) : Ambient :=
  if b then KinkyPlumbing.signedSwap negative (z, w) else (z, w)

theorem affineSheet_mem_localSource (negative b : Bool) (w : NormalDisk)
    {z : Plane} (hz : ‖z‖ < normalRadius) : affineSheet negative b w z ∈ localSource := by
  have hw : ‖(w : Plane)‖ < portRadius :=
    (mem_closedBall_zero_iff.mp w.2).trans_lt (by norm_num : normalRadius < portRadius)
  cases b
  · exact Or.inr ⟨hz, hw⟩
  · exact Or.inl ⟨by simpa [affineSheet] using hw, by simpa [affineSheet] using hz⟩

theorem affineCore_mem_localSource (negative b : Bool) {z : Plane}
    (hz : ‖z‖ < portRadius) : affineSheet negative b 0 z ∈ localSource := by
  have h0 : ‖(0 : Plane)‖ < normalRadius := by norm_num
  cases b
  · exact Or.inl ⟨hz, h0⟩
  · exact Or.inr ⟨by simp [affineSheet, normalRadius], by simpa [affineSheet] using hz⟩

theorem localSheet_eq_localLift (negative b : Bool) (w : NormalDisk) (z : SmallDisk)
    (hz : affineSheet negative b w z ∈ localSource) :
    localSheet negative b z w = localLift negative ⟨affineSheet negative b w z, hz⟩ := by
  apply injective_closedRealization negative
  rw [localSheet_realization, realization_localLift]
  rfl

/-- The original global quotient map equals the affine sheet in a genuine
open ambient chart on the whole open source disk of radius normalRadius. -/
theorem pushOff_sourceChart (negative b : Bool) (w : NormalDisk)
    (z : ball (0 : Plane) normalRadius) :
    pushOff negative w (sourceChart normalRadius (by norm_num) b z) =
      localChart negative ⟨affineSheet negative b w z,
        affineSheet_mem_localSource negative b w (mem_ball_zero_iff.mp z.2)⟩ := by
  let v : SmallDisk := ⟨(z : Plane), mem_closedBall_zero_iff.mpr
    ((mem_ball_zero_iff.mp z.2).le.trans (by norm_num : normalRadius ≤ portRadius))⟩
  change pushOff negative w (sourceHolePoint b v) = _
  rw [pushOff_on_holePiece negative b w ⟨_, sourceHolePoint_mem_hole b v⟩]
  simp only [holePush, holeCoordinate_sourceHolePoint]
  exact congrArg (localInclusion negative) (localSheet_eq_localLift negative b w v _)

/-- The original core likewise has its actual affine formula on the whole
source hole interior, including the displaced intersection on the opposite sheet. -/
theorem core_sourceChart (negative b : Bool) (z : ball (0 : Plane) portRadius) :
    core negative (sourceChart portRadius le_rfl b z) =
      localChart negative ⟨affineSheet negative b 0 z,
        affineCore_mem_localSource negative b (mem_ball_zero_iff.mp z.2)⟩ := by
  let v : SmallDisk := ⟨(z : Plane), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp z.2).le⟩
  change core negative (sourceHolePoint b v) = _
  rw [core_on_holePiece negative b ⟨_, sourceHolePoint_mem_hole b v⟩]
  simp only [holeCore, holeCoordinate_sourceHolePoint]
  apply congrArg (localInclusion negative)
  rw [← localSheet_zero]
  exact localSheet_eq_localLift negative b normalZero v _

def displacedCoordinate (negative : Bool) (w : NormalDisk) : ball (0 : Plane) portRadius :=
  ⟨KinkyPlumbing.planeTwist negative (w : Plane), by
    rw [mem_ball_zero_iff, KinkyPlumbing.norm_planeTwist]
    exact (mem_closedBall_zero_iff.mp w.2).trans_lt (by norm_num : normalRadius < portRadius)⟩

theorem displacedCorePoint_sourceChart (negative b : Bool) (w : NormalDisk) :
    displacedCorePoint negative b w =
      sourceChart portRadius le_rfl b (displacedCoordinate negative w) := rfl

theorem intersection_in_open_chart (negative b : Bool) (w : NormalDisk) :
    pushOff negative w (sourceCenter b) ∈ range (localChart negative) := by
  have h := pushOff_sourceChart negative b w ⟨0, mem_ball_self (by norm_num : 0 < normalRadius)⟩
  rw [sourceChart_zero normalRadius (by norm_num) (by norm_num)] at h
  exact ⟨_, h.symm⟩

/-- The ordered derivative of the actual local expressions above, first
push-off then original core, at the classified intersection source parameters. -/
def intersectionFrame (negative b : Bool) (w : NormalDisk) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (affineSheet negative b (w : Plane)) 0).coprod
    (fderiv ℝ (affineSheet negative (!b) 0) (KinkyPlumbing.planeTwist negative (w : Plane)))

theorem bijective_intersectionFrame (negative b : Bool) (w : NormalDisk) :
    Function.Bijective (intersectionFrame negative b w) := by
  cases b
  · exact PlumbingPushOffLocalSigns.bijective_leftFrame negative w 0 _
  · exact PlumbingPushOffLocalSigns.bijective_rightFrame negative w 0 _

theorem det_intersectionFrame (negative b : Bool) (w : NormalDisk) :
    (intersectionFrame negative b w).toLinearMap.det = if negative then (-1 : ℝ) else 1 := by
  cases b
  · exact PlumbingPushOffLocalSigns.det_leftIntersectionFrame negative w
  · exact PlumbingPushOffLocalSigns.det_rightIntersectionFrame negative w

/-- The two distinct actual quotient intersections, together with the sum of
their actual ordered derivative determinants in the common physical chart.
This calculation alone is not invariance under perturbations or an
identification of a preferred boundary framing. -/
theorem two_intersections_with_signed_sum (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    range (pushOff negative w) ∩ range (core negative) =
        {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} ∧
      pushOff negative w (sourceCenter false) ≠ pushOff negative w (sourceCenter true) ∧
      (∑ b : Bool, (intersectionFrame negative b w).toLinearMap.det) =
        2 * (if negative then (-1 : ℝ) else 1) := by
  refine ⟨intersection_eq_pair negative w hw, pushOff_centers_ne negative w hw, ?_⟩
  simp only [det_intersectionFrame, Fintype.sum_bool]
  ring

end Poincare4D.GlobalPushOffCoordinates
