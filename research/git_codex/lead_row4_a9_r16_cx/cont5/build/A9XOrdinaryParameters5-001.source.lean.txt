import A9XOrdinaryMarks5
import A9XPositiveLeftFlow5

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter longitudinal)
open DifferentialGeometry.Topology (loopCircle)

def joinLocalTime {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b) (hs : s.val ≤ 0) :
    unitInterval :=
  ⟨if j then 1+2*s.val else -2*s.val,by
    have hb := (abs_le.mp (ordinaryParameter_bound s)).1
    have h := (joinBandWidth_bounds b).2.1
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith⟩

theorem ordinaryJoinPhase_local {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b)
    (hs : s.val ≤ 0) :
    ordinaryJoinPhase j s.val = generatorLocalPhase (joinLocalTime j s hs) := by
  cases j
  · change ((-s.val : ℝ) : loopCircle) = ((-2*s.val/2 : ℝ) : loopCircle)
    rw [show -2*s.val/2 = -s.val by ring]
  · change ((1/2+s.val : ℝ) : loopCircle) = (((1+2*s.val)/2 : ℝ) : loopCircle)
    rw [show (1+2*s.val)/2 = 1/2+s.val by ring]

def joinOutsideTime {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b) (hs : 0 < s.val) :
    unitInterval :=
  ⟨if j then 1-2*s.val else 2*s.val,by
    have hb := (abs_le.mp (ordinaryParameter_bound s)).2
    have h := (joinBandWidth_bounds b).2.1
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith⟩

theorem joinOutsideTime_lt_one {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b) (hs : 0 < s.val) :
    (joinOutsideTime j s hs).val < 1 := by
  have hb := (abs_le.mp (ordinaryParameter_bound s)).2
  have h := (joinBandWidth_bounds b).2.1
  cases j <;> dsimp [joinOutsideTime] <;> linarith

theorem ordinaryJoinPhase_outside {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b)
    (hs : 0 < s.val) :
    ordinaryJoinPhase j s.val = generatorOutsidePhase (joinOutsideTime j s hs) := by
  cases j
  · change ((-s.val : ℝ) : loopCircle) = ((1-2*s.val/2 : ℝ) : loopCircle)
    rw [show 1-2*s.val/2 = -s.val+1 by ring,AddCircle.coe_add_period]
  · change ((1/2+s.val : ℝ) : loopCircle) = ((1-(1-2*s.val)/2 : ℝ) : loopCircle)
    rw [show 1-(1-2*s.val)/2 = 1/2+s.val by ring]

def joinLocalEta (b : Bool) (s : ℝ) : ℝ := gap+2*joinGeneratorWidth b*s

theorem joinLocalEta_mem {b : Bool} (s : OrdinaryJoinParameter b) (hs : s.val ≤ 0) :
    joinLocalEta b s.val ∈ Icc 0 gap := by
  have hw := joinGeneratorWidth_pos b
  have hb := (abs_le.mp (ordinaryParameter_bound s)).1
  have h := (joinBandWidth_bounds b).2.2
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*joinGeneratorWidth b by positivity)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*joinGeneratorWidth b by positivity) hs
  unfold joinLocalEta
  norm_num [gap,normalRadius,portRadius] at *
  constructor <;> nlinarith

theorem joinLocalLongitudinal {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b) (hs : s.val ≤ 0) :
    longitudinal b (joinLocalTime j s hs) =
      if b then
        if j then 3*Real.pi/2+joinLocalEta b s.val else Real.pi/2-joinLocalEta b s.val
      else if j then joinLocalEta b s.val else -joinLocalEta b s.val := by
  cases b <;> cases j <;>
    simp only [longitudinal,AffineMap.lineMap_apply_ring',joinLocalTime,joinLocalEta,joinGeneratorWidth,
      leftParameter,rightParameter,Bool.false_eq_true,ite_false,ite_true] <;> ring

end Poincare4D.A9X
