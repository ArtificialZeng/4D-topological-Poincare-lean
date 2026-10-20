import ClosedCoverAmbientOpenness
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.CollarPairAmbientGluing

/-- The half-collar clock includes its original boundary and excludes 1. -/
abbrev HalfTime := Ico (0 : ℝ) 1
/-- The glued clock excludes both outer ends. -/
abbrev SignedTime := Ioo (-1 : ℝ) 1

def halfZero : HalfTime := ⟨0, by norm_num, by norm_num⟩
def signedZero : SignedTime := ⟨0, by norm_num, by norm_num⟩

def negativeClock (t : SignedTime) : HalfTime :=
  ⟨max (-(t : ℝ)) 0, le_max_right _ _, max_lt (by linarith [t.property.1]) zero_lt_one⟩

def positiveClock (t : SignedTime) : HalfTime :=
  ⟨max (t : ℝ) 0, le_max_right _ _, max_lt t.property.2 zero_lt_one⟩

@[simp] theorem negativeClock_val (t : SignedTime) :
    (negativeClock t : ℝ) = max (-(t : ℝ)) 0 := rfl
@[simp] theorem positiveClock_val (t : SignedTime) :
    (positiveClock t : ℝ) = max (t : ℝ) 0 := rfl

theorem continuous_negativeClock : Continuous negativeClock :=
  ((continuous_subtype_val.neg).max continuous_const).subtype_mk _
theorem continuous_positiveClock : Continuous positiveClock :=
  (continuous_subtype_val.max continuous_const).subtype_mk _

@[simp] theorem negativeClock_zero : negativeClock signedZero = halfZero := by
  apply Subtype.ext
  norm_num [negativeClock, signedZero, halfZero]
@[simp] theorem positiveClock_zero : positiveClock signedZero = halfZero := by
  apply Subtype.ext
  norm_num [positiveClock, signedZero, halfZero]

/-- Inclusion of a half clock on the negative side. -/
def negativeInclusionClock (s : HalfTime) : SignedTime :=
  ⟨-(s : ℝ), by linarith [s.property.2], by linarith [s.property.1]⟩
/-- Inclusion of a half clock on the positive side. -/
def positiveInclusionClock (s : HalfTime) : SignedTime :=
  ⟨(s : ℝ), by linarith [s.property.1], s.property.2⟩

theorem continuous_negativeInclusionClock : Continuous negativeInclusionClock :=
  continuous_subtype_val.neg.subtype_mk _
theorem continuous_positiveInclusionClock : Continuous positiveInclusionClock :=
  continuous_subtype_val.subtype_mk _

variable {B : Type*} [TopologicalSpace B]

def negativeInclusion : C(B × HalfTime, B × SignedTime) where
  toFun q := (q.1, negativeInclusionClock q.2)
  continuous_toFun := continuous_fst.prodMk (continuous_negativeInclusionClock.comp continuous_snd)

def positiveInclusion : C(B × HalfTime, B × SignedTime) where
  toFun q := (q.1, positiveInclusionClock q.2)
  continuous_toFun := continuous_fst.prodMk (continuous_positiveInclusionClock.comp continuous_snd)

def negativeCoordinates : C(B × SignedTime, B × HalfTime) where
  toFun q := (q.1, negativeClock q.2)
  continuous_toFun := continuous_fst.prodMk (continuous_negativeClock.comp continuous_snd)

def positiveCoordinates : C(B × SignedTime, B × HalfTime) where
  toFun q := (q.1, positiveClock q.2)
  continuous_toFun := continuous_fst.prodMk (continuous_positiveClock.comp continuous_snd)

@[simp] theorem negativeCoordinates_negativeInclusion (q : B × HalfTime) :
    negativeCoordinates (negativeInclusion q) = q := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  change max (- -(q.2 : ℝ)) 0 = (q.2 : ℝ)
  simpa using max_eq_left q.2.property.1

@[simp] theorem positiveCoordinates_positiveInclusion (q : B × HalfTime) :
    positiveCoordinates (positiveInclusion q) = q := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  exact max_eq_left q.2.property.1

theorem negativeInclusion_negativeCoordinates (q : B × SignedTime) (ht : (q.2 : ℝ) ≤ 0) :
    negativeInclusion (negativeCoordinates q) = q := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  change -max (-(q.2 : ℝ)) 0 = (q.2 : ℝ)
  rw [max_eq_left (by linarith)]
  exact neg_neg _

theorem positiveInclusion_positiveCoordinates (q : B × SignedTime) (ht : 0 ≤ (q.2 : ℝ)) :
    positiveInclusion (positiveCoordinates q) = q := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  exact max_eq_left ht

end Poincare4D.CollarPairAmbientGluing
