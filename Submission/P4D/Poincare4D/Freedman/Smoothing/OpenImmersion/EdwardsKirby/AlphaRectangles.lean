import Submission.P4D.Port436
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

noncomputable section

/-! The strictly nested literal planar rectangles used to construct the
Edwards--Kirby alpha chart. These are explicit functions, not input data. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set

/-- The adjusted left edge, equal to the original height on the central band. -/
def alphaLeft (t : ℝ) : ℝ :=
  if t ≤ -3 then (t - 6) / 3 else if t ≤ 3 then t else (t + 15) / 6

/-- The right edge of the actual rectangle. -/
def alphaRight (t : ℝ) : ℝ := 15 / 4 - t / 24

/-- The positive half-height of the actual rectangle. -/
def alphaHeight (t : ℝ) : ℝ := 7 / 2 - t / 12

theorem continuous_alphaLeft : Continuous alphaLeft := by
  have hm : Continuous (fun t : ℝ => if t ≤ 3 then t else (t + 15) / 6) := by
    refine continuous_id.if_le (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    norm_num
  unfold alphaLeft
  refine Continuous.if_le (by fun_prop) hm continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  norm_num

theorem continuous_alphaRight : Continuous alphaRight := by
  unfold alphaRight
  fun_prop

theorem continuous_alphaHeight : Continuous alphaHeight := by
  unfold alphaHeight
  fun_prop

theorem strictMono_alphaLeft : StrictMono alphaLeft := by
  intro t u htu
  unfold alphaLeft
  split_ifs <;> linarith

theorem strictAnti_alphaRight : StrictAnti alphaRight := by
  intro t u htu
  dsimp [alphaRight]
  linarith

theorem strictAnti_alphaHeight : StrictAnti alphaHeight := by
  intro t u htu
  dsimp [alphaHeight]
  linarith

theorem alphaRectangle_bounds {t : ℝ} (ht : t ∈ Ioo (-6 : ℝ) 6) :
    -4 < alphaLeft t ∧ alphaLeft t < alphaRight t ∧ alphaRight t < 4 ∧
      3 < alphaHeight t ∧ alphaHeight t < 4 := by
  rcases ht with ⟨ht0, ht1⟩
  unfold alphaLeft alphaRight alphaHeight
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem alphaLeft_eq_self_of_abs_le {t : ℝ} (ht : |t| ≤ 3) : alphaLeft t = t := by
  rcases abs_le.mp ht with ⟨ht0, ht1⟩
  unfold alphaLeft
  split_ifs <;> linarith

/-- Literal four-edge boundary of the rectangle at parameter `t`. -/
def RectBoundary (t : ℝ) (z : ℝ × ℝ) : Prop :=
  alphaLeft t ≤ z.1 ∧ z.1 ≤ alphaRight t ∧
    -alphaHeight t ≤ z.2 ∧ z.2 ≤ alphaHeight t ∧
    (z.1 = alphaLeft t ∨ z.1 = alphaRight t ∨
      z.2 = -alphaHeight t ∨ z.2 = alphaHeight t)

/-- Each point of a later boundary is strictly inside all four earlier edges. -/
theorem rectBoundary_strictly_inside {t u : ℝ} {z : ℝ × ℝ}
    (htu : t < u) (hz : RectBoundary u z) :
    alphaLeft t < z.1 ∧ z.1 < alphaRight t ∧
      -alphaHeight t < z.2 ∧ z.2 < alphaHeight t := by
  rcases hz with ⟨hl, hr, hb, ht, _⟩
  have hL := strictMono_alphaLeft htu
  have hR := strictAnti_alphaRight htu
  have hH := strictAnti_alphaHeight htu
  exact ⟨lt_of_lt_of_le hL hl, lt_of_le_of_lt hr hR, by linarith, lt_of_le_of_lt ht hH⟩

/-- Strict nesting recovers the actual rectangle parameter from a boundary point. -/
theorem RectBoundary.parameter_eq {t u : ℝ} {z : ℝ × ℝ}
    (ht : RectBoundary t z) (hu : RectBoundary u z) : t = u := by
  have no_lt : ∀ {a b : ℝ}, RectBoundary a z → RectBoundary b z → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨hl, hr, hbot, htop⟩ := rectBoundary_strictly_inside hab hb
    rcases ha.2.2.2.2 with h | h | h | h <;> linarith
  exact le_antisymm (le_of_not_gt (no_lt hu ht)) (le_of_not_gt (no_lt ht hu))

theorem rectBoundary_disjoint {t u : ℝ} (htu : t ≠ u) :
    Disjoint {z : ℝ × ℝ | RectBoundary t z} {z : ℝ × ℝ | RectBoundary u z} := by
  refine Set.disjoint_left.mpr ?_
  intro z ht hu
  exact htu (ht.parameter_eq hu)

/-- Every actual rectangle boundary lies in the open original square. -/
theorem RectBoundary.mem_openBox {t : ℝ} {z : ℝ × ℝ}
    (hz : RectBoundary t z) (ht : t ∈ Ioo (-6 : ℝ) 6) :
    -4 < z.1 ∧ z.1 < 4 ∧ -4 < z.2 ∧ z.2 < 4 := by
  obtain ⟨hl, _, hr, _, hh⟩ := alphaRectangle_bounds ht
  rcases hz with ⟨hzl, hzr, hzb, hzt, _⟩
  exact ⟨lt_of_lt_of_le hl hzl, lt_of_le_of_lt hzr hr, by linarith,
    lt_of_le_of_lt hzt hh⟩

end EdwardsKirbyPeriodization
