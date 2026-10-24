import RoundingContainmentTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Topology
open GlobalSelfPlumbing (normalRadius)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3SmoothCrease (creaseMap)

/-- Quantitative geometry of the ORIGINAL rectangle for any bounded profile. -/
theorem radius_bounds (β : ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ readoutRect)
    (hβ : |β (x.2-1/8)| ≤ |x.2-1/8|) :
    (13/128 < (1-x.1)/8 ∧ (1-x.1)/8 < 15/128) ∧
    (397/4096 < (1-x.1)/8+(1+x.1)*β (x.2-1/8) ∧
      (1-x.1)/8+(1+x.1)*β (x.2-1/8) < 499/4096) := by
  have ht0 := hx.1.1
  have ht1 := hx.1.2
  have hq : |x.2-1/8| < 1/256 := abs_lt.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hb := abs_lt.mp (hβ.trans_lt hq)
  have hk : 0 < 1+x.1 := by linarith
  have hl := mul_lt_mul_of_pos_left hb.1 hk
  have hu := mul_lt_mul_of_pos_left hb.2 hk
  constructor
  · constructor <;> linarith
  · constructor <;> nlinarith

/-- Rounded ambient points stay in the punctured original port polydisk. -/
theorem crease_norm_bounds (β : ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ readoutRect)
    (hβ : |β (x.2-1/8)| ≤ |x.2-1/8|) :
    (0 < ‖(creaseMap β x).1‖ ∧ ‖(creaseMap β x).1‖ < normalRadius) ∧
    (0 < ‖(creaseMap β x).2‖ ∧ ‖(creaseMap β x).2‖ < normalRadius) := by
  obtain ⟨ha,hb⟩ := radius_bounds β hx hβ
  have ha0 : 0 ≤ (1-x.1)/8 := by linarith
  have hb0 : 0 ≤ (1-x.1)/8+(1+x.1)*β (x.2-1/8) := by linarith
  simp only [creaseMap]
  rw [ActualC3CornerFormula.norm_real_smul_circle _ _ ha0,
    ActualC3CornerFormula.norm_real_smul_circle _ _ hb0]
  norm_num [normalRadius]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

end Poincare4D.ActualC3RoundingNative
