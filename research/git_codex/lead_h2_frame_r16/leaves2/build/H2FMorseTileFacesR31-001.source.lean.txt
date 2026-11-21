import H2FMorseTileChartR31

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.H2F

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def tileHeightR31 (x : E × F) : ℝ := 2*‖x.2‖^2 - ‖x.1‖^2

def tileProductR31 (x : E × F) : ℝ := ‖x.1‖*‖x.2‖

def quadraticTileR31 : Set (E×F) := {y | tileGaugeR31 y ≤ 1}

/-- The closed tile is a product of disks. The two height extremes and
its invariant-radius side are exactly the chart faces below. -/
def quadraticTileHomeomorphR31 : {x : E×F // ‖x‖ ≤ 1} ≃ₜ (quadraticTileR31 : Set (E×F)) :=
  (tileRadialHomeomorphR31 : (E×F) ≃ₜ _).subtype (fun x => by
    change ‖x‖ ≤ 1 ↔ tileGaugeR31 (tileRadialHomeomorphR31 x) ≤ 1
    rw [tileRadial_gauge_R31]
    constructor
    · intro h
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr h)]
    · intro h
      by_contra hc
      have hc' : 1 < ‖x‖ := not_le.mp hc
      nlinarith [mul_pos (zero_lt_one.trans hc') (sub_pos.mpr hc')])

private theorem product_le_height {y : E × F} (h : ‖y.1‖ ≤ ‖y.2‖) :
    tileProductR31 y ≤ tileHeightR31 y := by
  unfold tileProductR31 tileHeightR31
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖y.1‖+2*‖y.2‖ by positivity)]

private theorem height_le_product {y : E × F} (h : ‖y.2‖ ≤ ‖y.1‖) :
    tileHeightR31 y ≤ tileProductR31 y := by
  unfold tileProductR31 tileHeightR31
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖y.1‖+2*‖y.2‖ by positivity)]

private theorem product_lt_height {y : E × F} (h : ‖y.1‖ < ‖y.2‖) :
    tileProductR31 y < tileHeightR31 y := by
  unfold tileProductR31 tileHeightR31
  have hpos : 0 < ‖y.1‖+2*‖y.2‖ := by linarith [norm_nonneg y.1]
  nlinarith [mul_pos (sub_pos.mpr h) hpos]

private theorem height_lt_product {y : E × F} (h : ‖y.2‖ < ‖y.1‖) :
    tileHeightR31 y < tileProductR31 y := by
  unfold tileProductR31 tileHeightR31
  have hpos : 0 < ‖y.1‖+2*‖y.2‖ := by linarith [norm_nonneg y.2]
  nlinarith [mul_pos (sub_pos.mpr h) hpos]

private theorem gauge_free_branch {y : E × F} (h : ‖y.1‖ ≤ ‖y.2‖) :
    tileGaugeR31 y = tileHeightR31 y := by
  have hp := product_le_height h
  have hn : 0 ≤ tileHeightR31 y := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hp
  change max |tileHeightR31 y| (tileProductR31 y) = _
  rw [abs_of_nonneg hn,max_eq_left hp]

private theorem gauge_foot_branch {y : E × F} (h : ‖y.2‖ ≤ ‖y.1‖) :
    tileGaugeR31 y = max (-tileHeightR31 y) (tileProductR31 y) := by
  have hh := height_le_product h
  change max |tileHeightR31 y| (tileProductR31 y) = _
  by_cases hn : 0 ≤ tileHeightR31 y
  · rw [abs_of_nonneg hn,max_eq_right hh,max_eq_right (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge hn)]

private theorem radial_positive_order {x : E×F} (hx : x ≠ 0) :
    (‖(tileRadialHomeomorphR31 x).1‖ ≤ ‖(tileRadialHomeomorphR31 x).2‖ ↔ ‖x.1‖ ≤ ‖x.2‖) ∧
    (‖(tileRadialHomeomorphR31 x).2‖ ≤ ‖(tileRadialHomeomorphR31 x).1‖ ↔ ‖x.2‖ ≤ ‖x.1‖) := by
  have hc := div_pos (norm_pos_iff.mpr hx) (tileRadius_pos_R31 hx)
  rw [tileRadial_apply_R31]
  change (‖(‖x‖ / tileRadiusR31 x) • x.1‖ ≤ ‖(‖x‖ / tileRadiusR31 x) • x.2‖ ↔ _) ∧
    (‖(‖x‖ / tileRadiusR31 x) • x.2‖ ≤ ‖(‖x‖ / tileRadiusR31 x) • x.1‖ ↔ _)
  simp [norm_smul,Real.norm_of_nonneg hc.le,mul_le_mul_iff_of_pos_left hc]

private theorem tile_norm_eq_one {x : E×F} (h : tileGaugeR31 (tileRadialHomeomorphR31 x) = 1) : ‖x‖ = 1 := by
  rw [tileRadial_gauge_R31] at h
  nlinarith [norm_nonneg x]

/-- The unglued face lies on the actual upper level throughout. -/
theorem quadraticTile_free_iff_R31 (x : {x : E×F // ‖x‖ ≤ 1}) :
    ‖x.val.2‖ = 1 ↔ tileHeightR31 (quadraticTileHomeomorphR31 x).val = 1 := by
  let y := tileRadialHomeomorphR31 x.val
  change _ ↔ tileHeightR31 y = 1
  have hb := (quadraticTileHomeomorphR31 x).property
  change tileGaugeR31 y ≤ 1 at hb
  constructor
  · intro h
    have hx : x.val ≠ 0 := by intro h0; simp [h0] at h
    have hxord : ‖x.val.1‖ ≤ ‖x.val.2‖ := by
      have hm : ‖x.val.1‖ ≤ ‖x.val‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      rw [h]
      exact hm.trans x.property
    have hyord := (radial_positive_order hx).1.2 hxord
    have hn : ‖x.val‖ = 1 := by rw [Prod.norm_def,max_eq_right hxord,h]
    rw [← gauge_free_branch hyord,tileRadial_gauge_R31,hn]
    norm_num
  · intro h
    have hyord : ‖y.1‖ ≤ ‖y.2‖ := by
      by_contra hc
      have hp := height_lt_product (not_le.mp hc)
      have hm : tileProductR31 y ≤ 1 := (le_max_right _ _).trans hb
      linarith
    have hg : tileGaugeR31 y = 1 := (gauge_free_branch hyord).trans h
    have hn := tile_norm_eq_one hg
    have hx : x.val ≠ 0 := by intro hz; simp [hz] at hn
    have hxord := (radial_positive_order hx).1.1 hyord
    rwa [Prod.norm_def,max_eq_right hxord] at hn

/-- The attaching foot is the lower face together with the invariant
radius wall. Both include the literal corner with the upper face. -/
theorem quadraticTile_foot_iff_R31 (x : {x : E×F // ‖x‖ ≤ 1}) :
    ‖x.val.1‖ = 1 ↔
      tileHeightR31 (quadraticTileHomeomorphR31 x).val = -1 ∨
      tileProductR31 (quadraticTileHomeomorphR31 x).val = 1 := by
  let y := tileRadialHomeomorphR31 x.val
  change _ ↔ tileHeightR31 y = -1 ∨ tileProductR31 y = 1
  have hb := (quadraticTileHomeomorphR31 x).property
  change tileGaugeR31 y ≤ 1 at hb
  constructor
  · intro h
    have hx : x.val ≠ 0 := by intro h0; simp [h0] at h
    have hxord : ‖x.val.2‖ ≤ ‖x.val.1‖ := by
      have hm : ‖x.val.2‖ ≤ ‖x.val‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      rw [h]
      exact hm.trans x.property
    have hyord := (radial_positive_order hx).2.2 hxord
    have hn : ‖x.val‖ = 1 := by rw [Prod.norm_def,max_eq_left hxord,h]
    have hg : tileGaugeR31 y = 1 := by rw [tileRadial_gauge_R31,hn]; norm_num
    rw [gauge_foot_branch hyord] at hg
    rcases le_total (tileProductR31 y) (-tileHeightR31 y) with hm | hm
    · rw [max_eq_left hm] at hg
      exact Or.inl (by linarith)
    · rw [max_eq_right hm] at hg
      exact Or.inr hg
  · intro h
    have hyord : ‖y.2‖ ≤ ‖y.1‖ := by
      by_contra hc
      have hp := product_lt_height (not_le.mp hc)
      have hb' : tileHeightR31 y ≤ 1 := (le_abs_self _).trans ((le_max_left _ _).trans hb)
      rcases h with he | he
      · have hn : 0 ≤ tileProductR31 y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      · linarith
    have hg : tileGaugeR31 y = 1 := by
      apply le_antisymm hb
      rcases h with h | h
      · change 1 ≤ max |tileHeightR31 y| (tileProductR31 y)
        rw [h]
        exact (by norm_num : (1 : ℝ) ≤ |-1|).trans (le_max_left _ _)
      · exact h.symm.le.trans (le_max_right _ _)
    have hn := tile_norm_eq_one hg
    have hx : x.val ≠ 0 := by intro hz; simp [hz] at hn
    have hxord := (radial_positive_order hx).2.1 hyord
    rwa [Prod.norm_def,max_eq_left hxord] at hn

end Poincare4D.H2F
