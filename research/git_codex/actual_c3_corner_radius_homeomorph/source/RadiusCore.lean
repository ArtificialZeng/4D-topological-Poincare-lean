import RadiusTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3CornerRadiusHomeomorph
open Set Topology
open ActualC3CornerFormula (cornerRadii)

theorem cornerRadii_of_le (t r : ℝ) (h : r ≤ 1 / 8) :
    cornerRadii (t, r) = (1 / 4 - (1 + t) * r, (1 - t) / 8) := by
  unfold cornerRadii
  simp only [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ext <;> dsimp <;> ring

theorem cornerRadii_of_ge (t r : ℝ) (h : 1 / 8 ≤ r) :
    cornerRadii (t, r) = ((1 - t) / 8, (1 + t) * r - t / 4) := by
  unfold cornerRadii
  simp only [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  ext <;> dsimp <;> ring

theorem min_cornerRadii (t r : ℝ) (ht : 0 ≤ 1 + t) :
    min (cornerRadii (t, r)).1 (cornerRadii (t, r)).2 = (1 - t) / 8 := by
  rcases le_total r (1 / 8) with hr | hr
  · rw [cornerRadii_of_le t r hr]
    dsimp
    apply min_eq_right
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]
  · rw [cornerRadii_of_ge t r hr]
    dsimp
    apply min_eq_left
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]

theorem sub_cornerRadii (t r : ℝ) :
    (cornerRadii (t, r)).2 - (cornerRadii (t, r)).1 = (1 + t) * (r - 1 / 8) := by
  rcases le_total r (1 / 8) with hr | hr
  · rw [cornerRadii_of_le t r hr]
    dsimp
    ring
  · rw [cornerRadii_of_ge t r hr]
    dsimp
    ring

theorem cornerRadii_mem {x : ℝ × ℝ} (hx : x ∈ radiusSource) :
    cornerRadii x ∈ radiusTarget := by
  rcases x with ⟨t, r⟩
  rcases hx with ⟨ht0, ht1, hr0, hr1⟩
  change 3 / 32 < min _ _ ∧ min _ _ < 1 / 8 ∧ max _ _ < 1 / 4
  rw [min_cornerRadii t r (by linarith)]
  refine ⟨by linarith, by linarith, ?_⟩
  rcases le_total r (1 / 8) with hr | hr
  · rw [cornerRadii_of_le t r hr]
    simp only [max_lt_iff]
    constructor
    · nlinarith [mul_pos (show 0 < 1 + t by linarith) hr0]
    · linarith
  · rw [cornerRadii_of_ge t r hr]
    simp only [max_lt_iff]
    constructor
    · linarith
    · nlinarith [mul_pos (show 0 < 1 + t by linarith) (sub_pos.mpr hr1)]

theorem inverse_den_pos {y : ℝ × ℝ} (hy : y ∈ radiusTarget) :
    0 < 2 - 8 * min y.1 y.2 := by
  have h := hy.2.1
  linarith

theorem radiusInverse_mem {y : ℝ × ℝ} (hy : y ∈ radiusTarget) :
    radiusInverse y ∈ radiusSource := by
  have hd := inverse_den_pos hy
  rcases hy with ⟨hmin0, hmin1, hmax⟩
  have ha : y.1 < 1 / 4 := (max_lt_iff.mp hmax).1
  have hb : y.2 < 1 / 4 := (max_lt_iff.mp hmax).2
  change 0 < 1 - 8 * min y.1 y.2 ∧ 1 - 8 * min y.1 y.2 < 1 / 4 ∧
    0 < 1 / 8 + (y.2 - y.1) / (2 - 8 * min y.1 y.2) ∧
    1 / 8 + (y.2 - y.1) / (2 - 8 * min y.1 y.2) < 1 / 4
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have h : -(1 / 8 : ℝ) < (y.2 - y.1) / (2 - 8 * min y.1 y.2) := by
      apply (lt_div_iff₀ hd).mpr
      have hm := min_le_right y.1 y.2
      linarith
    linarith
  · have h : (y.2 - y.1) / (2 - 8 * min y.1 y.2) < (1 / 8 : ℝ) := by
      apply (div_lt_iff₀ hd).mpr
      have hm := min_le_left y.1 y.2
      linarith
    linarith

theorem radiusInverse_cornerRadii {x : ℝ × ℝ} (hx : x ∈ radiusSource) :
    radiusInverse (cornerRadii x) = x := by
  rcases x with ⟨t, r⟩
  have ht : 0 < 1 + t := by have h := hx.1; linarith
  unfold radiusInverse
  rw [min_cornerRadii t r ht.le, sub_cornerRadii]
  have hd : 2 - 8 * ((1 - t) / 8) = 1 + t := by ring
  rw [hd]
  ext
  · dsimp
    ring
  · dsimp
    field_simp
    nlinarith

theorem pair_eq_of_min_sub {x y : ℝ × ℝ}
    (hm : min x.1 x.2 = min y.1 y.2) (hd : x.2 - x.1 = y.2 - y.1) : x = y := by
  rcases le_total x.1 x.2 with hx | hx
  · have hy : y.1 ≤ y.2 := by linarith
    rw [min_eq_left hx, min_eq_left hy] at hm
    ext <;> linarith
  · have hy : y.2 ≤ y.1 := by linarith
    rw [min_eq_right hx, min_eq_right hy] at hm
    ext <;> linarith

theorem cornerRadii_radiusInverse {y : ℝ × ℝ} (hy : y ∈ radiusTarget) :
    cornerRadii (radiusInverse y) = y := by
  have hi := radiusInverse_mem hy
  have hd := inverse_den_pos hy
  apply pair_eq_of_min_sub
  · rw [min_cornerRadii (radiusInverse y).1 (radiusInverse y).2 (by
      have h := hi.1; linarith)]
    dsimp [radiusInverse]
    ring
  · rw [sub_cornerRadii]
    dsimp [radiusInverse]
    field_simp
    nlinarith

theorem radiusSource_isOpen : IsOpen radiusSource := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

theorem radiusTarget_isOpen : IsOpen radiusTarget := by
  have hcmin : Continuous (fun y : ℝ × ℝ => min y.1 y.2) :=
    continuous_fst.min continuous_snd
  have hcmax : Continuous (fun y : ℝ × ℝ => max y.1 y.2) :=
    continuous_fst.max continuous_snd
  exact (isOpen_lt continuous_const hcmin).inter
    ((isOpen_lt hcmin continuous_const).inter (isOpen_lt hcmax continuous_const))

theorem continuous_cornerRadii : Continuous cornerRadii := by
  unfold cornerRadii
  fun_prop

theorem continuousOn_radiusInverse : ContinuousOn radiusInverse radiusTarget := by
  have hcmin : Continuous (fun y : ℝ × ℝ => min y.1 y.2) :=
    continuous_fst.min continuous_snd
  apply ContinuousOn.prodMk
  · exact (continuous_const.sub (continuous_const.mul hcmin)).continuousOn
  · apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.div
    · exact (continuous_snd.sub continuous_fst).continuousOn
    · exact (continuous_const.sub (continuous_const.mul hcmin)).continuousOn
    · intro y hy
      exact ne_of_gt (inverse_den_pos hy)

def radiusHomeomorph : radiusSource ≃ₜ radiusTarget where
  toFun x := ⟨cornerRadii x, cornerRadii_mem x.property⟩
  invFun y := ⟨radiusInverse y, radiusInverse_mem y.property⟩
  left_inv x := Subtype.ext (radiusInverse_cornerRadii x.property)
  right_inv y := Subtype.ext (cornerRadii_radiusInverse y.property)
  continuous_toFun := (continuous_cornerRadii.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
    continuousOn_radiusInverse).subtype_mk _

@[simp] theorem radiusHomeomorph_apply (x : radiusSource) :
    (radiusHomeomorph x : ℝ × ℝ) = cornerRadii x := rfl

@[simp] theorem radiusHomeomorph_symm_apply (y : radiusTarget) :
    (radiusHomeomorph.symm y : ℝ × ℝ) = radiusInverse y := rfl

end Poincare4D.ActualC3CornerRadiusHomeomorph
