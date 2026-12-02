import GPLCompressionRoundingProfile

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34

def compressionHeight (upper : Bool) (p : CylinderSphere) : ℝ :=
  if upper then 1 - (p.val.2 : ℝ) else (p.val.2 : ℝ)

/-- A continuous normal parameter on the literal source. The clipping only
defines the coordinate at the centers of the caps, outside the seam bands. -/
def compressionDepth (upper : Bool) (p : CylinderSphere) : ℝ :=
  (max ‖(p.val.1 : ℂ)‖ (1 / 2))⁻¹ - 1 - 2 * compressionHeight upper p

theorem compressionDepth_continuous (upper : Bool) : Continuous (compressionDepth upper) := by
  have hz : Continuous (fun p : CylinderSphere => (p.val.1 : ℂ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have ht : Continuous (fun p : CylinderSphere => (p.val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hh : Continuous (compressionHeight upper) := by
    cases upper
    · exact ht
    · exact continuous_const.sub ht
  exact (((hz.norm.max continuous_const).inv₀
    (fun _ => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)))).sub
    continuous_const).sub (continuous_const.mul hh)

def compressionBand (δ : ℝ) (upper : Bool) : Set CylinderSphere :=
  {p | |compressionDepth upper p| ≤ δ}

def compressionExterior (δ : ℝ) : Set CylinderSphere :=
  {p | ∀ upper : Bool, δ ≤ |compressionDepth upper p|}

theorem compressionBand_closed (δ : ℝ) (upper : Bool) : IsClosed (compressionBand δ upper) :=
  isClosed_le (compressionDepth_continuous upper).abs continuous_const

theorem compressionExterior_closed (δ : ℝ) : IsClosed (compressionExterior δ) := by
  have he : compressionExterior δ = ⋂ b : Bool, {p | δ ≤ |compressionDepth b p|} := by
    ext p
    simp only [compressionExterior, mem_setOf_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter (fun b => isClosed_le continuous_const (compressionDepth_continuous b).abs)

theorem compressionDepth_side (b : Bool) (p : CylinderSphere) (hp : ‖(p.val.1 : ℂ)‖ = 1) :
    compressionDepth b p = -2 * compressionHeight b p := by
  rw [compressionDepth, hp, max_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1), inv_one,
    sub_self, zero_sub]
  ring

theorem compressionHeight_cap (b : Bool) (p : CylinderSphere)
    (hp : p.val.2 = 0 ∨ p.val.2 = 1) :
    compressionHeight b p = 0 ∨ compressionHeight b p = 1 := by
  rcases hp with h | h <;> cases b <;> simp [compressionHeight, h]

theorem compressionHeight_cap_band {δ : ℝ} (hδ : δ < 1) (b : Bool) (p : CylinderSphere)
    (hb : p ∈ compressionBand δ b) (hp : p.val.2 = 0 ∨ p.val.2 = 1) :
    compressionHeight b p = 0 := by
  rcases compressionHeight_cap b p hp with h | h
  · exact h
  have hinv : (max ‖(p.val.1 : ℂ)‖ (1 / 2))⁻¹ ≤ 2 := by
    calc
      _ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) (le_max_right _ _)
      _ = 2 := by norm_num
  change |compressionDepth b p| ≤ δ at hb
  have hlo := (abs_le.mp hb).1
  change -δ ≤ (max ‖(p.val.1 : ℂ)‖ (1 / 2))⁻¹ - 1 - 2 * compressionHeight b p at hlo
  rw [h] at hlo
  linarith

theorem compressionBand_radius {δ : ℝ} (hδ : δ < 1) (b : Bool) (p : CylinderSphere)
    (hb : p ∈ compressionBand δ b) : (1 : ℝ) / 2 < ‖(p.val.1 : ℂ)‖ := by
  rcases p.property with hp | hp
  · rw [hp]; norm_num
  have hh := compressionHeight_cap_band hδ b p hb hp
  by_contra! hn
  have hs : compressionDepth b p = 1 := by
    rw [compressionDepth, max_eq_right hn, hh]
    norm_num
  change |compressionDepth b p| ≤ δ at hb
  have hu := (abs_le.mp hb).2
  rw [hs] at hu
  linarith

theorem compressionBands_disjoint {δ : ℝ} (hδ : δ < 1) :
    Disjoint (compressionBand δ false) (compressionBand δ true) := by
  apply Set.disjoint_left.mpr
  intro p hl hu
  have hsum : compressionHeight false p + compressionHeight true p = 1 := by
    simp [compressionHeight]
  rcases p.property with hp | hp
  · change |compressionDepth false p| ≤ δ at hl
    change |compressionDepth true p| ≤ δ at hu
    have h₁ := (abs_le.mp hl).1
    have h₂ := (abs_le.mp hu).1
    rw [compressionDepth_side _ _ hp] at h₁ h₂
    linarith
  · have h₁ := compressionHeight_cap_band hδ false p hl hp
    have h₂ := compressionHeight_cap_band hδ true p hu hp
    linarith

theorem compressionDepth_cap_band {δ : ℝ} (hδ : δ < 1) (b : Bool) (p : CylinderSphere)
    (hb : p ∈ compressionBand δ b) (hp : p.val.2 = 0 ∨ p.val.2 = 1) :
    compressionDepth b p = ‖(p.val.1 : ℂ)‖⁻¹ - 1 := by
  rw [compressionDepth, compressionHeight_cap_band hδ b p hb hp,
    max_eq_left (compressionBand_radius hδ b p hb).le, mul_zero, sub_zero]

/-- Direction of the actual disk coordinate. All points of these seam bands
have nonzero disk coordinate. -/
def compressionBandDirection {δ : ℝ} (hδ : δ < 1) (b : Bool) (p : compressionBand δ b) : S1 :=
  ⟨‖(p.val.val.1 : ℂ)‖⁻¹ • (p.val.val.1 : ℂ), by
    have hr := (by norm_num : (0 : ℝ) < 1 / 2).trans (compressionBand_radius hδ b p p.property)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_cancel₀ hr.ne']⟩

theorem compressionBandDirection_continuous {δ : ℝ} (hδ : δ < 1) (b : Bool) :
    Continuous (compressionBandDirection hδ b) := by
  have hz : Continuous (fun p : compressionBand δ b => (p.val.val.1 : ℂ)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact ((hz.norm.inv₀ (fun p => ne_of_gt
    ((by norm_num : (0 : ℝ) < 1 / 2).trans (compressionBand_radius hδ b p p.property)))).smul hz).subtype_mk _

/-- The band parameter is exactly the accepted native seam meridian
parameter near either rim. -/
theorem compressionDepth_meridian (u : S1) (b : Bool) {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    compressionDepth b (compressionMeridian u b s) = s := by
  rcases le_total s 0 with hside | hcap
  · rw [compressionDepth_side b _ (compressionMeridian_side u b hside)]
    have hh := compressionMeridian_height u b hside hs.1.le
    cases b <;> simp only [compressionHeight, Bool.false_eq_true, ↓reduceIte] at * <;> linarith
  · have hpos : 0 < 1 + s := by linarith
    have hh : compressionHeight b (compressionMeridian u b s) = 0 := by
      have hd : min (max (-s / 2) 0) (1 / 2) = 0 := by
        rw [max_eq_right (by linarith)]
        exact min_eq_left (by norm_num)
      cases b
      · exact hd
      · change 1 - (1 - min (max (-s / 2) 0) (1 / 2)) = 0
        rw [hd, sub_zero, sub_self]
    have hr : ‖((compressionMeridian u b s).val.1 : ℂ)‖ = (1 + s)⁻¹ := by
      change ‖(1 + max s 0)⁻¹ • (u : ℂ)‖ = _
      rw [max_eq_left hcap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        mem_sphere_zero_iff_norm.mp u.property, mul_one]
    have hr₂ : (1 : ℝ) / 2 ≤ (1 + s)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hpos).mpr (by linarith [hs.2])
    rw [compressionDepth, hr, max_eq_left hr₂, inv_inv, hh]
    ring

end Poincare4D.Thm51Rows34
