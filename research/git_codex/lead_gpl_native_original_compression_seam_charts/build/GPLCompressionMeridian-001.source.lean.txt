import GPLCompressionSource

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34

private def seamRadius (s : ℝ) : ℝ := (1 + max s 0)⁻¹
private def seamDepth (s : ℝ) : ℝ := min (max (-s / 2) 0) (1 / 2)

private theorem seamRadius_pos (s : ℝ) : 0 < seamRadius s :=
  inv_pos.mpr (by linarith [le_max_right s 0])

private theorem seamRadius_le (s : ℝ) : seamRadius s ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [le_max_right s 0])

private theorem seamRadius_side {s : ℝ} (hs : s ≤ 0) : seamRadius s = 1 := by
  simp [seamRadius, max_eq_right hs]

private theorem seamDepth_cap {s : ℝ} (hs : 0 ≤ s) : seamDepth s = 0 := by
  simp [seamDepth, max_eq_right (by linarith : -s / 2 ≤ 0)]

private theorem seamDepth_side {s : ℝ} (hs : s ≤ 0) (h₀ : -1 ≤ s) :
    seamDepth s = -s / 2 := by
  unfold seamDepth
  rw [max_eq_left (by linarith : 0 ≤ -s / 2), min_eq_left (by linarith : -s / 2 ≤ 1 / 2)]

private def seamDisk (u : S1) (s : ℝ) : UnitDisk :=
  ⟨seamRadius s • (u : ℂ), by
    rw [mem_closedBall, dist_zero_right, norm_smul, mem_sphere_zero_iff_norm.mp u.property,
      Real.norm_of_nonneg (seamRadius_pos s).le, mul_one]
    exact seamRadius_le s⟩

private def seamHeight (upper : Bool) (s : ℝ) : unitInterval :=
  ⟨if upper then 1 - seamDepth s else seamDepth s, by
    have h₁ : 0 ≤ seamDepth s := le_min (le_max_right _ _) (by norm_num)
    have h₂ : seamDepth s ≤ 1 / 2 := min_le_right _ _
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith, by linarith⟩⟩

/-- The actual meridian through a literal rim point at either end.
Positive parameter goes into the cap, negative into the cylinder side. -/
def compressionMeridian (u : S1) (upper : Bool) (s : ℝ) : CylinderSphere :=
  ⟨(seamDisk u s, seamHeight upper s), by
    rcases le_total s 0 with hs | hs
    · left
      change ‖seamRadius s • (u : ℂ)‖ = 1
      rw [seamRadius_side hs, one_smul, mem_sphere_zero_iff_norm.mp u.property]
    · right
      cases upper
      · left; exact Subtype.ext (by change seamDepth s = 0; exact seamDepth_cap hs)
      · right
        apply Subtype.ext
        change 1 - seamDepth s = 1
        rw [seamDepth_cap hs, sub_zero]⟩

theorem continuous_compressionMeridian (u : S1) (upper : Bool) :
    Continuous (compressionMeridian u upper) := by
  have hr : Continuous seamRadius := by
    apply (continuous_const.add (continuous_id.max continuous_const)).inv₀
    intro s
    exact ne_of_gt (by linarith [le_max_right s 0] : 0 < 1 + max s 0)
  have hd : Continuous seamDepth :=
    (((continuous_id.neg.div_const 2).max continuous_const).min continuous_const)
  have hh : Continuous (fun s => (seamHeight upper s : ℝ)) := by
    cases upper
    · exact hd
    · exact continuous_const.sub hd
  exact ((hr.smul continuous_const).subtype_mk _ |>.prodMk (hh.subtype_mk _)).subtype_mk _

theorem compressionMeridian_start (u : S1) (upper : Bool) :
    (compressionMeridian u upper 0).val = (rim u, if upper then 1 else 0) := by
  apply Prod.ext
  · apply Subtype.ext
    change seamRadius 0 • (u : ℂ) = (u : ℂ)
    rw [seamRadius_side le_rfl, one_smul]
  · apply Subtype.ext
    cases upper <;> simp [compressionMeridian, seamHeight, seamDepth]

theorem compressionMeridian_side (u : S1) (upper : Bool) {s : ℝ} (hs : s ≤ 0) :
    compressionMeridian u upper s ∈ TorusCompression.piece true := by
  change ‖seamRadius s • (u : ℂ)‖ = 1
  rw [seamRadius_side hs, one_smul, mem_sphere_zero_iff_norm.mp u.property]

theorem compressionMeridian_rim (u : S1) (upper : Bool) {s : ℝ} (hs : s ≤ 0) :
    (⟨((compressionMeridian u upper s).val.1 : ℂ),
      mem_sphere_zero_iff_norm.mpr (compressionMeridian_side u upper hs)⟩ : S1) = u := by
  apply Subtype.ext
  change seamRadius s • (u : ℂ) = (u : ℂ)
  rw [seamRadius_side hs, one_smul]

theorem compressionMeridian_height (u : S1) (upper : Bool) {s : ℝ}
    (hs : s ≤ 0) (h₀ : -1 ≤ s) :
    ((compressionMeridian u upper s).val.2 : ℝ) =
      if upper then 1 + s / 2 else -s / 2 := by
  change (if upper then 1 - seamDepth s else seamDepth s) = _
  rw [seamDepth_side hs h₀]
  split <;> ring

theorem compressionMeridian_caps (u : S1) (upper : Bool) {s : ℝ} (hs : 0 ≤ s) :
    compressionMeridian u upper s ∈ TorusCompression.piece false := by
  change seamHeight upper s = 0 ∨ seamHeight upper s = 1
  cases upper
  · left; exact Subtype.ext (by change seamDepth s = 0; exact seamDepth_cap hs)
  · right
    apply Subtype.ext
    change 1 - seamDepth s = 1
    rw [seamDepth_cap hs, sub_zero]

theorem compressionMeridian_cap_interior (u : S1) (upper : Bool) {s : ℝ} (hs : 0 < s) :
    compressionMeridian u upper s ∉ TorusCompression.piece true := by
  change ‖seamRadius s • (u : ℂ)‖ ≠ 1
  rw [norm_smul, Real.norm_of_nonneg (seamRadius_pos s).le,
    mem_sphere_zero_iff_norm.mp u.property, mul_one]
  exact ne_of_lt (inv_lt_one_of_one_lt₀ (by rw [max_eq_left hs.le]; linarith))

theorem compressionMeridian_side_interior (u : S1) (upper : Bool) {s : ℝ}
    (hs : s < 0) (h₀ : -1 < s) : compressionMeridian u upper s ∉ TorusCompression.piece false := by
  change ¬ ((compressionMeridian u upper s).val.2 = 0 ∨ (compressionMeridian u upper s).val.2 = 1)
  intro h
  have hh := compressionMeridian_height u upper hs.le h₀.le
  rcases h with h | h
  · rw [h] at hh
    cases upper <;> simp at hh <;> linarith
  · rw [h] at hh
    cases upper <;> simp at hh <;> linarith

/-- A chart about either seam contains a genuine interval of both branches
of the literal meridian. -/
theorem compressionMeridian_crosses_chart (u : S1) (upper : Bool) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ s ∈ Ioo (-ε) ε,
      compressionMeridian u upper s ∈ (compressionChartAt (compressionMeridian u upper 0)).source := by
  let c := compressionChartAt (compressionMeridian u upper 0)
  have ho := c.open_source.preimage (continuous_compressionMeridian u upper)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho 0 (mem_compressionChartAt _)
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, ?_⟩
  intro s hs
  apply hb
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨(neg_le_neg (min_le_left r 1)).trans_lt hs.1, hs.2.trans_le (min_le_left r 1)⟩

end Poincare4D.Thm51Rows34
