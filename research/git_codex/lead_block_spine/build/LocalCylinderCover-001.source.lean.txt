import LocalCylinderInjective

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)

 theorem localCylinder_cover_arm (p : KinkyPlumbing.Ambient)
    (ha : 0 < ‖p.1‖) (hb : 0 < ‖p.2‖)
    (horder : ‖p.2‖ ≤ ‖p.1‖) (har : ‖p.1‖ ≤ portRadius) (hbr : ‖p.2‖ ≤ normalRadius) :
    ∃ (q : KinkyPlumbing.Ambient) (t : I), q ∈ localRim ∧ 0 < (t : ℝ) ∧ localCylinder t q = p := by
  let t : I := ⟨‖p.2‖ / normalRadius,
    div_nonneg hb.le (by norm_num [normalRadius]),
    (div_le_one (by norm_num [normalRadius])).mpr hbr⟩
  have ht : 0 < (t : ℝ) := div_pos hb (by norm_num [normalRadius])
  have hd : 0 < 2-(t : ℝ) := by linarith [t.2.2]
  let A : ℝ := (‖p.1‖ + 2*(1-(t : ℝ))*normalRadius) / (2-(t : ℝ))
  have htr : (t : ℝ)*normalRadius = ‖p.2‖ := div_mul_cancel₀ _ (by norm_num [normalRadius])
  have hAeq : (2-(t : ℝ))*A = ‖p.1‖ + 2*(1-(t : ℝ))*normalRadius :=
    mul_div_cancel₀ _ hd.ne'
  have hAl : normalRadius ≤ A := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  have hAu : A ≤ portRadius := by
    apply (div_le_iff₀ hd).mpr
    norm_num [normalRadius,portRadius] at har htr ⊢
    nlinarith
  have hA : 0 < A := lt_of_lt_of_le (by norm_num [normalRadius]) hAl
  let q : KinkyPlumbing.Ambient :=
    ((A / ‖p.1‖) • p.1, (normalRadius / ‖p.2‖) • p.2)
  have hq1 : ‖q.1‖ = A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hA ha)]
    exact div_mul_cancel₀ _ ha.ne'
  have hq2 : ‖q.2‖ = normalRadius := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [normalRadius]) hb)]
    exact div_mul_cancel₀ _ hb.ne'
  have hq : q ∈ localRim := by
    refine ⟨?_,?_,Or.inl ⟨?_,hq2⟩⟩
    · rw [hq1]; exact hAl
    · rw [hq2]
    · rw [hq1]; exact hAu
  refine ⟨q,t,hq,ht,?_⟩
  rw [localCylinder_arm t q hq (by rw [hq1,hq2]; exact hAl)]
  apply Prod.ext
  · change ((t : ℝ)+(1-(t : ℝ))*(2*(‖q.1‖-normalRadius)/‖q.1‖)) •
      ((A / ‖p.1‖) • p.1) = p.1
    rw [hq1,smul_smul]
    have hfactor : ((t : ℝ)+(1-(t : ℝ))*(2*(A-normalRadius)/A))*(A / ‖p.1‖) = 1 := by
      field_simp
      norm_num [normalRadius] at hAeq
      nlinarith [hAeq]
    rw [hfactor,one_smul]
  · change (t : ℝ) • ((normalRadius / ‖p.2‖) • p.2) = p.2
    rw [smul_smul]
    have hfactor : (t : ℝ)*(normalRadius / ‖p.2‖) = 1 := by
      rw [← mul_div_assoc,htr]
      exact div_self hb.ne'
    rw [hfactor,one_smul]

 theorem localCylinder_cover (p : KinkyPlumbing.Ambient)
    (hp : p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (hz : p.1 ≠ 0) (hw : p.2 ≠ 0) :
    ∃ (q : KinkyPlumbing.Ambient) (t : I), q ∈ localRim ∧ 0 < (t : ℝ) ∧ localCylinder t q = p := by
  have ha := norm_pos_iff.mpr hz
  have hb := norm_pos_iff.mpr hw
  rcases le_total ‖p.2‖ ‖p.1‖ with h | h
  · apply localCylinder_cover_arm p ha hb h
    · rcases hp with hp | hp
      · exact hp.1
      · exact hp.1.trans (by norm_num [normalRadius,portRadius])
    · rcases hp with hp | hp
      · exact hp.2
      · exact h.trans hp.1
  · have hmax : ‖p.2‖ ≤ portRadius := by
      rcases hp with hp | hp
      · exact hp.2.trans (by norm_num [normalRadius,portRadius])
      · exact hp.2
    have hmin : ‖p.1‖ ≤ normalRadius := by
      rcases hp with hp | hp
      · exact h.trans hp.2
      · exact hp.1
    obtain ⟨q,t,hq,ht,he⟩ := localCylinder_cover_arm p.swap hb ha h hmax hmin
    refine ⟨q.swap,t,localRim_swap q hq,ht,?_⟩
    rw [localCylinder_swap,he]
    rfl

end Poincare4D.BlockSpineConstruction
