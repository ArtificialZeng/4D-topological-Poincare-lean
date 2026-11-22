import A9XRepairContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private theorem meridian_radius (u : S1) (b : Bool) (s : ℝ) :
    sourceRadius (compressionMeridian u b s) = (1 + max s 0)⁻¹ := by
  have hp : 0 < 1 + max s 0 := by linarith [le_max_right s 0]
  change ‖(1 + max s 0)⁻¹ • (u : ℂ)‖ = _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),mem_sphere_zero_iff_norm.mp u.property,mul_one]

private theorem meridian_outer_radius (u : S1) (b : Bool) {s : ℝ}
    (hs : |s| < rimWindowWidth) : (15 : ℝ) / 16 ≤ sourceRadius (compressionMeridian u b s) := by
  have h : s ≤ 1 / 15 := (abs_lt.mp hs).2.le
  have hr : 0 < 1 + max s 0 := by linarith [le_max_right s 0]
  have hm : max s 0 ≤ 1 / 15 := max_le h (by norm_num)
  have hu : 1 + max s 0 ≤ (16 : ℝ) / 15 := by linarith
  have hv := inv_anti₀ hr hu
  rw [meridian_radius]
  norm_num at hv ⊢
  exact hv

private theorem nonneg_meridian_height (u : S1) (b : Bool) {s : ℝ} (hs : 0 ≤ s) :
    compressionHeight b (compressionMeridian u b s) = 0 := by
  have hd : min (max (-s / 2) 0) (1 / 2) = 0 := by
    rw [max_eq_right (by linarith)]
    exact min_eq_left (by norm_num)
  cases b
  · exact hd
  · change 1 - (1 - min (max (-s / 2) 0) (1 / 2)) = 0
    rw [hd,sub_zero,sub_self]

private theorem cap_meridian_roundingExterior (u : S1) (b : Bool) {s : ℝ}
    (hs : foldWidth ≤ s) (hsmall : s < 1) :
    compressionMeridian u b s ∈ compressionExterior foldWidth := by
  let p := compressionMeridian u b s
  have hnon : 0 ≤ s := foldWidth_pos.le.trans hs
  have hh := nonneg_meridian_height u b hnon
  have hd : compressionDepth b p = s :=
    compressionDepth_meridian u b ⟨by linarith,hsmall⟩
  have hsum : compressionHeight false p + compressionHeight true p = 1 := by
    simp [compressionHeight]
  have ho : compressionDepth (!b) p = s - 2 := by
    cases b <;>
      change _ at hd <;>
      simp only [Bool.not_false, Bool.not_true] <;>
      unfold compressionDepth at hd ⊢ <;> linarith
  intro c
  by_cases hc : c = b
  · subst c
    rw [hd,abs_of_nonneg hnon]
    exact hs
  · have he : c = !b := by cases b <;> cases c <;> simp_all
    rw [he,ho,abs_of_nonpos (by linarith)]
    unfold foldWidth
    linarith

private theorem inwardModel_mem (β : S1) (b : Bool) (q : ℝ × ℝ) :
    inwardRoundingRead β foldWidth b q ∈ row3InwardStrip := by
  let v := inwardPositive foldWidth q.2
  let r := (1 + v)⁻¹
  let u := Circle.exp q.1
  let w := compressionPhase β (roundingAngle b q.2 v)
  have hv : 0 ≤ v := (inwardPositive_bounds foldWidth_pos).1
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hu : ‖r • (u : ℂ)‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  change (r • (u : ℂ),(w : ℂ)) ∈ row3InwardStrip
  have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
  refine ⟨?_,by rw [hw]; norm_num,norm_pos_iff.mp (hu.symm ▸ hr),norm_pos_iff.mp (hw.symm ▸ one_pos)⟩
  rw [hu]
  exact inv_le_one_of_one_le₀ (by linarith)

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
  (a : PortIndex Q 1)

private theorem wider_meridian_side_read (b : Bool) (θ s : ℝ) (hs : s ≤ 0) (h₀ : -1 ≤ s) :
    foldRepaired R a (compressionMeridian (Circle.exp θ) b s) =
      row3InwardStripMap Q a ⟨rimModel R a b (θ,s),inwardModel_mem _ _ _⟩ := by
  let w := compressionPhase (R.compression a.1 a.2).phase (if b then s / 2 else -s / 2)
  let u : S1 := Circle.exp θ
  change foldRepaired R a (compressionMeridian u b s) = _
  rw [foldRepaired_fixedSide R a (compressionMeridian_side u b hs),
    compressionMeridian_torus _ u b hs h₀,← row3InwardStrip_torus_read R a u w]
  apply congrArg (row3InwardStripMap Q a)
  apply Subtype.ext
  change (row3StripTorusPoint (Circle.exp θ) w).val =
      inwardRoundingRead (R.compression a.1 a.2).phase foldWidth b (θ,s)
  simp only [inwardRoundingRead,inwardPositive_of_nonpos foldWidth_pos hs,add_zero,inv_one,one_smul]
  have ha : roundingAngle b s 0 = if b then s / 2 else -s / 2 := by
    cases b <;> simp [roundingAngle] <;> ring
  rw [ha]
  rfl

private theorem wider_meridian_cap_read (b : Bool) (θ s : ℝ) (hs : foldWidth ≤ s)
    (hsmall : s < 1) (hout : (15 : ℝ) / 16 ≤ sourceRadius (compressionMeridian (Circle.exp θ) b s)) :
    foldRepaired R a (compressionMeridian (Circle.exp θ) b s) =
      row3InwardStripMap Q a ⟨rimModel R a b (θ,s),inwardModel_mem _ _ _⟩ := by
  let p := compressionMeridian (Circle.exp θ) b s
  have he : p ∈ foldExterior := Or.inr hout
  have hr : (7 : ℝ) / 8 ≤ ‖(p.val.1 : ℂ)‖ := (by norm_num : (7 : ℝ) / 8 ≤ 15 / 16).trans hout
  have hs0 : 0 ≤ s := foldWidth_pos.le.trans hs
  have hx : p ∈ compressionExterior foldWidth := cap_meridian_roundingExterior _ _ hs hsmall
  have hval : baseRounded R a p = (row3CollaredCompression R a).cap p.val.1 :=
    (row3InwardRoundingTrack_exterior R a foldWidth_pos foldWidth_le 1 hx).trans
      (compressionSphere_cap _ _ (compressionMeridian_caps _ _ hs0))
  change foldTrack R a (1,p) = _
  rw [foldTrack_exterior R a 1 p he,hval,row3CollaredCompression_read R a p.val.1 hr]
  change row3InwardStripMap Q a _ = row3InwardStripMap Q a _
  apply congrArg (row3InwardStripMap Q a)
  apply Subtype.ext
  have hv : inwardPositive foldWidth s = s := by
    rw [← inwardRoundingProfile_terminal]
    rw [inwardRoundingProfile_exterior foldWidth_pos (show foldWidth ≤ |s| by rwa [abs_of_nonneg hs0]),max_eq_left hs0]
  have ha : roundingAngle b s s = 0 := by cases b <;> simp [roundingAngle]
  change ((1 + max s 0)⁻¹ • (Circle.exp θ : ℂ), ((R.compression a.1 a.2).phase : ℂ)) =
    inwardRoundingRead (R.compression a.1 a.2).phase foldWidth b (θ,s)
  simp [inwardRoundingRead,hv,ha,max_eq_left hs0,compressionPhase]

/-- The same terminal formula reads the actual map on an open signed band
containing both original band edges, with no change to the fixed torus. -/
theorem foldRepaired_wider_rim_read (b : Bool) (θ s : ℝ) (h : |s| < rimWindowWidth) :
    ∃ x : row3InwardStrip, x.val = rimModel R a b (θ,s) ∧
      foldRepaired R a (compressionMeridian (Circle.exp θ) b s) = row3InwardStripMap Q a x := by
  let u := Circle.exp θ
  let p := compressionMeridian u b s
  let x : row3InwardStrip := ⟨rimModel R a b (θ,s),inwardModel_mem _ _ _⟩
  refine ⟨x,rfl,?_⟩
  have hout := meridian_outer_radius u b h
  have he : p ∈ foldExterior := Or.inr hout
  have ht : s ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    unfold rimWindowWidth at hl hu
    exact ⟨by linarith,by linarith⟩
  by_cases hs : |s| ≤ foldWidth
  · obtain ⟨hm,hread⟩ := row3InwardRounded_meridian R a foldWidth_pos foldWidth_le b θ s hs
    exact (foldTrack_exterior R a 1 p he).trans hread
  · rcases le_or_gt s 0 with hneg | hpos
    · exact wider_meridian_side_read R a b θ s hneg ht.1.le
    · exact wider_meridian_cap_read R a b θ s (by
        rw [abs_of_nonneg hpos.le] at hs
        exact le_of_not_ge hs) ht.2 hout

end Poincare4D.A9X
