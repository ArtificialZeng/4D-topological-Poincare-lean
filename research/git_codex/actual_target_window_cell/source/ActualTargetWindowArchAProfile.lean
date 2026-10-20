import ActualTargetWindowHookAProfile

/-! The full real A-arch: both original straight arms and the actual hook. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualSignedRamifiedDesignBridge

def archARadius (x : ℝ × ℂ) : ℝ :=
  Real.sqrt (x.2.re ^ 2 + (max (128 * (x.1 - (2 * Real.pi + θA))) 0) ^ 2)

def archAProfile (x : ℝ × ℂ) : Prop :=
  x.1 ∈ windowInterval ∧ (archARadius x - 1) ^ 2 + x.2.im ^ 2 < (1 / 32 : ℝ) ^ 2

/-- The strict interior of the actual full A tube, with original core parameter. -/
def archAInterior (c : Bool) : Set (ℝ × ℂ) :=
  {x | ∃ σ ζ, sI ≤ σ ∧ σ ≤ sIII ∧ ‖ζ‖ < 2 ∧ bandPt c (σ, ζ) = x}

theorem archAProfile_above (x : ℝ × ℂ) (hθ : 2 * Real.pi + θA ≤ x.1) :
    archAProfile x ↔ hookAProfile x := by
  have hm : max (128 * (x.1 - (2 * Real.pi + θA))) 0 =
      128 * (x.1 - (2 * Real.pi + θA)) := max_eq_left (by linarith)
  have hr : archARadius x = hookARadius x := by simp only [archARadius, hookARadius, hm]
  constructor
  · intro hx; exact ⟨hθ, hr ▸ hx.2⟩
  · intro hx; exact ⟨hookAProfile_window hx, hr.symm ▸ hx.2⟩

theorem archAProfile_below (x : ℝ × ℂ) (hθ : x.1 ≤ 2 * Real.pi + θA) :
    archAProfile x ↔ x.1 ∈ windowInterval ∧
      (‖x.2 - 1‖ < 1 / 32 ∨ ‖x.2 + 1‖ < 1 / 32) := by
  have hm : max (128 * (x.1 - (2 * Real.pi + θA))) 0 = 0 := max_eq_right (by linarith)
  have hr : archARadius x = |x.2.re| := by simp [archARadius, hm, Real.sqrt_sq_eq_abs]
  have hp := nsq (x.2 - 1)
  have hn := nsq (x.2 + 1)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero] at hp hn
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    change x.1 ∈ windowInterval ∧ (archARadius x - 1) ^ 2 + x.2.im ^ 2 < (1 / 32 : ℝ) ^ 2 at hx
    rw [hr] at hx
    by_cases hq : 0 ≤ x.2.re
    · left
      rw [abs_of_nonneg hq] at hx
      nlinarith [hx.2, norm_nonneg (x.2 - 1)]
    · right
      rw [abs_of_neg (not_le.mp hq)] at hx
      nlinarith [hx.2, norm_nonneg (x.2 + 1)]
  · rintro ⟨hw, hq | hq⟩ <;> refine ⟨hw, ?_⟩ <;> rw [hr]
    · have hsign : 0 ≤ x.2.re := by nlinarith [norm_nonneg (x.2 - 1), sq_nonneg x.2.im]
      rw [abs_of_nonneg hsign]
      nlinarith [norm_nonneg (x.2 - 1)]
    · have hsign : x.2.re ≤ 0 := by nlinarith [norm_nonneg (x.2 + 1), sq_nonneg x.2.im]
      rw [abs_of_nonpos hsign]
      nlinarith [norm_nonneg (x.2 + 1)]

/-- Actual scale and framing on the real positive arm. -/
theorem bandPt_arcI (c : Bool) {σ : ℝ} (hσ1 : sI ≤ σ) (hσ2 : σ < sW1) (ζ : ℂ) :
    bandPt c (σ, ζ) = (ΘI σ, 1 + (1 / 64 : ℂ) * bconj c ζ) := by
  have hθ := ΘI_ge_of_sI hσ1
  have hhigh : 3 / 8 + 1 / 128 ≤ ΘI σ := le_trans thF'_ge hθ
  have hhigh1 : 1 ≤ ΘI σ := le_trans thF'_ge_one hθ
  unfold bandPt
  rw [tubeChart_arcI (lt_of_lt_of_le sW4_lt_sI hσ1) hσ2]
  have hl : bandLev (σ, ζ) = ΘI σ := by
    unfold bandLev
    exact ite_eq_left hσ2.le
  rw [hl]
  apply Prod.ext
  · rfl
  · simp only [arcMap, WI_of_ge hhigh, AI_of_ge hhigh1, frameMap_zero_false]
    cases c <;> norm_num [bconj, wtr, lq, map_ofNat] <;> ring

/-- Actual scale and framing on the real negative arm. -/
theorem bandPt_arcIII (c : Bool) {σ : ℝ} (hσ1 : sW2 < σ) (hσ2 : σ ≤ sIII) (ζ : ℂ) :
    bandPt c (σ, ζ) = (ΘIII σ, -1 - (1 / 64 : ℂ) * bconj c ((starRingEnd ℂ) ζ)) := by
  have hθ := ΘIII_ge_of_sIII hσ2
  have hhigh : 3 / 8 + 1 / 128 ≤ ΘIII σ := le_trans thF'_ge hθ
  have hhigh1 : 1 ≤ ΘIII σ := le_trans thF'_ge_one hθ
  unfold bandPt
  rw [tubeChart_arcIII hσ1 (lt_of_le_of_lt hσ2 sIII_lt_sW3)]
  have hl : bandLev (σ, ζ) = ΘIII σ := by
    unfold bandLev
    rw [ite_eq_right (not_le.mpr (lt_trans sW1_lt_sW2 hσ1)), ite_eq_right (not_le.mpr hσ1)]
  rw [hl]
  apply Prod.ext
  · rfl
  · simp only [arcMap, WIII, AIII, WI_of_ge hhigh, AI_of_ge hhigh1, add_zero, frameMap_pi_true]
    cases c <;> norm_num [bconj, wtr, lq, map_ofNat] <;> ring

theorem bandPt_hook (c : Bool) {σ : ℝ} (hσ1 : sW1 ≤ σ) (hσ2 : σ ≤ sW2) (ζ : ℂ) :
    bandPt c (σ, ζ) = hookAPoint c σ ζ := by
  unfold bandPt
  rw [tubeChart_hookA hσ1 hσ2]
  apply Prod.ext
  · change bandLev (σ, ζ) = _
    unfold bandLev
    rcases eq_or_lt_of_le hσ1 with h | h
    · subst σ
      rw [ite_eq_left le_rfl]
      change ΘI sW1 = (hookAPoint c sW1 ζ).1
      rw [Poincare4D.BingShrinking.Whitehead.ΘI_sW1]
      simp [hookAPoint, φA_sW1]
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left hσ2]
      rfl
  · rfl

theorem archAInterior_subset_profile (c : Bool) {x : ℝ × ℂ} (hx : x ∈ archAInterior c) :
    archAProfile x := by
  obtain ⟨σ, ζ, hσ1, hσ2, hn, rfl⟩ := hx
  rcases lt_or_ge σ sW1 with h1 | h1
  · rw [bandPt_arcI c hσ1 h1]
    have htop : ΘI σ < 2 * Real.pi + θA := by
      rw [← Poincare4D.BingShrinking.Whitehead.ΘI_sW1]
      unfold ΘI; linarith
    apply (archAProfile_below _ htop.le).mpr
    refine ⟨⟨ΘI_ge_of_sI hσ1, ?_⟩, Or.inl ?_⟩
    · unfold θA at htop; linarith
    · simp only [add_sub_cancel_left, norm_mul, norm_bconj]
      norm_num only [Complex.norm_div, norm_one, Complex.norm_ofNat]
      nlinarith
  · rcases le_or_gt σ sW2 with h2 | h2
    · rw [bandPt_hook c h1 h2]
      exact (archAProfile_above _ (hookAPoint_profile c h1 h2 hn).1).mpr
        (hookAPoint_profile c h1 h2 hn)
    · rw [bandPt_arcIII c h2 hσ2]
      have htop : ΘIII σ < 2 * Real.pi + θA := by
        rw [← Poincare4D.BingShrinking.Whitehead.ΘIII_sW2]
        unfold ΘIII; linarith
      apply (archAProfile_below _ htop.le).mpr
      refine ⟨⟨ΘIII_ge_of_sIII hσ2, ?_⟩, Or.inr ?_⟩
      · unfold θA at htop; linarith
      · rw [show (-1 - (1 / 64 : ℂ) * bconj c ((starRingEnd ℂ) ζ)) + 1 =
            -((1 / 64 : ℂ) * bconj c ((starRingEnd ℂ) ζ)) by ring,
          norm_neg, norm_mul, norm_bconj, Complex.norm_conj]
        norm_num only [Complex.norm_div, norm_one, Complex.norm_ofNat]
        nlinarith

theorem archAProfile_parameters (c : Bool) {x : ℝ × ℂ} (hx : archAProfile x) :
    ∃ σ ζ, sI ≤ σ ∧ σ ≤ sIII ∧ ‖ζ‖ < 2 ∧ bandPt c (σ, ζ) = x := by
  rcases lt_or_ge x.1 (2 * Real.pi + θA) with hθ | hθ
  · obtain ⟨hw, hq | hq⟩ := (archAProfile_below x hθ.le).mp hx
    · let σ : ℝ := (x.1 + 3 * Real.pi - 3 / 4) / 4
      let ζ : ℂ := (64 : ℂ) * bconj c (x.2 - 1)
      have hσ1 : sI ≤ σ := by
        have hlow := hw.1
        dsimp [σ, sI, thF'] at *; linarith
      have hσ2 : σ < sW1 := by
        dsimp [σ, sW1, θA] at *; linarith
      have hσ3 : σ ≤ sIII := hσ2.le.trans (sW1_lt_sW2.le.trans sW2_lt_sIII.le)
      have hn : ‖ζ‖ < 2 := by
        dsimp [ζ]; rw [norm_mul, norm_bconj]; norm_num; linarith
      refine ⟨σ, ζ, hσ1, hσ3, hn, ?_⟩
      rw [bandPt_arcI c hσ1 hσ2]
      apply Prod.ext
      · dsimp [σ, ΘI]; ring
      · change 1 + (1 / 64 : ℂ) * bconj c (((64 : ℝ) : ℂ) * bconj c (x.2 - 1)) = x.2
        rw [bconj_real_mul, bconj_bconj]
        push_cast
        ring
    · let σ : ℝ := (9 * Real.pi - 3 / 4 - x.1) / 4
      let ζ : ℂ := (starRingEnd ℂ) (bconj c (-((64 : ℂ) * (x.2 + 1))))
      have hσ1 : sW2 < σ := by
        dsimp [σ, sW2, θA] at *; linarith
      have hσ2 : σ ≤ sIII := by
        have hlow := hw.1
        dsimp [σ, sIII, thF'] at *; linarith
      have hσ3 : sI ≤ σ := sI_lt_sW1.le.trans (sW1_lt_sW2.le.trans hσ1.le)
      have hn : ‖ζ‖ < 2 := by
        dsimp [ζ]; rw [Complex.norm_conj, norm_bconj, norm_neg, norm_mul]; norm_num; linarith
      refine ⟨σ, ζ, hσ3, hσ2, hn, ?_⟩
      rw [bandPt_arcIII c hσ1 hσ2]
      apply Prod.ext
      · dsimp [σ, ΘIII]; ring
      · change -1 - (1 / 64 : ℂ) * bconj c ((starRingEnd ℂ)
            ((starRingEnd ℂ) (bconj c (-((64 : ℂ) * (x.2 + 1)))))) = x.2
        rw [starRingEnd_self_apply, bconj_bconj]
        ring
  · have hp := (archAProfile_above x hθ).mp hx
    obtain ⟨σ, ζ, h1, h2, hn, he⟩ := (hookAInterior_iff_profile c x).mpr hp
    refine ⟨σ, ζ, sI_lt_sW1.le.trans h1, h2.trans sW2_lt_sIII.le, hn, ?_⟩
    rw [bandPt_hook c h1 h2, he]

theorem archAInterior_iff_profile (c : Bool) (x : ℝ × ℂ) :
    x ∈ archAInterior c ↔ archAProfile x :=
  ⟨archAInterior_subset_profile c, archAProfile_parameters c⟩

/-- Original target coordinates of the full real A arch, including both seams. -/
theorem bandPt_target_coordinates (s : Bool) {σ : ℝ}
    (hσ1 : sI ≤ σ) (hσ2 : σ ≤ sIII) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    let a := tubeBoundaryParam (σ : Real.Angle) ζ hζ
    ((target s true false a).1 : ℂ) = (bandPt (xor s true) (σ, ζ)).2 ∧
    ((target s true false a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (bandPt (xor s true) (σ, ζ)).1 : Circle) : ℂ) := by
  obtain ⟨hq, hn⟩ := target_tubeBoundaryParam s (σ : Real.Angle) ζ hζ
  constructor
  · exact hq
  · rcases lt_or_ge σ sW1 with h1 | h1
    · rw [bandPt_arcI (xor s true) hσ1 h1]
      rw [hn, tubeChart_arcI (lt_of_lt_of_le sW4_lt_sI hσ1) h1]
      exact congrArg (fun u : Circle => GlobalSelfPlumbing.normalRadius • (u : ℂ))
        (Real.Angle.toCircle_coe (ΘI σ))
    · rcases le_or_gt σ sW2 with h2 | h2
      · rw [bandPt_hook (xor s true) h1 h2]
        exact (hookAPoint_target_coordinates s h1 h2 hζ).2
      · rw [bandPt_arcIII (xor s true) h2 hσ2]
        rw [hn, tubeChart_arcIII h2 (lt_of_le_of_lt hσ2 sIII_lt_sW3)]
        exact congrArg (fun u : Circle => GlobalSelfPlumbing.normalRadius • (u : ℂ))
          (Real.Angle.toCircle_coe (ΘIII σ))

/-- The actual original coface branch along the full floor-side arch. -/
def actualArchADeleted (s : Bool) : Set (ℝ × ℂ) :=
  {x | x.1 ∈ windowInterval ∧ ∃ (a : Parameters) (σ : ℝ),
    sI ≤ σ ∧ σ ≤ sIII ∧ a.1 = -(σ : Real.Angle) ∧ ‖(a.2 : ℂ)‖ < 2 ∧
    ((target s true false a).1 : ℂ) = x.2 ∧
    ((target s true false a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp x.1 : Circle) : ℂ)}

/-- Exact max-height groove inequality, with a two-sided inverse to the
original coface parameter branch. No geometric image certificate is an input. -/
theorem actualArchADeleted_iff_profile (s : Bool) (x : ℝ × ℂ) :
    x ∈ actualArchADeleted s ↔ archAProfile x := by
  constructor
  · rintro ⟨hxw, a, σ, hσ1, hσ2, haσ, han, haq, hah⟩
    let g := parameterGauge true false a
    let ζ : ℂ := (g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)
    have hg : g.1 = (σ : Real.Angle) := by
      change -a.1 = (σ : Real.Angle)
      rw [haσ, neg_neg]
    have hζ : ‖ζ‖ < 2 := by
      change ‖(g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)‖ < 2
      rw [norm_twist]
      exact han
    let z := bandPt (xor s true) (σ, ζ)
    let b := tubeBoundaryParam (σ : Real.Angle) ζ hζ.le
    have hbase : ((target s true false a).1 : ℂ) = ((target s true false b).1 : ℂ) := by
      rw [target_base_baseConj]
      change 4 * bconj (xor s true) (tubeChart (g.1, ζ)).2 = _
      rw [hg]
      exact (target_tubeBoundaryParam s (σ : Real.Angle) ζ hζ.le).1.symm
    have hnormal : ((target s true false a).2 : ℂ) = ((target s true false b).2 : ℂ) := by
      rw [target_normal]
      change GlobalSelfPlumbing.normalRadius • ((tubeChart (g.1, ζ)).1.toCircle : ℂ) = _
      rw [hg]
      exact (target_tubeBoundaryParam s (σ : Real.Angle) ζ hζ.le).2.symm
    obtain ⟨hbq, hbh⟩ := bandPt_target_coordinates s hσ1 hσ2 hζ.le
    have hprof : archAProfile z := archAInterior_subset_profile (xor s true) ⟨σ, ζ, hσ1, hσ2, hζ, rfl⟩
    have hexp : Circle.exp z.1 = Circle.exp x.1 := by
      apply Subtype.ext
      have hnr : GlobalSelfPlumbing.normalRadius ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
      exact smul_right_injective ℂ hnr (hbh.symm.trans (hnormal.symm.trans hah))
    have he : z = x := Prod.ext (circle_exp_injective_window hprof.1 hxw hexp)
      (hbq.symm.trans (hbase.symm.trans haq))
    exact he ▸ hprof
  · intro hx
    obtain ⟨σ, ζ, h1, h2, hn, he⟩ := archAProfile_parameters (xor s true) hx
    refine ⟨hx.1, tubeBoundaryParam (σ : Real.Angle) ζ hn.le, σ, h1, h2, rfl,
      (norm_untwistDisk _ _ hn.le).trans_lt hn, ?_⟩
    have hh := bandPt_target_coordinates s h1 h2 hn.le
    rw [he] at hh
    exact hh

theorem archAProfile_mem_actualDeleted (s : Bool) {x : ℝ × ℂ} (hx : archAProfile x) :
    x ∈ actualDeleted s := by
  obtain ⟨_, a, σ, _, _, _, hn, hq, hh⟩ := (actualArchADeleted_iff_profile s x).mpr hx
  exact ⟨a, hn, hq, hh⟩

theorem archAProfile_not_mem_targetWindowCoord (s : Bool) {x : ℝ × ℂ}
    (hx : archAProfile x) : x ∉ targetWindowCoord s :=
  fun hw => hw.2.2 (archAProfile_mem_actualDeleted s hx)

end Poincare4D.ActualBoundaryPsi.TargetWindowCell
