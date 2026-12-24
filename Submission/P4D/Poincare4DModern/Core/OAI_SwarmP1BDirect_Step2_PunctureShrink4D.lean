import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 1A-0 (Puncture Shrink): Smooth Multi-Puncture Collar Compression (`OAI_SwarmP1BDirect_Step2_PunctureShrink4D`)

Constructs `p1bStep2_punctureShrink_reparam`: a global `C^∞` diffeomorphism `H_s : Euc2 ≃ₜ Euc2`
fixing `{‖u‖ ≥ 1 / 2}` and every `closedBall (punctureCenter g j) (punctureRadius g)` pointwise,
while shrinking each `(15 / 8) * r_g` puncture collar into `closedBall (c_j) (r_g + ε_buf)`.
Composed with `swarm_exists_root_cut_reparam`, this guarantees that the Stage-1 OAI zero-section
meets `D.Q.patch k` ONLY along the literal `v = 0` sheet `(D.G_W k).stage1.baseMap (u, 0)`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Real

section PunctureShrink

/-- Single-puncture radial collar compression: fixes `{‖u‖ ≤ 1}` and `{‖u‖ ≥ 31/16}` pointwise,
and shrinks `{‖u‖ ≤ 15/8}` into `{‖u‖ ≤ 1 + ε}` for any `0 < ε < 1 / 16`. -/
private theorem exists_single_annulus_compress {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ h : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (h : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (h.symm : Euc2 → Euc2) ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → h u = u ∧ h.symm u = u) ∧
      (∀ u : Euc2, 31 / 16 ≤ ‖u‖ → h u = u ∧ h.symm u = u) ∧
      (∀ u : Euc2, ‖u‖ ≤ 15 / 8 → ‖h u‖ ≤ 1 + ε) := by
  let ρ : ℝ := (1 + ε) / (15 / 8 : ℝ)
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; rw [div_lt_one (by norm_num)]; linarith
  obtain ⟨f₁, hf₁_eq, hf₁_cd, hf₁i_cd, hf₁_out, _⟩ :=
    exists_radialShrink2DR_diffeo (R_buf := (31 / 16 : ℝ) / (15 / 8 : ℝ)) (ε := ρ)
      (by norm_num) hρ0 hρ1
  obtain ⟨f₂, hf₂_eq, hf₂_cd, hf₂i_cd, hf₂_out, _⟩ :=
    exists_radialShrink2DR_diffeo (R_buf := 1 + ε) (ε := ρ) (by linarith) hρ0 hρ1
  let s₁ : Euc2 ≃ₜ Euc2 := Homeomorph.smulOfNeZero (15 / 8 : ℝ)⁻¹ (by norm_num)
  let g₁ : Euc2 ≃ₜ Euc2 := s₁.trans (f₁.trans s₁.symm)
  have hg₁_eq (u : Euc2) : g₁ u = (15 / 8 : ℝ) • f₁ ((15 / 8 : ℝ)⁻¹ • u) := by
    change (15 / 8 : ℝ)⁻¹⁻¹ • f₁ ((15 / 8 : ℝ)⁻¹ • u) = _; rw [inv_inv]
  have hg₁_cd : ContDiff ℝ ∞ (g₁ : Euc2 → Euc2) := by
    have : (g₁ : Euc2 → Euc2) = fun u => (15 / 8 : ℝ) • f₁ ((15 / 8 : ℝ)⁻¹ • u) := funext hg₁_eq
    rw [this]; exact (hf₁_cd.comp (contDiff_id.const_smul _)).const_smul _
  have hg₁i_cd : ContDiff ℝ ∞ (g₁.symm : Euc2 → Euc2) := by
    have : (g₁.symm : Euc2 → Euc2) = fun u => (15 / 8 : ℝ) • f₁.symm ((15 / 8 : ℝ)⁻¹ • u) := funext fun u => by
      change (15 / 8 : ℝ)⁻¹⁻¹ • f₁.symm ((15 / 8 : ℝ)⁻¹ • u) = _; rw [inv_inv]
    rw [this]; exact (hf₁i_cd.comp (contDiff_id.const_smul _)).const_smul _
  have hg₁_in (u : Euc2) (hu : ‖u‖ ≤ 15 / 8) : g₁ u = ρ • u := by
    rw [hg₁_eq, hf₁_eq, radialShrink2DR_on_unit (by norm_num) (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (15 / 8 : ℝ)⁻¹)]; linarith)]
    rw [smul_smul, smul_smul]; congr 1; ring
  have hg₁_out (u : Euc2) (hu : 31 / 16 ≤ ‖u‖) : g₁ u = u := by
    rw [hg₁_eq, (hf₁_out _ (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (15 / 8 : ℝ)⁻¹)]; linarith)).1]
    rw [smul_smul]; norm_num
  have hf₂_in (u : Euc2) (hu : ‖u‖ ≤ 1) : f₂ u = ρ • u := by
    rw [hf₂_eq, radialShrink2DR_on_unit (by linarith) hu]
  have hf₂i_le (w : Euc2) (hw : ‖w‖ ≤ 1 + ε) : ‖f₂.symm w‖ ≤ 1 + ε := by
    by_contra! hgt
    have h1 := (hf₂_out (f₂.symm w) hgt.le).1
    rw [f₂.apply_symm_apply] at h1; rw [← h1] at hgt; linarith
  let h : Euc2 ≃ₜ Euc2 := g₁.trans f₂.symm
  have hh_in (u : Euc2) (hu : ‖u‖ ≤ 1) : h u = u := by
    change f₂.symm (g₁ u) = u; rw [hg₁_in u (by linarith), ← hf₂_in u hu, f₂.symm_apply_apply]
  have hh_out (u : Euc2) (hu : 31 / 16 ≤ ‖u‖) : h u = u := by
    change f₂.symm (g₁ u) = u; rw [hg₁_out u hu, (hf₂_out u (by linarith)).2]
  refine ⟨h, hf₂i_cd.comp hg₁_cd, hg₁i_cd.comp hf₂_cd,
    fun u hu => ⟨hh_in u hu, h.injective ((h.apply_symm_apply u).trans (hh_in u hu).symm)⟩,
    fun u hu => ⟨hh_out u hu, h.injective ((h.apply_symm_apply u).trans (hh_out u hu).symm)⟩,
    fun u hu => ?_⟩
  change ‖f₂.symm (g₁ u)‖ ≤ 1 + ε
  apply hf₂i_le
  rw [hg₁_in u hu, norm_smul, Real.norm_of_nonneg hρ0.le]
  dsimp [ρ]; nlinarith

/-- Global multi-puncture collar compression diffeomorphism `H_s : Euc2 ≃ₜ Euc2`:
fixes `{‖u‖ ≥ 1 / 2}` and every `closedBall (c j) r_g` pointwise, while shrinking every
`closedBall (c j) ((15 / 8) * r_g)` into `closedBall (c j) (r_g + ε_buf)`. -/
theorem p1bStep2_punctureShrink_reparam {g : ℕ} (hg : 1 ≤ g)
    {ε_buf : ℝ} (hε0 : 0 < ε_buf) (hε_lt : ε_buf < (1 / 16 : ℝ) * punctureRadius g) :
    ∃ H_s : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (H_s : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (H_s.symm : Euc2 → Euc2) ∧
      (∀ u : Euc2, (∀ j : Fin g, (31 / 16 : ℝ) * punctureRadius g ≤ ‖u - punctureCenter g j‖) →
        H_s u = u ∧ H_s.symm u = u) ∧
      (∀ u : Euc2, 1 / 2 ≤ ‖u‖ → H_s u = u ∧ H_s.symm u = u) ∧
      (∀ (j : Fin g) (u : Euc2), ‖u - punctureCenter g j‖ ≤ punctureRadius g →
        H_s u = u ∧ H_s.symm u = u) ∧
      (∀ (j : Fin g) (u : Euc2), ‖u - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * punctureRadius g →
        ‖H_s u - punctureCenter g j‖ ≤ punctureRadius g + ε_buf) ∧
      H_s '' ClosedD2 = ClosedD2 ∧
      H_s '' OpenD2 = OpenD2 := by
  classical
  let c := punctureCenter g
  let r := punctureRadius g
  have hr : 0 < r := punctureRadius_pos hg
  have hε_div0 : 0 < ε_buf / r := div_pos hε0 hr
  have hε_div16 : ε_buf / r < 1 / 16 := (div_lt_iff₀ hr).mpr hε_lt
  obtain ⟨h, hh_cd, hhi_cd, hh_in, hh_out, hh_shrink⟩ := exists_single_annulus_compress hε_div0 hε_div16
  have hball_disj : ∀ {i j : Fin g} {u : Euc2}, i ≠ j →
      ‖u - c i‖ < (31 / 16 : ℝ) * r → (31 / 16 : ℝ) * r ≤ ‖u - c j‖ := by
    intro i j u hij hi
    have hsep : 4 * r ≤ ‖c i - c j‖ := punctureCenter_sep hg hij
    have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - c j‖ := by
      have he : c i - c j = (u - c j) - (u - c i) := by abel
      calc ‖c i - c j‖ = ‖(u - c j) - (u - c i)‖ := congrArg norm he
        _ ≤ ‖u - c j‖ + ‖u - c i‖ := norm_sub_le _ _
        _ = ‖u - c i‖ + ‖u - c j‖ := add_comm _ _
    linarith
  have hball_pres : ∀ (w : Euc2), ‖h w‖ < 31 / 16 ↔ ‖w‖ < 31 / 16 := fun w => by
    constructor <;> intro hlt <;> by_contra! hge
    · rw [(hh_out w hge).1] at hlt; linarith
    · have h1 := (hh_out (h w) hge).2
      rw [h.symm_apply_apply] at h1
      rw [← h1] at hge; linarith
  let fwd : Euc2 → Euc2 := fun u =>
    if hex : ∃ j : Fin g, ‖u - c j‖ < (31 / 16 : ℝ) * r then
      let j := Classical.choose hex
      c j + r • h (r⁻¹ • (u - c j))
    else u
  let inv : Euc2 → Euc2 := fun u =>
    if hex : ∃ j : Fin g, ‖u - c j‖ < (31 / 16 : ℝ) * r then
      let j := Classical.choose hex
      c j + r • h.symm (r⁻¹ • (u - c j))
    else u
  have hfwd_near (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ < (31 / 16 : ℝ) * r) :
      fwd u = c j + r • h (r⁻¹ • (u - c j)) := by
    have hex : ∃ k : Fin g, ‖u - c k‖ < (31 / 16 : ℝ) * r := ⟨j, hu⟩
    simp only [fwd, hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j := by
      by_contra hne; exact (hball_disj hne (Classical.choose_spec hex)).not_gt hu
    rw [hjeq]
  have hinv_near (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ < (31 / 16 : ℝ) * r) :
      inv u = c j + r • h.symm (r⁻¹ • (u - c j)) := by
    have hex : ∃ k : Fin g, ‖u - c k‖ < (31 / 16 : ℝ) * r := ⟨j, hu⟩
    simp only [inv, hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j := by
      by_contra hne; exact (hball_disj hne (Classical.choose_spec hex)).not_gt hu
    rw [hjeq]
  have hfwd_far (u : Euc2) (hu : ∀ j : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c j‖) : fwd u = u := by
    have hn : ¬ ∃ j : Fin g, ‖u - c j‖ < (31 / 16 : ℝ) * r := by rintro ⟨j, hj⟩; exact (hu j).not_gt hj
    simp only [fwd, hn, ↓reduceDIte]
  have hinv_far (u : Euc2) (hu : ∀ j : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c j‖) : inv u = u := by
    have hn : ¬ ∃ j : Fin g, ‖u - c j‖ < (31 / 16 : ℝ) * r := by rintro ⟨j, hj⟩; exact (hu j).not_gt hj
    simp only [inv, hn, ↓reduceDIte]
  have hfwd_eq_local (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ < 2 * r) :
      fwd u = c j + r • h (r⁻¹ • (u - c j)) := by
    by_cases hlt : ‖u - c j‖ < (31 / 16 : ℝ) * r
    · exact hfwd_near j u hlt
    · push Not at hlt
      have hall : ∀ k : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c k‖ := fun k => by
        by_cases hkj : k = j
        · exact hkj ▸ hlt
        · have hsep : 4 * r ≤ ‖c k - c j‖ := punctureCenter_sep hg hkj
          have htri : ‖c k - c j‖ ≤ ‖u - c k‖ + ‖u - c j‖ := by
            have he : c k - c j = (u - c j) - (u - c k) := by abel
            calc ‖c k - c j‖ = ‖(u - c j) - (u - c k)‖ := congrArg norm he
              _ ≤ ‖u - c j‖ + ‖u - c k‖ := norm_sub_le _ _
              _ = ‖u - c k‖ + ‖u - c j‖ := add_comm _ _
          linarith
      rw [hfwd_far u hall, (hh_out _ (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, le_div_iff₀ hr]; linarith)).1,
        smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hinv_eq_local (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ < 2 * r) :
      inv u = c j + r • h.symm (r⁻¹ • (u - c j)) := by
    by_cases hlt : ‖u - c j‖ < (31 / 16 : ℝ) * r
    · exact hinv_near j u hlt
    · push Not at hlt
      have hall : ∀ k : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c k‖ := fun k => by
        by_cases hkj : k = j
        · exact hkj ▸ hlt
        · have hsep : 4 * r ≤ ‖c k - c j‖ := punctureCenter_sep hg hkj
          have htri : ‖c k - c j‖ ≤ ‖u - c k‖ + ‖u - c j‖ := by
            have he : c k - c j = (u - c j) - (u - c k) := by abel
            calc ‖c k - c j‖ = ‖(u - c j) - (u - c k)‖ := congrArg norm he
              _ ≤ ‖u - c j‖ + ‖u - c k‖ := norm_sub_le _ _
              _ = ‖u - c k‖ + ‖u - c j‖ := add_comm _ _
          linarith
      rw [hinv_far u hall, (hh_out _ (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, le_div_iff₀ hr]; linarith)).2,
        smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hLI : LeftInverse inv fwd := fun u => by
    by_cases hex : ∃ j : Fin g, ‖u - c j‖ < (31 / 16 : ℝ) * r
    · obtain ⟨j, hj⟩ := hex
      rw [hfwd_near j u hj]
      have h1 : ‖c j + r • h (r⁻¹ • (u - c j)) - c j‖ < (31 / 16 : ℝ) * r := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        have hlt : ‖r⁻¹ • (u - c j)‖ < 31 / 16 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_lt_iff₀ hr]; linarith
        have := (hball_pres _).mpr hlt; nlinarith
      rw [hinv_near j _ h1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
        h.symm_apply_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    · have hall : ∀ j : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c j‖ := fun j => not_lt.mp fun hlt => hex ⟨j, hlt⟩
      rw [hfwd_far u hall, hinv_far u hall]
  have hRI : RightInverse inv fwd := fun u => by
    by_cases hex : ∃ j : Fin g, ‖u - c j‖ < (31 / 16 : ℝ) * r
    · obtain ⟨j, hj⟩ := hex
      rw [hinv_near j u hj]
      have h1 : ‖c j + r • h.symm (r⁻¹ • (u - c j)) - c j‖ < (31 / 16 : ℝ) * r := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        have hlt : ‖r⁻¹ • (u - c j)‖ < 31 / 16 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_lt_iff₀ hr]; linarith
        have := (hball_pres (h.symm (r⁻¹ • (u - c j)))).mp (by rwa [h.apply_symm_apply]); nlinarith
      rw [hfwd_near j _ h1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
        h.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    · have hall : ∀ j : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c j‖ := fun j => not_lt.mp fun hlt => hex ⟨j, hlt⟩
      rw [hinv_far u hall, hfwd_far u hall]
  have hfwd_cd : ContDiff ℝ ∞ fwd := contDiff_iff_contDiffAt.mpr fun u => by
    by_cases hex : ∃ j : Fin g, ‖u - c j‖ < 2 * r
    · obtain ⟨j, hj⟩ := hex
      have hev : fwd =ᶠ[𝓝 u] fun w => c j + r • h (r⁻¹ • (w - c j)) :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hj)
          (fun w hw => hfwd_eq_local j w hw)
      exact (contDiff_const.add ((hh_cd.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).const_smul r)).contDiffAt.congr_of_eventuallyEq hev
    · have hall : ∀ j : Fin g, 2 * r ≤ ‖u - c j‖ := fun j => not_lt.mp fun hlt => hex ⟨j, hlt⟩
      let U : Set Euc2 := ⋂ j : Fin g, {w : Euc2 | (31 / 16 : ℝ) * r < ‖w - c j‖}
      have hUo : IsOpen U := isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have huU : u ∈ U := mem_iInter.mpr fun j => show (31 / 16 : ℝ) * r < ‖u - c j‖ by linarith [hall j, hr]
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds huU) fun w hw => hfwd_far w fun j => (mem_iInter.mp hw j).le)
  have hinv_cd : ContDiff ℝ ∞ inv := contDiff_iff_contDiffAt.mpr fun u => by
    by_cases hex : ∃ j : Fin g, ‖u - c j‖ < 2 * r
    · obtain ⟨j, hj⟩ := hex
      have hev : inv =ᶠ[𝓝 u] fun w => c j + r • h.symm (r⁻¹ • (w - c j)) :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hj)
          (fun w hw => hinv_eq_local j w hw)
      exact (contDiff_const.add ((hhi_cd.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).const_smul r)).contDiffAt.congr_of_eventuallyEq hev
    · have hall : ∀ j : Fin g, 2 * r ≤ ‖u - c j‖ := fun j => not_lt.mp fun hlt => hex ⟨j, hlt⟩
      let U : Set Euc2 := ⋂ j : Fin g, {w : Euc2 | (31 / 16 : ℝ) * r < ‖w - c j‖}
      have hUo : IsOpen U := isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have huU : u ∈ U := mem_iInter.mpr fun j => show (31 / 16 : ℝ) * r < ‖u - c j‖ by linarith [hall j, hr]
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds huU) fun w hw => hinv_far w fun j => (mem_iInter.mp hw j).le)
  let H_s : Euc2 ≃ₜ Euc2 :=
    { toFun := fwd, invFun := inv, left_inv := hLI, right_inv := hRI,
      continuous_toFun := hfwd_cd.continuous, continuous_invFun := hinv_cd.continuous }
  have hhalf : ∀ u : Euc2, 1 / 2 ≤ ‖u‖ → H_s u = u ∧ H_s.symm u = u := fun u hu => by
    have hall : ∀ j : Fin g, (31 / 16 : ℝ) * r ≤ ‖u - c j‖ := fun j => by
      have hc := punctureCenter_norm_add_radius_lt_quarter hg j
      have hr16 : r ≤ 1 / 16 := by
        dsimp [r, punctureRadius]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg
        linarith
      have htri : ‖u‖ ≤ ‖u - c j‖ + ‖c j‖ := by
        have he : u = (u - c j) + c j := by abel
        calc ‖u‖ = ‖(u - c j) + c j‖ := congrArg norm he
          _ ≤ ‖u - c j‖ + ‖c j‖ := norm_add_le _ _
      linarith
    exact ⟨hfwd_far u hall, hinv_far u hall⟩
  have hcl : H_s '' ClosedD2 = ClosedD2 := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hv ⊢
      by_contra! hgt
      have h1 := (hhalf (H_s v) (by linarith)).2
      rw [H_s.symm_apply_apply] at h1; rw [h1] at hv; linarith
    · intro hu; refine ⟨H_s.symm u, ?_, H_s.apply_symm_apply u⟩
      rw [mem_closedBall_zero_iff] at hu ⊢
      by_contra! hgt
      have h1 := (hhalf (H_s.symm u) (by linarith)).1
      rw [H_s.apply_symm_apply] at h1; rw [← h1] at hgt; linarith
  have hop : H_s '' OpenD2 = OpenD2 := by
    have hi := H_s.image_interior ClosedD2
    rw [hcl, interior_closedBall _ (by norm_num)] at hi
    simpa [interior_closedBall] using hi
  refine ⟨H_s, hfwd_cd, hinv_cd, fun u hu => ⟨hfwd_far u hu, hinv_far u hu⟩, hhalf, ?_, ?_, hcl, hop⟩
  · intro j u hu
    have hlt : ‖u - c j‖ < (31 / 16 : ℝ) * r := by linarith
    have h1 : ‖r⁻¹ • (u - c j)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_le_one hr]; exact hu
    refine ⟨?_, ?_⟩
    · change fwd u = u
      rw [hfwd_near j u hlt, (hh_in _ h1).1, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    · change inv u = u
      rw [hinv_near j u hlt, (hh_in _ h1).2, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  · intro j u hu
    have hlt : ‖u - c j‖ < (31 / 16 : ℝ) * r := by linarith
    change ‖fwd u - c j‖ ≤ r + ε_buf
    rw [hfwd_near j u hlt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 : ‖r⁻¹ • (u - c j)‖ ≤ 15 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_le_iff₀ hr]; linarith
    have h2 := hh_shrink _ h1
    have hr_mul : r * (1 + ε_buf / r) = r + ε_buf := by field_simp [hr.ne']
    nlinarith

end PunctureShrink

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_punctureShrink_reparam
