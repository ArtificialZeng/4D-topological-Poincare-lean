import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B2_Round1StepDFinWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NarrowWhitneyFraming4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyPostcomp4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step E.1 — Module 05A: Simultaneous Outer-Annulus Pull-In (`Sub24_05A_OuterAnnulusPullIn4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05A_OuterAnnulusPullIn4D`)

Eliminates ALL outer-annulus (`1/2 ≤ ‖u‖`) hits of the Step-D `FinWhitney` family `SD.W i` with
every `M_0 α` and every `C0.C_par c` in ONE SINGLE global smooth ambient diffeomorphism `Ψ_all`
glued from pairwise-disjoint radial annulus pull-in diffeomorphisms supported inside the framings of
`M_A0 k` and `C0.C_par c` (`M_B0 k` outer collars already lie inside `exactNeckAndSlab ⊆ s24cStage1Obs`!):

1. **Radial Annulus Pull-In (`sub24_exists_annulusRadialPullIn4D`)**:
   Iterates a compactly supported radial contraction `G_ε(u, w) = ((1 - ε * b(‖u‖²) * χ(‖w‖²)) • u, w)`
   via `SmoothEucDiffeo.iterate4D_v5`, pulling `{‖u‖ ≤ r_max}` on `{w = 0}` strictly inside `{‖u‖ < 1/2}`
   while fixing `{‖u‖ ≤ r_lo} ∪ {r_hi ≤ ‖u‖} ∪ {ρ_n ≤ ‖w‖}` pointwise.
2. **Simultaneous Disjoint-Support Gluing (`sub24_glue_disjoint_smoothDiffeo4D`)**:
   Glues per-cap pull-ins `{Ψ_d}` supported in pairwise-disjoint locally finite open sets `{U_d}`
   (`U_d ⊆ Set.range (capD d).framing`) into ONE global `Ψ_all : SmoothDiffeo4D M`. Because every
   point of `M` moves by AT MOST ONE cap framing (`sub24_r1PreSlab2 = R_W / 144`), the shell budget
   never compounds: `(2/5) * R_W → (2/5 + 31/4320) * R_W < (9/20) * R_W`, automatically yielding
   `HasControlDiameter r (extra05_r1SlabClearRadius η_fill)`!
3. **Parametric in `K_par ⊆ s24cParTorusShellUnion Qv`**:
   Works verbatim both for V2 (`K_par = s24cParTorusShellUnion Qv`) and V3 (`K_par = ∅`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

/-! ## Section 1: Compactly Supported 4D Radial Annulus Pull-In Diffeomorphism -/

section AnnulusRadialPullIn4D

private lemma sub24_contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma sub24_hasFDerivAt_norm_sq_euc2 (u : Euc 2) :
    HasFDerivAt (fun v : Euc 2 => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [real_inner_comm u w]
  ring

private lemma sub24_bijective_euc4_of_upper_tri {L : Euc4 →L[ℝ] Euc4}
    (h2 : ∀ h : Euc4, euc4SndCLM (L h) = euc4SndCLM h)
    (h1 : Function.Bijective (fun u : Euc 2 => euc4FstCLM (L (euc2ProdToEuc4 (u, 0))))) :
    Function.Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hs0 : euc4SndCLM h = 0 := by rw [← h2 h, hh, map_zero]
    have hsplit : h = euc2ProdToEuc4 (euc4FstCLM h, 0) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (euc4FstCLM h, 0)
      rw [hs0]
    have hf0 : euc4FstCLM h = 0 := h1.1 (by
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      change euc4FstCLM (L (euc2ProdToEuc4 (euc4FstCLM h, 0))) =
        euc4FstCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [← hsplit, hh, h00, map_zero, map_zero, map_zero])
    rw [hsplit, hf0]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 800000 in
/-- **Iterated 4D Radial Annulus Pull-In (`sub24_exists_annulusRadialPullIn4D`)**:
Given `0 < r_lo < r_in < 1/2 ≤ r_max < r_hi` and `0 < ρ_n`, constructs `Ξ : SmoothEucDiffeo 4`
and its `{w = 0}` base slice `g : SmoothEucDiffeo 2` fixing `euc4SndCLM` identically, supported
inside `{r_lo < ‖u‖ < r_hi} × ball 0 ρ_n`, never increasing `‖u‖`, and pulling ALL `‖u‖ ≤ r_max`
on `{w = 0}` strictly into `{‖g u‖ < 1/2}`. -/
theorem sub24_exists_annulusRadialPullIn4D
    {r_lo r_in r_max r_hi ρ_n : ℝ}
    (hrlo0 : 0 < r_lo) (hrlo_lt : r_lo < r_in) (hrin_lt : r_in < 1 / 2)
    (hrmax_ge : 1 / 2 ≤ r_max) (hrmax_lt : r_max < r_hi) (hρn : 0 < ρ_n) :
    ∃ (Ξ : SmoothEucDiffeo 4) (g : SmoothEucDiffeo 2),
      (∀ z : Euc4, euc4SndCLM (Ξ.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, ‖euc4FstCLM z‖ ≤ r_lo ∨ r_hi ≤ ‖euc4FstCLM z‖ ∨ ρ_n ≤ ‖euc4SndCLM z‖ →
        Ξ.toEquiv z = z) ∧
      (∀ u : Euc 2, Ξ.toEquiv (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (g.toEquiv u, 0)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r_lo ∨ r_hi ≤ ‖u‖ → g.toEquiv u = u) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r_max → ‖g.toEquiv u‖ < 1 / 2) ∧
      (∀ u : Euc 2, ‖g.toEquiv u‖ ≤ ‖u‖) := by
  classical
  have hden_lo : 0 < r_in ^ 2 - r_lo ^ 2 := by nlinarith
  have hden_hi : 0 < r_hi ^ 2 - r_max ^ 2 := by nlinarith
  have hden_n : 0 < ρ_n ^ 2 := sq_pos_of_pos hρn
  let b (s : ℝ) : ℝ :=
    Real.smoothTransition ((s - r_lo ^ 2) / (r_in ^ 2 - r_lo ^ 2)) *
    Real.smoothTransition ((r_hi ^ 2 - s) / (r_hi ^ 2 - r_max ^ 2))
  let χ (t : ℝ) : ℝ := Real.smoothTransition ((ρ_n ^ 2 - t) / ρ_n ^ 2)
  have hb_cd : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hb_bounds (s : ℝ) : 0 ≤ b s ∧ b s ≤ 1 := by
    have h1 := Real.smoothTransition.nonneg ((s - r_lo ^ 2) / (r_in ^ 2 - r_lo ^ 2))
    have h2 := Real.smoothTransition.le_one ((s - r_lo ^ 2) / (r_in ^ 2 - r_lo ^ 2))
    have h3 := Real.smoothTransition.nonneg ((r_hi ^ 2 - s) / (r_hi ^ 2 - r_max ^ 2))
    have h4 := Real.smoothTransition.le_one ((r_hi ^ 2 - s) / (r_hi ^ 2 - r_max ^ 2))
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  have hχ_bounds (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_zero_pt : χ 0 = 1 := by
    dsimp only [χ]
    apply Real.smoothTransition.one_of_one_le
    rw [sub_zero, div_self hden_n.ne']
  have hχ_out {t : ℝ} (ht : ρ_n ^ 2 ≤ t) : χ t = 0 := by
    dsimp only [χ]
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_n.le
  have hb_one {s : ℝ} (hs1 : r_in ^ 2 ≤ s) (hs2 : s ≤ r_max ^ 2) : b s = 1 := by
    dsimp only [b]
    have h1 : Real.smoothTransition ((s - r_lo ^ 2) / (r_in ^ 2 - r_lo ^ 2)) = 1 := by
      apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hden_lo]; linarith
    have h2 : Real.smoothTransition ((r_hi ^ 2 - s) / (r_hi ^ 2 - r_max ^ 2)) = 1 := by
      apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hden_hi]; linarith
    rw [h1, h2, mul_one]
  have hb_zero_lo {s : ℝ} (hs : s ≤ r_lo ^ 2) : b s = 0 := by
    dsimp only [b]
    have h1 : Real.smoothTransition ((s - r_lo ^ 2) / (r_in ^ 2 - r_lo ^ 2)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_lo.le
    rw [h1, zero_mul]
  have hb_zero_hi {s : ℝ} (hs : r_hi ^ 2 ≤ s) : b s = 0 := by
    dsimp only [b]
    have h2 : Real.smoothTransition ((r_hi ^ 2 - s) / (r_hi ^ 2 - r_max ^ 2)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_hi.le
    rw [h2, mul_zero]
  -- Uniform bound `M_d ≥ 0` on `|2 * s * deriv b s|` for all `s ≥ 0`:
  have hderiv_cont : Continuous (fun s : ℝ => 2 * s * deriv b s) :=
    (continuous_const.mul continuous_id).mul (hb_cd.continuous_deriv (by simp))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r_hi ^ 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let M_d : ℝ := max 1 M₀
  have hMd_pos : 0 < M_d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMd_bound (s : ℝ) (hs0 : 0 ≤ s) : |2 * s * deriv b s| ≤ M_d := by
    by_cases hs : s ≤ r_hi ^ 2
    · have h1 := hM₀ s ⟨hs0, hs⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right _ _)
    · push Not at hs
      have hev : b =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
        exact hb_zero_hi (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const, mul_zero, abs_zero]
      exact hMd_pos.le
  let ε : ℝ := 1 / (4 * (M_d + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε_Md : ε * M_d ≤ 1 / 4 := by
    dsimp only [ε]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Single-step radial pull-in `Gfun : Euc4 → Euc4`:
  let Gfun (z : Euc4) : Euc4 :=
    euc2ProdToEuc4
      ((1 - ε * χ (‖euc4SndCLM z‖ ^ 2) * b (‖euc4FstCLM z‖ ^ 2)) • euc4FstCLM z,
       euc4SndCLM z)
  have hG_cd : ContDiff ℝ ∞ Gfun := by
    have hχz : ContDiff ℝ ∞ (fun z : Euc4 => χ (‖euc4SndCLM z‖ ^ 2)) :=
      hχ_cd.comp (sub24_contDiff_norm_sq_euc2.comp euc4SndCLM.contDiff)
    have hbz : ContDiff ℝ ∞ (fun z : Euc4 => b (‖euc4FstCLM z‖ ^ 2)) :=
      hb_cd.comp (sub24_contDiff_norm_sq_euc2.comp euc4FstCLM.contDiff)
    have hsc : ContDiff ℝ ∞ (fun z : Euc4 =>
        1 - ε * χ (‖euc4SndCLM z‖ ^ 2) * b (‖euc4FstCLM z‖ ^ 2)) :=
      contDiff_const.sub ((contDiff_const.mul hχz).mul hbz)
    exact euc2ProdToEuc4CLM.contDiff.comp ((hsc.smul euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hG_snd (z : Euc4) : euc4SndCLM (Gfun z) = euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_fst (z : Euc4) :
      euc4FstCLM (Gfun z) =
        (1 - ε * χ (‖euc4SndCLM z‖ ^ 2) * b (‖euc4FstCLM z‖ ^ 2)) • euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Radial profile `h_c r = r * (1 - c * b (r^2))` is strictly increasing for all `c ∈ [0, ε]`:
  have hRadial_mono {c : ℝ} (hc0 : 0 ≤ c) (hcε : c ≤ ε) :
      StrictMono (fun r : ℝ => r * (1 - c * b (r ^ 2))) := by
    apply strictMono_of_deriv_pos
    intro r
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hb_at : HasDerivAt (fun x : ℝ => b (x ^ 2)) (deriv b (r ^ 2) * (2 * r)) r := by
      have h1 := ((hb_cd.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r hsq
      exact h1
    have hmul : HasDerivAt (fun x : ℝ => x * (1 - c * b (x ^ 2)))
        (1 * (1 - c * b (r ^ 2)) + r * (0 - c * (deriv b (r ^ 2) * (2 * r)))) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_const r 1).sub (hb_at.const_mul c))
    rw [hmul.deriv]
    have hterm : |2 * (r ^ 2) * deriv b (r ^ 2)| ≤ M_d := hMd_bound (r ^ 2) (sq_nonneg r)
    have hpos_d : c * (2 * r ^ 2 * deriv b (r ^ 2)) ≤ c * M_d := by
      have h1 := (abs_le.mp hterm).2; nlinarith
    have hcb : c * b (r ^ 2) ≤ 1 / 4 := by
      have h1 : c * b (r ^ 2) ≤ ε * 1 := mul_le_mul hcε (hb_bounds _).2 (hb_bounds _).1 hε_pos.le
      linarith
    have hcM : c * M_d ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hcε hMd_pos.le).trans hε_Md
    linarith
  -- Global bijectivity of `Gfun`:
  have hG_bij : Function.Bijective Gfun := by
    constructor
    · intro z₁ z₂ hEq
      have hs : euc4SndCLM z₁ = euc4SndCLM z₂ := by
        rw [← hG_snd z₁, hEq, hG_snd z₂]
      let c : ℝ := ε * χ (‖euc4SndCLM z₁‖ ^ 2)
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds _).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds _).2
      have hf : (1 - c * b (‖euc4FstCLM z₁‖ ^ 2)) • euc4FstCLM z₁ =
          (1 - c * b (‖euc4FstCLM z₂‖ ^ 2)) • euc4FstCLM z₂ := by
        have h1 := congrArg euc4FstCLM hEq
        rw [hG_fst z₁, hG_fst z₂, ← hs] at h1
        exact h1
      have hpos1 : 0 < 1 - c * b (‖euc4FstCLM z₁‖ ^ 2) := by
        have : c * b (‖euc4FstCLM z₁‖ ^ 2) ≤ 1 / 4 :=
          (mul_le_mul hcε (hb_bounds _).2 (hb_bounds _).1 hε_pos.le).trans (by linarith)
        linarith
      have hpos2 : 0 < 1 - c * b (‖euc4FstCLM z₂‖ ^ 2) := by
        have : c * b (‖euc4FstCLM z₂‖ ^ 2) ≤ 1 / 4 :=
          (mul_le_mul hcε (hb_bounds _).2 (hb_bounds _).1 hε_pos.le).trans (by linarith)
        linarith
      have hnorm : ‖euc4FstCLM z₁‖ * (1 - c * b (‖euc4FstCLM z₁‖ ^ 2)) =
          ‖euc4FstCLM z₂‖ * (1 - c * b (‖euc4FstCLM z₂‖ ^ 2)) := by
        have := congrArg norm hf
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le] at this
        linarith
      have hneq : ‖euc4FstCLM z₁‖ = ‖euc4FstCLM z₂‖ := (hRadial_mono hc0 hcε).injective hnorm
      rw [hneq] at hf
      have hu : euc4FstCLM z₁ = euc4FstCLM z₂ := smul_right_injective (Euc 2) hpos2.ne' hf
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) =
        euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
      rw [hu, hs]
    · intro w
      let y := euc4FstCLM w
      let v := euc4SndCLM w
      let c : ℝ := ε * χ (‖v‖ ^ 2)
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds _).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds _).2
      let h (r : ℝ) : ℝ := r * (1 - c * b (r ^ 2))
      have hh_cont : Continuous h :=
        continuous_id.mul (continuous_const.sub (continuous_const.mul
          (hb_cd.continuous.comp (continuous_pow 2))))
      let R : ℝ := max ‖y‖ r_hi
      have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg y) (le_max_left _ _)
      have h0 : h 0 = 0 := by simp [h]
      have hR_eq : h R = R := by
        dsimp only [h]
        have hRsq : r_hi ^ 2 ≤ R ^ 2 := by nlinarith [le_max_right ‖y‖ r_hi]
        rw [hb_zero_hi hRsq, mul_zero, sub_zero, mul_one]
      have hmem : ‖y‖ ∈ Set.Icc (h 0) (h R) := by
        rw [h0, hR_eq]; exact ⟨norm_nonneg y, le_max_left _ _⟩
      obtain ⟨r, ⟨hr0, _⟩, hhr⟩ := intermediate_value_Icc hR_nonneg hh_cont.continuousOn hmem
      have hfac_pos : 0 < 1 - c * b (r ^ 2) := by
        have : c * b (r ^ 2) ≤ 1 / 4 :=
          (mul_le_mul hcε (hb_bounds _).2 (hb_bounds _).1 hε_pos.le).trans (by linarith)
        linarith
      let u : Euc 2 := (1 - c * b (r ^ 2))⁻¹ • y
      have hu_norm : ‖u‖ = r := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac_pos.le), inv_mul_eq_div,
          div_eq_iff hfac_pos.ne']
        exact hhr.symm
      refine ⟨euc2ProdToEuc4 (u, v), ?_⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      change Gfun (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (y, v)
      dsimp only [Gfun]
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, hu_norm]
      congr 1
      refine Prod.ext ?_ rfl
      dsimp only [u, c]
      rw [smul_smul, mul_inv_cancel₀ hfac_pos.ne', one_smul]
  -- Global bijectivity of `fderiv ℝ Gfun z`:
  have hG_fderiv_bij (z : Euc4) : Function.Bijective (fderiv ℝ Gfun z) := by
    apply sub24_bijective_euc4_of_upper_tri
    · intro h
      have hcomp : euc4SndCLM ∘ Gfun = euc4SndCLM := funext hG_snd
      have hfd := (euc4SndCLM.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      rw [hcomp, euc4SndCLM.fderiv] at hfd
      have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) hfd.symm
      simpa using this
    · let u := euc4FstCLM z
      let v := euc4SndCLM z
      let c : ℝ := ε * χ (‖v‖ ^ 2)
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds _).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds _).2
      let slice : Euc 2 → Euc 2 := fun y => (1 - c * b (‖y‖ ^ 2)) • y
      let inc : Euc 2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (Euc 2)) 0)
      have hinc_apply (w : Euc 2) : inc w = euc2ProdToEuc4 (w, 0) := rfl
      have hcomp_slice : (fun y : Euc 2 => euc4FstCLM (Gfun (euc2ProdToEuc4 (y, v)))) = slice := by
        funext y
        rw [hG_fst]
        have hf : euc4FstCLM (euc2ProdToEuc4 (y, v)) = y := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, v))).1 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (y, v)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs]
      have haff : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (y, v)) inc u := by
        have hEq : (fun y : Euc 2 => euc2ProdToEuc4 (y, v)) =
            fun y => euc2ProdToEuc4 (0, v) + inc y := by
          funext y
          rw [hinc_apply]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hEq]
        exact inc.hasFDerivAt.const_add _
      have hz_eq : euc2ProdToEuc4 (u, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hfd_slice : fderiv ℝ slice u = euc4FstCLM.comp ((fderiv ℝ Gfun z).comp inc) := by
        rw [← hcomp_slice]
        have h1 : HasFDerivAt Gfun (fderiv ℝ Gfun z) (euc2ProdToEuc4 (u, v)) := by
          rw [hz_eq]; exact (hG_cd.differentiable (by simp) z).hasFDerivAt
        exact (euc4FstCLM.hasFDerivAt.comp u (h1.comp u haff)).fderiv
      have hb_fderiv : HasFDerivAt (fun y : Euc 2 => 1 - c * b (‖y‖ ^ 2))
          ((-(c * deriv b (‖u‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ u)) u := by
        have hb1 : HasFDerivAt (b ∘ fun y : Euc 2 => ‖y‖ ^ 2)
            (deriv b (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u :=
          ((hb_cd.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt).comp_hasFDerivAt u
            (sub24_hasFDerivAt_norm_sq_euc2 u)
        have h2 := (hasFDerivAt_const (1 : ℝ) u).sub (hb1.const_mul c)
        refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        simp [smul_eq_mul, mul_assoc]
      have hslice_fd : HasFDerivAt slice
          ((1 - c * b (‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc 2) +
            ((-(c * deriv b (‖u‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ u)).smulRight u) u :=
        hb_fderiv.smul (hasFDerivAt_id u)
      have hslice_inj : Injective (fderiv ℝ slice u) := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        rw [hslice_fd.fderiv] at hw
        have hval : (1 - c * b (‖u‖ ^ 2)) • w + (-(c * deriv b (‖u‖ ^ 2)) * (2 * ⟪u, w⟫)) • u = 0 := by
          simpa [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_assoc] using hw
        have hinner : ⟪(1 - c * b (‖u‖ ^ 2)) • w +
            (-(c * deriv b (‖u‖ ^ 2)) * (2 * ⟪u, w⟫)) • u, w⟫ = 0 := by
          rw [hval, inner_zero_left]
        rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq] at hinner
        simp only [conj_trivial] at hinner
        have hcs : ⟪u, w⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
          have h1 := abs_real_inner_le_norm u w
          have h2 : |⟪u, w⟫| ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
            nlinarith [abs_nonneg ⟪u, w⟫, mul_nonneg (norm_nonneg u) (norm_nonneg w)]
          rw [sq_abs, mul_pow] at h2
          exact h2
        have hMd' : |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| ≤ M_d := hMd_bound (‖u‖ ^ 2) (sq_nonneg _)
        have hbound : -(c * M_d * ‖w‖ ^ 2) ≤ -(c * deriv b (‖u‖ ^ 2)) * (2 * ⟪u, w⟫) * ⟪u, w⟫ := by
          have h1 : -(c * deriv b (‖u‖ ^ 2)) * (2 * ⟪u, w⟫) * ⟪u, w⟫ =
              -(c * (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2) := by ring
          rw [h1]
          have h2 : c * (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2 ≤
              c * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) := by
            have ha := le_abs_self (2 * deriv b (‖u‖ ^ 2))
            have h3 : (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2 ≤
                |2 * deriv b (‖u‖ ^ 2)| * ⟪u, w⟫ ^ 2 := by nlinarith [sq_nonneg ⟪u, w⟫]
            have h4 : |2 * deriv b (‖u‖ ^ 2)| * ⟪u, w⟫ ^ 2 ≤
                |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
            nlinarith
          have h3 : |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2 = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by
            calc |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2
                = |2 * deriv b (‖u‖ ^ 2)| * |‖u‖ ^ 2| := by rw [abs_of_nonneg (sq_nonneg ‖u‖)]
              _ = |(2 * deriv b (‖u‖ ^ 2)) * ‖u‖ ^ 2| := (abs_mul _ _).symm
              _ = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by congr 1; ring
          have h4 : c * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) =
              c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 := by rw [← h3]; ring
          rw [h4] at h2
          have h5 : c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 ≤ c * M_d * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMd' hc0) (sq_nonneg _)
          linarith
        have hcM : c * M_d ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hcε hMd_pos.le).trans hε_Md
        have hcb : c * b (‖u‖ ^ 2) ≤ 1 / 4 :=
          (mul_le_mul hcε (hb_bounds _).2 (hb_bounds _).1 hε_pos.le).trans (by linarith)
        have hw0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have hbij_slice : Function.Bijective (fderiv ℝ slice u) :=
        ⟨hslice_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hslice_inj⟩
      rw [hfd_slice] at hbij_slice
      exact hbij_slice
  -- Promote `Gfun` to `G : SmoothEucDiffeo 4`:
  let eG : Euc4 ≃ Euc4 := Equiv.ofBijective Gfun hG_bij
  have heG_inv_cd : ContDiff ℝ ∞ eG.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := eG.symm y
    have hxy : Gfun x = y := eG.apply_symm_apply y
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Gfun x)
      (LinearMap.ker_eq_bot.mpr (hG_fderiv_bij x).1)
      (LinearMap.range_eq_top.mpr (hG_fderiv_bij x).2)
    have hsf : HasStrictFDerivAt Gfun (eL : Euc4 →L[ℝ] Euc4) x :=
      hG_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph Gfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Gfun x) :=
      hG_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eG.symm =ᶠ[𝓝 (Gfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)]
        with z hz
      exact eG.injective ((eG.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← hxy]
    exact hloc_cd.congr_of_eventuallyEq hloc_ev
  let G : SmoothEucDiffeo 4 := ⟨eG, hG_cd, heG_inv_cd⟩
  -- Pick `n : ℕ` so that `(1 - ε) ^ n * r_max < 1 / 2`:
  have hrmax_pos : 0 < r_max := by linarith
  have h1mε_lt : 1 - ε < 1 := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hrmax_pos) h1mε_lt
  have hpow_lt : (1 - ε) ^ n * r_max < 1 / 2 := (lt_div_iff₀ hrmax_pos).mp hn
  -- Inductive properties of `G.iterate4D_v5 m`:
  have hIter_snd : ∀ m z, euc4SndCLM ((G.iterate4D_v5 m).toEquiv z) = euc4SndCLM z := by
    intro m; induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, ih]; exact hG_snd z
  have hIter_supp : ∀ m z,
      ‖euc4FstCLM z‖ ≤ r_lo ∨ r_hi ≤ ‖euc4FstCLM z‖ ∨ ρ_n ≤ ‖euc4SndCLM z‖ →
        (G.iterate4D_v5 m).toEquiv z = z := by
    have hstep : ∀ z,
        ‖euc4FstCLM z‖ ≤ r_lo ∨ r_hi ≤ ‖euc4FstCLM z‖ ∨ ρ_n ≤ ‖euc4SndCLM z‖ →
          G.toEquiv z = z := by
      intro z hz
      change Gfun z = z
      dsimp only [Gfun]
      rcases hz with hlo | hhi | hn_out
      · have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ r_lo ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z)]
        rw [hb_zero_lo hsq, mul_zero, sub_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · have hsq : r_hi ^ 2 ≤ ‖euc4FstCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z)]
        rw [hb_zero_hi hsq, mul_zero, sub_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · have hsq : ρ_n ^ 2 ≤ ‖euc4SndCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
        rw [hχ_out hsq, mul_zero, zero_mul, sub_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
    intro m; induction m with
    | zero => intro z _; rfl
    | succ m ih =>
      intro z hz; rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, hstep z hz, ih z hz]
  have hStep_norm_le : ∀ z, ‖euc4FstCLM (G.toEquiv z)‖ ≤ ‖euc4FstCLM z‖ := by
    intro z
    change ‖euc4FstCLM (Gfun z)‖ ≤ _
    rw [hG_fst, norm_smul]
    have hcb0 : 0 ≤ ε * χ (‖euc4SndCLM z‖ ^ 2) * b (‖euc4FstCLM z‖ ^ 2) :=
      mul_nonneg (mul_nonneg hε_pos.le (hχ_bounds _).1) (hb_bounds _).1
    have hcb1 : ε * χ (‖euc4SndCLM z‖ ^ 2) * b (‖euc4FstCLM z‖ ^ 2) ≤ 1 / 4 := by
      have h1 : ε * χ (‖euc4SndCLM z‖ ^ 2) ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds _).2
      have h2 : ε * χ (‖euc4SndCLM z‖ ^ 2) * b (‖euc4FstCLM z‖ ^ 2) ≤ ε * 1 :=
        mul_le_mul h1 (hb_bounds _).2 (hb_bounds _).1 hε_pos.le
      linarith
    rw [Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (euc4FstCLM z)]
  have hIter_norm_le : ∀ m z, ‖euc4FstCLM ((G.iterate4D_v5 m).toEquiv z)‖ ≤ ‖euc4FstCLM z‖ := by
    intro m; induction m with
    | zero => intro z; exact le_rfl
    | succ m ih =>
      intro z; rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
      exact (ih (G.toEquiv z)).trans (hStep_norm_le z)
  have hIter_pull : ∀ m (u : Euc 2), ‖u‖ ≤ r_max →
      ‖euc4FstCLM ((G.iterate4D_v5 m).toEquiv (euc2ProdToEuc4 (u, 0)))‖ ≤
        max r_in ((1 - ε) ^ m * r_max) := by
    intro m; induction m with
    | zero =>
      intro u hu
      change ‖euc4FstCLM (euc2ProdToEuc4 (u, 0))‖ ≤ _
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, pow_zero, one_mul]
      exact hu.trans (le_max_right _ _)
    | succ m ih =>
      intro u hu
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
      have hG0 : G.toEquiv (euc2ProdToEuc4 (u, 0)) =
          euc2ProdToEuc4 ((1 - ε * b (‖u‖ ^ 2)) • u, 0) := by
        change Gfun (euc2ProdToEuc4 (u, 0)) = _
        dsimp only [Gfun]
        have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs, norm_zero, zero_pow (by norm_num), hχ_zero_pt, mul_one]
      rw [hG0]
      let u' : Euc 2 := (1 - ε * b (‖u‖ ^ 2)) • u
      by_cases hu_in : ‖u‖ < r_in
      · have h1 := hIter_norm_le m (euc2ProdToEuc4 (u', 0))
        have hf' : euc4FstCLM (euc2ProdToEuc4 (u', (0 : Euc 2))) = u' := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', 0))).1 = u'
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf'] at h1
        have hu'_le : ‖u'‖ ≤ ‖u‖ := by
          have := hStep_norm_le (euc2ProdToEuc4 (u, 0))
          rw [hG0, hf'] at this
          have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rwa [hf] at this
        exact (h1.trans (hu'_le.trans hu_in.le)).trans (le_max_left _ _)
      · push Not at hu_in
        have hb1 : b (‖u‖ ^ 2) = 1 :=
          hb_one (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg u])
        have hu'_eq : u' = (1 - ε) • u := by dsimp only [u']; rw [hb1, mul_one]
        have hu'_norm : ‖u'‖ ≤ (1 - ε) * r_max := by
          rw [hu'_eq, norm_smul, Real.norm_of_nonneg h1mε_pos.le]
          exact mul_le_mul_of_nonneg_left hu h1mε_pos.le
        have hu'_le_max : ‖u'‖ ≤ r_max := hu'_norm.trans (by nlinarith)
        -- Strong step using IH on `m` with explicit scaling bound:
        have hstep_ih : ∀ k (w : Euc 2) (t : ℝ), 0 ≤ t → t ≤ r_max → ‖w‖ ≤ t →
            ‖euc4FstCLM ((G.iterate4D_v5 k).toEquiv (euc2ProdToEuc4 (w, 0)))‖ ≤
              max r_in ((1 - ε) ^ k * t) := by
          intro k; induction k with
          | zero =>
            intro w t _ _ hwt
            have hf : euc4FstCLM (euc2ProdToEuc4 (w, (0 : Euc 2))) = w := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).1 = w
              rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            change ‖euc4FstCLM (euc2ProdToEuc4 (w, 0))‖ ≤ _
            rw [hf, pow_zero, one_mul]
            exact hwt.trans (le_max_right _ _)
          | succ k ihk =>
            intro w t ht0 ht_le hwt
            rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
            have hGw : G.toEquiv (euc2ProdToEuc4 (w, 0)) =
                euc2ProdToEuc4 ((1 - ε * b (‖w‖ ^ 2)) • w, 0) := by
              change Gfun (euc2ProdToEuc4 (w, 0)) = _
              dsimp only [Gfun]
              have hf : euc4FstCLM (euc2ProdToEuc4 (w, (0 : Euc 2))) = w := by
                change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).1 = w
                rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              have hs : euc4SndCLM (euc2ProdToEuc4 (w, (0 : Euc 2))) = 0 := by
                change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).2 = 0
                rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hf, hs, norm_zero, zero_pow (by norm_num), hχ_zero_pt, mul_one]
            rw [hGw]
            by_cases hw_in : ‖w‖ < r_in
            · have h1 := hIter_norm_le k (euc2ProdToEuc4 ((1 - ε * b (‖w‖ ^ 2)) • w, 0))
              have hf' : euc4FstCLM (euc2ProdToEuc4 ((1 - ε * b (‖w‖ ^ 2)) • w, (0 : Euc 2))) =
                  (1 - ε * b (‖w‖ ^ 2)) • w := by
                change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hf'] at h1
              have h2 := hStep_norm_le (euc2ProdToEuc4 (w, 0))
              rw [hGw, hf'] at h2
              have hf : euc4FstCLM (euc2ProdToEuc4 (w, (0 : Euc 2))) = w := by
                change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).1 = w
                rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hf] at h2
              exact (h1.trans (h2.trans hw_in.le)).trans (le_max_left _ _)
            · push Not at hw_in
              have hbw : b (‖w‖ ^ 2) = 1 :=
                hb_one (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg w, hwt.trans ht_le])
              rw [hbw, mul_one]
              have hres := ihk ((1 - ε) • w) ((1 - ε) * t) (mul_nonneg h1mε_pos.le ht0)
                (by nlinarith) (by rw [norm_smul, Real.norm_of_nonneg h1mε_pos.le]; nlinarith)
              simpa [pow_succ, mul_assoc] using hres
        have hfin := hstep_ih m u' ((1 - ε) * r_max) (mul_nonneg h1mε_pos.le hrmax_pos.le)
          (by nlinarith) hu'_norm
        have hpow_eq : (1 - ε) ^ m * ((1 - ε) * r_max) = (1 - ε) ^ (m + 1) * r_max := by
          rw [pow_succ]; ring
        rwa [hpow_eq] at hfin
  let Ξ : SmoothEucDiffeo 4 := G.iterate4D_v5 n
  have hΞ_snd : ∀ z, euc4SndCLM (Ξ.toEquiv z) = euc4SndCLM z := hIter_snd n
  have hΞ_symm_snd : ∀ z, euc4SndCLM (Ξ.toEquiv.symm z) = euc4SndCLM z := fun z => by
    have := hΞ_snd (Ξ.toEquiv.symm z)
    rw [Ξ.toEquiv.apply_symm_apply] at this
    exact this.symm
  let g_fwd (u : Euc 2) : Euc 2 := euc4FstCLM (Ξ.toEquiv (euc2ProdToEuc4 (u, 0)))
  let g_bwd (u : Euc 2) : Euc 2 := euc4FstCLM (Ξ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))
  have hΞ_zero (u : Euc 2) : Ξ.toEquiv (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (g_fwd u, 0) := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ξ.toEquiv (euc2ProdToEuc4 (u, 0)))]
    change euc2ProdToEuc4 (euc4FstCLM _, euc4SndCLM _) = euc2ProdToEuc4 (g_fwd u, 0)
    rw [hΞ_snd]
    have hs : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hs]
  have hΞ_symm_zero (u : Euc 2) :
      Ξ.toEquiv.symm (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (g_bwd u, 0) := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ξ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))]
    change euc2ProdToEuc4 (euc4FstCLM _, euc4SndCLM _) = euc2ProdToEuc4 (g_bwd u, 0)
    rw [hΞ_symm_snd]
    have hs : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hs]
  have hg_left : LeftInverse g_bwd g_fwd := fun u => by
    dsimp only [g_bwd]
    rw [← hΞ_zero u, Ξ.toEquiv.symm_apply_apply]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hg_right : RightInverse g_bwd g_fwd := fun u => by
    dsimp only [g_fwd]
    rw [← hΞ_symm_zero u, Ξ.toEquiv.apply_symm_apply]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let g : SmoothEucDiffeo 2 :=
    { toEquiv := ⟨g_fwd, g_bwd, hg_left, hg_right⟩
      contDiff_toFun := euc4FstCLM.contDiff.comp
        (Ξ.contDiff_toFun.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
      contDiff_invFun := euc4FstCLM.contDiff.comp
        (Ξ.contDiff_invFun.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))) }
  refine ⟨Ξ, g, hΞ_snd, hIter_supp n, hΞ_zero, ?_, ?_, ?_⟩
  · intro u hu
    change euc4FstCLM (Ξ.toEquiv (euc2ProdToEuc4 (u, 0))) = u
    have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsupp : ‖euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2)))‖ ≤ r_lo ∨
        r_hi ≤ ‖euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2)))‖ ∨
        ρ_n ≤ ‖euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2)))‖ := by
      rw [hf]; rcases hu with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rw [hIter_supp n (euc2ProdToEuc4 (u, 0)) hsupp, hf]
  · intro u hu
    exact (hIter_pull n u hu).trans_lt (max_lt hrin_lt hpow_lt)
  · intro u
    have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa [g, g_fwd, hf] using hIter_norm_le n (euc2ProdToEuc4 (u, 0))

end AnnulusRadialPullIn4D

/-! ## Section 2: Open InjOn, Disjoint-Support Gluing & Global Whitney Postcomposition -/

section GlobalGlueAndWhitneyPostcomp

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any smooth everywhere-regular map `F : Euc4 → M` on an open set `U` that is injective on a
compact subset `K_c ⊆ U` is injective on an open neighborhood `V` with `K_c ⊆ V ⊆ U`. -/
lemma sub24_open_injOn_of_compact_regular
    {F : Euc4 → M} {U K_c : Set Euc4}
    (hU : IsOpen U) (hK_cpt : IsCompact K_c) (hKU : K_c ⊆ U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F K_c) :
    ∃ V : Set Euc4, IsOpen V ∧ K_c ⊆ V ∧ V ⊆ U ∧ Set.InjOn F V := by
  let Good : Set (Euc4 × Euc4) := {pq | pq.1 ∈ U ∧ pq.2 ∈ U ∧ (pq.1 = pq.2 ∨ F pq.1 ≠ F pq.2)}
  have hGood_open : IsOpen Good := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ ⟨hxU, hyU, hxy⟩
    dsimp only at hxU hyU hxy
    rcases hxy with rfl | hne
    · let e := chartAt Euc4 (F x)
      have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F x) :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F x))
          (mem_chart_source Euc4 (F x))
      have hF_at := hF_cd.contMDiffAt (hU.mem_nhds hxU)
      have hcd : ContDiffAt ℝ ∞ (e ∘ F) x := contMDiffAt_iff_contDiffAt.mp (he_cd.comp x hF_at)
      let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F) x)
        (LinearMap.ker_eq_bot.mpr (hF_bij x hxU).1)
        (LinearMap.range_eq_top.mpr (hF_bij x hxU).2)
      have hfd : HasFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) x :=
        (hcd.differentiableAt (by simp)).hasFDerivAt
      let φ := hcd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
      let W := U ∩ φ.source
      have hW_open : IsOpen W := hU.inter φ.open_source
      have hxW : x ∈ W := ⟨hxU, hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)⟩
      refine Filter.mem_of_superset ((hW_open.prod hW_open).mem_nhds ⟨hxW, hxW⟩) ?_
      rintro ⟨a, b⟩ ⟨⟨haU, haφ⟩, ⟨hbU, hbφ⟩⟩
      refine ⟨haU, hbU, ?_⟩
      by_cases hab : F a = F b
      · left; exact φ.injOn haφ hbφ (by change e (F a) = e (F b); rw [hab])
      · right; exact hab
    · obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ := t2_separation hne
      let WA := U ∩ F ⁻¹' A
      let WB := U ∩ F ⁻¹' B
      have hWAo : IsOpen WA := hF_cd.continuousOn.isOpen_inter_preimage hU hAo
      have hWBo : IsOpen WB := hF_cd.continuousOn.isOpen_inter_preimage hU hBo
      refine Filter.mem_of_superset ((hWAo.prod hWBo).mem_nhds ⟨⟨hxU, hxA⟩, ⟨hyU, hyB⟩⟩) ?_
      rintro ⟨a, b⟩ ⟨⟨haU, haA⟩, ⟨hbU, hbB⟩⟩
      exact ⟨haU, hbU, Or.inr fun heq => Set.disjoint_left.mp hAB haA (heq ▸ hbB)⟩
  have hKK : K_c ×ˢ K_c ⊆ Good := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨hKU hx, hKU hy, ?_⟩
    by_cases heq : F x = F y
    · exact Or.inl (hF_inj hx hy heq)
    · exact Or.inr heq
  obtain ⟨V₁, V₂, hV1, hV2, hK1, hK2, hV12⟩ := generalized_tube_lemma hK_cpt hK_cpt hGood_open hKK
  refine ⟨V₁ ∩ V₂ ∩ U, (hV1.inter hV2).inter hU, subset_inter (subset_inter hK1 hK2) hKU,
    inter_subset_right, fun x hx y hy hFxy => ?_⟩
  rcases (hV12 (show (x, y) ∈ V₁ ×ˢ V₂ from ⟨hx.1.1, hy.1.2⟩)).2.2 with h | h
  · exact h
  · exact (h hFxy).elim

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Locally finite pairwise disjoint nonempty compact sets in a metric space admit pairwise
disjoint open neighborhoods. -/
lemma sub24_pairwise_disj_open_nhds_of_lf_compact {α : Type*}
    {K : α → Set M} (hK_lf : LocallyFinite K)
    (hK_cpt : ∀ d, IsCompact (K d)) (hK_ne : ∀ d, (K d).Nonempty)
    (hK_pw : Pairwise (Disjoint on K)) :
    ∃ U : α → Set M, (∀ d, IsOpen (U d)) ∧ (∀ d, K d ⊆ U d) ∧ Pairwise (Disjoint on U) := by
  let Oth (d : α) : Set M := ⋃ d' : {d' : α // d' ≠ d}, K d'.1
  let U (d : α) : Set M :=
    if (Oth d).Nonempty then {x : M | Metric.infDist x (K d) < Metric.infDist x (Oth d)} else Set.univ
  have hOth_cl (d : α) : IsClosed (Oth d) := by
    have hlf : LocallyFinite (fun d' : {d' : α // d' ≠ d} => K d'.1) :=
      hK_lf.comp_injective Subtype.val_injective
    exact hlf.isClosed_iUnion fun d' => (hK_cpt d'.1).isClosed
  refine ⟨U, fun d => ?_, fun d x hx => ?_, fun d₁ d₂ hne => ?_⟩
  · dsimp only [U]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt (K d)) (Metric.continuous_infDist_pt (Oth d))
    · exact isOpen_univ
  · dsimp only [U]
    split_ifs with hneO
    · change Metric.infDist x (K d) < Metric.infDist x (Oth d)
      rw [Metric.infDist_zero_of_mem hx]
      have hx_not : x ∉ Oth d := by
        rintro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨⟨d', hd'⟩, hxd'⟩
        exact Set.disjoint_left.mp (hK_pw hd') hxd' hx
      exact ((hOth_cl d).notMem_iff_infDist_pos hneO).mp hx_not
    · trivial
  · change Disjoint (U d₁) (U d₂)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hne1 : (Oth d₁).Nonempty := (hK_ne d₂).mono (Set.subset_iUnion (fun d' : {d' // d' ≠ d₁} => K d'.1) ⟨d₂, hne.symm⟩)
    have hne2 : (Oth d₂).Nonempty := (hK_ne d₁).mono (Set.subset_iUnion (fun d' : {d' // d' ≠ d₂} => K d'.1) ⟨d₁, hne⟩)
    simp only [U, hne1, hne2, ↓reduceIte, Set.mem_ofPred_eq] at hx1 hx2
    have hle1 : Metric.infDist x (Oth d₁) ≤ Metric.infDist x (K d₂) :=
      Metric.infDist_le_infDist_of_subset
        (Set.subset_iUnion (fun d' : {d' // d' ≠ d₁} => K d'.1) ⟨d₂, hne.symm⟩) (hK_ne d₂)
    have hle2 : Metric.infDist x (Oth d₂) ≤ Metric.infDist x (K d₁) :=
      Metric.infDist_le_infDist_of_subset
        (Set.subset_iUnion (fun d' : {d' // d' ≠ d₂} => K d'.1) ⟨d₁, hne⟩) (hK_ne d₁)
    linarith

/-- Simultaneously glues a family of `SmoothDiffeo4D M` supported inside pairwise-disjoint locally
finite compact subsets `C d ⊆ U d` (`U d` open) into ONE global `SmoothDiffeo4D M`. -/
lemma sub24_glue_disjoint_smoothDiffeo4D {α : Type*}
    {U C : α → Set M}
    (hU_open : ∀ d, IsOpen (U d)) (hC_cpt : ∀ d, IsCompact (C d))
    (hCU : ∀ d, C d ⊆ U d) (hU_pw : Pairwise (Disjoint on U))
    (hC_lf : LocallyFinite C)
    (Ψ : α → SmoothDiffeo4D M) (hΨ_fix : ∀ d x, x ∉ C d → Ψ d x = x) :
    ∃ Ψ_all : SmoothDiffeo4D M,
      (∀ d x, x ∈ U d → Ψ_all x = Ψ d x) ∧
      (∀ x, x ∉ (⋃ d, C d) → Ψ_all x = x) ∧
      (∀ x, Ψ_all x = x ∨ ∃ d, x ∈ C d ∧ Ψ_all x ∈ C d) := by
  have hΨ_fix_symm (d : α) (x : M) (hx : x ∉ C d) : (Ψ d).toHomeomorph.symm x = x :=
    (Ψ d).toHomeomorph.symm_apply_eq.mpr (hΨ_fix d x hx).symm
  have hΨ_mapsC (d : α) : Set.MapsTo (Ψ d) (C d) (C d) :=
    fun _ hx => (Ψ d).image_subset_of_supported (hΨ_fix d) Subset.rfl ⟨_, hx, rfl⟩
  have hΨ_symm_mapsC (d : α) : Set.MapsTo (Ψ d).toHomeomorph.symm (C d) (C d) := by
    intro x hx
    by_contra hnot
    have h1 := hΨ_fix d _ hnot
    rw [(Ψ d).toHomeomorph.apply_symm_apply] at h1
    exact hnot (h1 ▸ hx)
  let fwd (x : M) : M := if h : ∃ d, x ∈ U d then Ψ h.choose x else x
  let bwd (x : M) : M := if h : ∃ d, x ∈ U d then (Ψ h.choose).toHomeomorph.symm x else x
  have hfwd_U (d : α) {x : M} (hx : x ∈ U d) : fwd x = Ψ d x := by
    dsimp only [fwd]
    have hex : ∃ d', x ∈ U d' := ⟨d, hx⟩
    rw [dite_eq_left hex]
    have heq : hex.choose = d := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_pw hne) hex.choose_spec hx
    rw [heq]
  have hbwd_U (d : α) {x : M} (hx : x ∈ U d) : bwd x = (Ψ d).toHomeomorph.symm x := by
    dsimp only [bwd]
    have hex : ∃ d', x ∈ U d' := ⟨d, hx⟩
    rw [dite_eq_left hex]
    have heq : hex.choose = d := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_pw hne) hex.choose_spec hx
    rw [heq]
  have hfwd_out {x : M} (hx : x ∉ ⋃ d, C d) : fwd x = x := by
    dsimp only [fwd]
    split_ifs with h
    · exact hΨ_fix h.choose x fun hxC => hx (Set.mem_iUnion.mpr ⟨h.choose, hxC⟩)
    · rfl
  have hbwd_out {x : M} (hx : x ∉ ⋃ d, C d) : bwd x = x := by
    dsimp only [bwd]
    split_ifs with h
    · exact hΨ_fix_symm h.choose x fun hxC => hx (Set.mem_iUnion.mpr ⟨h.choose, hxC⟩)
    · rfl
  have hleft : LeftInverse bwd fwd := fun x => by
    by_cases hx : x ∈ ⋃ d, C d
    · rcases Set.mem_iUnion.mp hx with ⟨d, hxC⟩
      rw [hfwd_U d (hCU d hxC), hbwd_U d (hCU d (hΨ_mapsC d hxC)),
        (Ψ d).toHomeomorph.symm_apply_apply]
    · rw [hfwd_out hx, hbwd_out hx]
  have hright : RightInverse bwd fwd := fun x => by
    by_cases hx : x ∈ ⋃ d, C d
    · rcases Set.mem_iUnion.mp hx with ⟨d, hxC⟩
      rw [hbwd_U d (hCU d hxC), hfwd_U d (hCU d (hΨ_symm_mapsC d hxC)),
        (Ψ d).toHomeomorph.apply_symm_apply]
    · rw [hbwd_out hx, hfwd_out hx]
  have hC_cl : IsClosed (⋃ d, C d) := hC_lf.isClosed_iUnion fun d => (hC_cpt d).isClosed
  have hfwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hx : ∃ d, x ∈ U d
    · rcases hx with ⟨d, hxd⟩
      have hev : fwd =ᶠ[𝓝 x] Ψ d := by
        filter_upwards [(hU_open d).mem_nhds hxd] with y hy
        exact hfwd_U d hy
      exact ((Ψ d).contMDiff_fwd x).congr_of_eventuallyEq hev
    · have hxC : x ∉ ⋃ d, C d := by
        rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
        exact hx ⟨d, hCU d hd⟩
      have hev : fwd =ᶠ[𝓝 x] id := by
        filter_upwards [hC_cl.isOpen_compl.mem_nhds hxC] with y hy
        exact hfwd_out hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hx : ∃ d, x ∈ U d
    · rcases hx with ⟨d, hxd⟩
      have hev : bwd =ᶠ[𝓝 x] (Ψ d).toHomeomorph.symm := by
        filter_upwards [(hU_open d).mem_nhds hxd] with y hy
        exact hbwd_U d hy
      exact ((Ψ d).contMDiff_bwd x).congr_of_eventuallyEq hev
    · have hxC : x ∉ ⋃ d, C d := by
        rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
        exact hx ⟨d, hCU d hd⟩
      have hev : bwd =ᶠ[𝓝 x] id := by
        filter_upwards [hC_cl.isOpen_compl.mem_nhds hxC] with y hy
        exact hbwd_out hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Ψ_all : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hfwd_cd.continuous
          continuous_invFun := hbwd_cd.continuous }
      contMDiff_fwd := hfwd_cd
      contMDiff_bwd := hbwd_cd }
  refine ⟨Ψ_all, fun d x hx => hfwd_U d hx, fun x hx => hfwd_out hx, fun x => ?_⟩
  by_cases hx : x ∈ ⋃ d, C d
  · rcases Set.mem_iUnion.mp hx with ⟨d, hxC⟩
    right; exact ⟨d, hxC, by rw [show Ψ_all x = Ψ d x from hfwd_U d (hCU d hxC)]; exact hΨ_mapsC d hxC⟩
  · left; exact hfwd_out hx

/-- Postcompose a `FramedWhitneyDiscOnCollar4D` by ANY global `SmoothDiffeo4D M` that fixes `K_fill`
pointwise and preserves `HasControlDiameter r δW`. -/
def sub24_whitney_postcompose_global
    {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)
    (φ : SmoothDiffeo4D M)
    (hFixK : ∀ x ∈ K_fill, φ x = x)
    (hSmall : HasControlDiameter r δW ((φ ∘ W.Ψ_W) '' Metric.thickening W.r_W parabLens4D)) :
    FramedWhitneyDiscOnCollar4D r δW K_fill ρ (φ ∘ Φ) := by
  let Ψ := φ ∘ W.Ψ_W
  have hsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.thickening W.r_W parabLens4D) :=
    φ.contMDiff_fwd.comp_contMDiffOn W.contMDiffOn_Ψ
  have hreg : ∀ z ∈ Metric.thickening W.r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) :=
    fun z hz => φ.bijective_fderiv_comp
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz))
      (W.bij_fderiv_Ψ z hz)
  let U := W.exists_open_smooth_core.choose
  have hU : IsOpen U := W.exists_open_smooth_core.choose_spec.1
  have hLens : parabLens2D ⊆ U := W.exists_open_smooth_core.choose_spec.2.1
  have hcoreSm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore U :=
    W.exists_open_smooth_core.choose_spec.2.2
  refine
    { m := W.m
      ε := W.ε
      lam_box := W.lam_box
      r_W := W.r_W
      r_top := W.r_top
      hε_pos := W.hε_pos
      hε_le := W.hε_le
      hlam_pos := W.hlam_pos
      hlam_lt := W.hlam_lt
      hrW_pos := W.hrW_pos
      hrW_lt := W.hrW_lt
      hrtop_pos := W.hrtop_pos
      hrtop_le := W.hrtop_le
      hrtop_lt := W.hrtop_lt
      Ψ_W := Ψ
      contMDiffOn_Ψ := hsm
      bij_fderiv_Ψ := hreg
      eq_topTwist_near_bdry := fun z hz => congrArg φ (W.eq_topTwist_near_bdry z hz)
      eq_parabSheetF := fun s t hs ht => congrArg φ (W.eq_parabSheetF s t hs ht)
      eq_parabSheetG := fun t s hs ht => congrArg φ (W.eq_parabSheetG t s hs ht)
      disj_K := Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hK =>
        Set.disjoint_left.mp W.disj_K ⟨z, hz, rfl⟩
          ((φ.injective (hEq.trans (hFixK _ hK).symm)) ▸ hK)
      small := hSmall
      core_imm := fun p hp =>
        stage3_lens_immersion_of_framing_regular Metric.isOpen_thickening hsm hreg p
          (Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp⟩)
      core_self_transv := fun p hp q hq hne =>
        isManifoldTransverseAt_comp_diffeo φ.contMDiff_fwd φ.contMDiff_bwd
          (hcoreSm.contMDiffAt (hU.mem_nhds (hLens hp)))
          (hcoreSm.contMDiffAt (hU.mem_nhds (hLens hq)))
          (W.core_self_transv p hp q hq hne)
      core_finite_dp := W.core_finite_dp.subset fun ⟨p, q⟩ ⟨hp, hq, hne, he⟩ =>
        ⟨hp, hq, hne, φ.injective he⟩
      core_dp_int := fun p hp q hq hne he => W.core_dp_int p hp q hq hne (φ.injective he)
      core_outer_eq_collarTwist := fun p hp hnot =>
        congrArg φ (W.core_outer_eq_collarTwist p hp hnot) }

/-- Precomposing the right map of `IsManifoldTransverseAt 4` by a `SmoothEucDiffeo 2` preserves
transversality. -/
lemma sub24_transverse_precomp_right_diffeo
    {f g : Euc 2 → M} {p q : Euc 2} (h : SmoothEucDiffeo 2)
    (hTr : IsManifoldTransverseAt 4 f g p (h.toEquiv q))
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g (h.toEquiv q)) :
    IsManifoldTransverseAt 4 f (g ∘ h.toEquiv) p q := by
  intro hEq
  have hbase := hTr hEq
  let e := chartAt Euc4 (f p)
  have heg : ContDiffAt ℝ ∞ (e ∘ g) (h.toEquiv q) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f p)).contMDiffAt
          (by rw [show g (h.toEquiv q) = f p from hEq.symm]
              exact e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (h.toEquiv q) hg)
  have hfd_comp : fderiv ℝ (e ∘ (g ∘ h.toEquiv)) q =
      (fderiv ℝ (e ∘ g) (h.toEquiv q)).comp (fderiv ℝ h.toEquiv q) :=
    fderiv_comp q (heg.differentiableAt (by simp))
      (h.contDiff_toFun.contDiffAt.differentiableAt (by simp))
  have hsurj : Function.Surjective (fderiv ℝ h.toEquiv q) := by
    intro v
    have hcomp_id : (h.toEquiv : Euc 2 → Euc 2) ∘ h.toEquiv.symm = id :=
      funext h.toEquiv.apply_symm_apply
    have hfd_id := fderiv_comp (h.toEquiv q)
      (by rw [h.toEquiv.symm_apply_apply]; exact h.contDiff_toFun.contDiffAt.differentiableAt (by simp))
      (h.contDiff_invFun.contDiffAt.differentiableAt (by simp))
    rw [hcomp_id, fderiv_id, h.toEquiv.symm_apply_apply] at hfd_id
    refine ⟨fderiv ℝ h.toEquiv.symm (h.toEquiv q) v, ?_⟩
    have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hfd_id.symm
    simpa using this
  change LinearMap.range (fderiv ℝ (e ∘ f) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ (g ∘ h.toEquiv)) q).toLinearMap = ⊤
  rw [hfd_comp, eq_top_iff]
  intro y _
  have hym : y ∈ LinearMap.range (fderiv ℝ (e ∘ f) p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ g) (h.toEquiv q)).toLinearMap := by
    change _ = ⊤ at hbase; rw [hbase]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hym with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hsum⟩
  obtain ⟨v', hv'⟩ := hsurj v
  refine Submodule.mem_sup.mpr ⟨_, ⟨u, rfl⟩, _, ⟨v', rfl⟩, ?_⟩
  change fderiv ℝ (e ∘ f) p u + fderiv ℝ (e ∘ g) (h.toEquiv q) (fderiv ℝ h.toEquiv q v') = y
  rw [hv']; exact hsum

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Local congruence on a neighborhood of `q` preserves `IsManifoldTransverseAt 4`. -/
lemma sub24_transverse_congr_nhds_right
    {f g₁ g₂ : Euc 2 → M} {p q : Euc 2}
    (hEv : g₁ =ᶠ[𝓝 q] g₂) (hTr : IsManifoldTransverseAt 4 f g₁ p q) :
    IsManifoldTransverseAt 4 f g₂ p q := by
  intro hEq
  have hq : g₁ q = g₂ q := hEv.self_of_nhds
  have hbase := hTr (hEq.trans hq.symm)
  let e := chartAt Euc4 (f p)
  have hev_comp : (e ∘ g₁) =ᶠ[𝓝 q] (e ∘ g₂) := hEv.fun_comp e
  change LinearMap.range (fderiv ℝ (e ∘ f) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ g₂) q).toLinearMap = ⊤
  rw [← hev_comp.fderiv_eq]
  exact hbase

end GlobalGlueAndWhitneyPostcomp

/-! ## Section 3: Inner-Hits `FinWhitney` Family & Simultaneous Pull-In Theorem -/

section OuterAnnulusPullIn

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius output bundle of Step E.1 (`Sub24_05A`): identical to `S24CStepDFinWhitneyFamilyGen`
with `(9/20) * R_W` shell control, `r_top ≤ B.δ_strip`, pairwise-disjoint clean collars, AND the
two key inner-hit guarantees `hM0_hit_inner` and `hPar_hit_inner` (`‖u‖ < 1/2` for EVERY hit!). -/
structure Sub24InnerHitsFinWhitneyFamilyGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type where
  ρ' : B.Idx → ℝ
  Φ' : B.Idx → Euc4 → M
  W : ∀ i : B.Idx,
    FramedWhitneyDiscOnCollar4D r η_r1W (s24cStage1Obs Qv hLift S1 K_par) (ρ' i) (Φ' i)
  hρ'0 : ∀ i, 0 < ρ' i
  hρ'1 : ∀ i, ρ' i < 1 / 4
  hΦ'_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ' i)
    (Metric.thickening (ρ' i) parabLensBdry4D)
  hΦ'_inj : ∀ i, Set.InjOn (Φ' i) (Metric.thickening (ρ' i) parabLensBdry4D)
  hΦ'_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ' i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' i z) ∘ Φ' i) z)
  hCol_pw : Pairwise fun i j : B.Idx =>
    Disjoint (Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D)
      (Φ' j '' Metric.thickening (ρ' j) parabLensBdry4D)
  hCol_disj_stage1Obs : ∀ i,
    Disjoint (Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 K_par)
  hCol_disj_whitney : ∀ i l,
    Disjoint (Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D)
      (Set.range (Qv.Q.S.whitney l).core)
  hrtop_le_strip : ∀ i, (W i).r_top ≤ B.δ_strip i
  hW_shell : ∀ i, ∀ y ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D,
    dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
      (9 / 20 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
  hF_eq : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + (W i).r_top / 8 → |t| ≤ (W i).r_top / 8 →
    Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) = B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))
  hG_eq : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + (W i).r_top / 8 → |t| ≤ (W i).r_top / 8 →
    Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) = B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))
  hOff_Farc : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (W i).wCore p ≠ B.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hOff_Garc : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (W i).wCore p ≠ B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))
  hM0_hit_inner : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ‖(v : Euc 2)‖ < 1 / 2
  hPar_hit_inner : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (C0.C_par c).disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2
  hFin_M0 : ∀ i (α : Sub24BaseCapIdx Qv),
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧
      (W i).wCore pv.1 = (sub24_baseCap0 outCaps α).disc.core pv.2}.Finite
  hTr_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (sub24_baseCap0 outCaps α).disc) p v.1
  hNoDP_W_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoDP_M0_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ v' : ClosedD2, (sub24_baseCap0 outCaps α).disc.core v' = (W i).wCore p → v' = v
  hNoCross_M0_M0 : ∀ i (α β : Sub24BaseCapIdx Qv), α ≠ β → ∀ (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ Set.range (sub24_baseCap0 outCaps β).disc.core
  hNoPar_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ Set.range (C0.C_par c).disc.core
  hFin_par : ∀ i (c : Sub24ParCapIdx S1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (W i).wCore pu.1 = (C0.C_par c).disc.core pu.2}.Finite
  hTr_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (C0.C_par c).disc) p u.1
  hNoDP_W_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoDP_par_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      ∀ u' : ClosedD2, (C0.C_par c).disc.core u' = (W i).wCore p → u' = u
  hFin_cross : ∀ i j : B.Idx, i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (W i).wCore pq.1 = (W j).wCore pq.2}.Finite
  hCross_int : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W i).wCore p = (W j).wCore q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hTr_cross : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (W i).wCore (W j).wCore p q
  hNoDP_cross : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W i).wCore p = (W j).wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoM0_cross : ∀ i j : B.Idx, i ≠ j → ∀ (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ (W j).wCore '' parabLens2D
  hNoPar_cross : ∀ i j : B.Idx, i ≠ j → ∀ (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (C0.C_par c).disc.core u →
      (W i).wCore p ∉ (W j).wCore '' parabLens2D
  hCross_uniq : ∀ i : B.Idx, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂,
    j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
    (W i).wCore p = (W j₁).wCore q₁ → (W i).wCore p = (W j₂).wCore q₂ →
      j₁ = j₂ ∧ q₁ = q₂
  hFin_whit : ∀ i (l : Qv.Q.S.κ),
    {p ∈ parabLens2D | (W i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite

/-- Canonical-radius specialization of `Sub24InnerHitsFinWhitneyFamilyGen`. -/
abbrev Sub24InnerHitsFinWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type :=
  Sub24InnerHitsFinWhitneyFamilyGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0 B K_par

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub24_shell920_hasControlDiameter
    {η_fill : ControlRadius} (p₀ : M) :
    HasControlDiameter r (extra05_r1SlabClearRadius η_fill)
      {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y₁ hy₁ y₂ hy₂
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hy₁' : dist (r p₀) (r y₁) < (9 / 20 : ℝ) * R := hy₁
  have hy₂' : dist (r p₀) (r y₂) < (9 / 20 : ℝ) * R := hy₂
  have hlip := (abs_le.mp (s24c_r1SlabClear_lipschitz η_fill (r p₀) (r y₁))).2
  have htri : dist (r y₁) (r y₂) ≤ dist (r y₁) (r p₀) + dist (r p₀) (r y₂) :=
    dist_triangle (r y₁) (r p₀) (r y₂)
  rw [dist_comm (r y₁) (r p₀)] at htri
  have hR1 : (231 / 240 : ℝ) * R < extra05_r1SlabClearRadius η_fill (r y₁) := by
    change R - extra05_r1SlabClearRadius η_fill (r y₁) ≤ (1 / 12 : ℝ) * dist (r p₀) (r y₁) at hlip
    linarith
  linarith

private lemma sub24_capA_open_clear_stage1Obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {K_par : Set M} (hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    (k : Qv.Q.S.κ) :
    Disjoint
      ((sub24_baseCap0 outCaps (k, false)).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (s24cStage1Obs Qv hLift S1 K_par) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hObs
  have hu_open : (sub24_baseCap0 outCaps (k, false)).disc.core u ∈
      (sub24_baseCap0 outCaps (k, false)).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
  have hu_car : (sub24_baseCap0 outCaps (k, false)).disc.core u ∈ outCaps.toF3S2.clean.carrierUnion :=
    s24c_baseCap0_sub_carrier outCaps (k, false)
      ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)
  rcases hObs with ((hBase | hT) | hLoc)
  · rcases s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hKpar_sub hBase with (((hW | hCol) | hBP) | hNS)
    · exact Set.disjoint_left.mp (sub24_baseCap0 outCaps (k, false)).disc.disjoint_K
        ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩) hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (s24c_baseCap0_disj_collar outCaps (k, false) m)
        ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)
        (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBP with ⟨m, hm⟩
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m) hu_open hm
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (outCaps.capA_core_disj_exactNeckAndSlab k m) ⟨u, rfl⟩ hm
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    rw [S1.stage1_thickening_eq m] at hm
    rcases hm with hRet | hTor
    · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 m) hRet hu_car
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      have hkj := hClear.2.2.2.1 m j
      cases hk : S1.kind m j with
      | localFill =>
        rw [hk] at hkj
        exact Set.disjoint_left.mp hkj.2 hj (Or.inl (Or.inl hu_car))
      | parallelTorus l' sgn' α' ρ' hα' hρ0' hρ' _ _ =>
        rw [hk] at hkj
        rcases hkj with ⟨K_n, _, hsub, hdisjKn⟩
        rcases hsub hj with hKn | hPar
        · exact Set.disjoint_left.mp hdisjKn hKn (Or.inl (Or.inl hu_car))
        · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) l') hu_open
            ((SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ0' hρ').subset_body_union_puncture hPar)
  · rcases Set.mem_iUnion.mp hLoc with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
    have hkj := hClear.2.2.2.1 m j
    cases hk : S1.kind m j with
    | localFill =>
      simp only [hk] at hj hkj
      exact Set.disjoint_left.mp hkj.1 hj (Or.inl (Or.inl hu_car))
    | parallelTorus => simp [hk] at hj

private lemma sub24_parCap_open_clear_stage1Obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    {K_par : Set M} (hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    (c : Sub24ParCapIdx S1) :
    Disjoint
      ((C0.C_par c).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (s24cStage1Obs Qv hLift S1 K_par) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ((hBase | hT) | hLoc)
  · exact Set.disjoint_left.mp (C0.hCpar_open_clear_bodyNeckSlab c) ⟨u, hu, rfl⟩
      (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hKpar_sub hBase)
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    exact Set.disjoint_left.mp (C0.hCpar_open_disj_stage1 c m) ⟨u, hu, rfl⟩ hm
  · exact Set.disjoint_left.mp (C0.hCpar_clear_ext c) ⟨u, rfl⟩ (Or.inl (Or.inr hLoc))

private lemma sub24_exists_rad_lt_of_compact_in_ball {S : Set (Euc 2)} {R : ℝ}
    (hR : 0 < R) (hS_cpt : IsCompact S) (hS_sub : S ⊆ Metric.ball (0 : Euc 2) R) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ u ∈ S, ‖u‖ ≤ r₀ := by
  by_cases hne : S.Nonempty
  · obtain ⟨u_m, hum, hmax⟩ := hS_cpt.exists_isMaxOn hne continuous_norm.continuousOn
    have hum_lt : ‖u_m‖ < R := mem_ball_zero_iff.mp (hS_sub hum)
    refine ⟨max (R / 2) ‖u_m‖, lt_of_lt_of_le (half_pos hR) (le_max_left _ _),
      max_lt (half_lt_self hR) hum_lt, fun u hu => (hmax hu).trans (le_max_right _ _)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨R / 2, half_pos hR, half_lt_self hR, fun u hu => by rw [hne] at hu; exact hu.elim⟩

private lemma sub24_compact_norm_annulus_euc2 (a b : ℝ) :
    IsCompact {u : Euc 2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ b} :=
  (isCompact_closedBall (0 : Euc 2) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)

private lemma sub24_compact_annulus_closedD2 (a b : ℝ) :
    IsCompact {u : ClosedD2 | a ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ b} := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact ((isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).inter
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)).isCompact

set_option maxHeartbeats 2400000 in
/-- **UNCONDITIONAL STEP E.1 OUTER-ANNULUS PULL-IN (`sub24_pullIn_outerAnnulus_hits`)**:
Transforms ANY Step-D `FinWhitney` family `SD` (for ANY closed `K_par ⊆ s24cParTorusShellUnion Qv`)
into a `Sub24InnerHitsFinWhitneyFamily` whose interior hits with EVERY `M_0 α` and EVERY
`C0.C_par c` lie strictly inside `{‖u‖ < 1 / 2}`, via ONE global smooth ambient diffeomorphism! -/
theorem sub24_pullIn_outerAnnulus_hits
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par) (hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SD : S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    Nonempty (Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Narrow each `SD.W i` once so `r_top ≤ B.δ_strip i`:
  let a_nar (i : B.Idx) : ℝ := min (SD.W i).r_W (B.δ_strip i)
  have ha_pos (i : B.Idx) : 0 < a_nar i := lt_min (SD.W i).hrW_pos (B.hδs0 i)
  have ha_le (i : B.Idx) : a_nar i ≤ (SD.W i).r_W := min_le_left _ _
  let W0 (i : B.Idx) : FramedWhitneyDiscOnCollar4D r (extra05_r1SlabClearRadius η_fill)
      (s24cStage1Obs Qv hLift S1 K_par) (SD.ρ' i) (SD.Φ' i) :=
    (SD.W i).narrow (a_nar i) (ha_pos i) (ha_le i)
  have hW0_rtop (i : B.Idx) : (W0 i).r_top ≤ B.δ_strip i :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hW0_rtop_le_orig (i : B.Idx) : (W0 i).r_top ≤ (SD.W i).r_top := min_le_left _ _
  have hW0_sub (i : B.Idx) :
      (W0 i).Ψ_W '' Metric.thickening (W0 i).r_W parabLens4D ⊆
        (SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D :=
    Set.image_mono (Metric.thickening_mono (ha_le i) _)
  -- Step 2: Index all caps that can have outer hits (`M_A0 k` and `C0.C_par c`):
  let CapIdx := Qv.Q.S.κ ⊕ Sub24ParCapIdx S1
  let capCore (d : CapIdx) : ClosedD2 → M :=
    Sum.elim (fun k => (sub24_baseCap0 outCaps (k, false)).disc.core)
      (fun c => (C0.C_par c).disc.core) d
  let capCoreMap (d : CapIdx) : Euc 2 → M :=
    Sum.elim (fun k => discCoreMap4D (sub24_baseCap0 outCaps (k, false)).disc)
      (fun c => discCoreMap4D (C0.C_par c).disc) d
  let capExt (d : CapIdx) : Euc4 → M :=
    Sum.elim (fun k => (sub24_baseCap0 outCaps (k, false)).disc.extMap)
      (fun c => (C0.C_par c).disc.extMap) d
  let capRange (d : CapIdx) : Set M :=
    Sum.elim (fun k => Set.range (sub24_baseCap0 outCaps (k, false)).disc.framing)
      (fun c => Set.range (C0.C_par c).disc.framing) d
  have hCap_cont (d : CapIdx) : Continuous (capCore d) := by
    cases d with
    | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.core.continuous
    | inr c => exact (C0.C_par c).disc.core.continuous
  have hCap_ext_cd (d : CapIdx) : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (capExt d) := by
    cases d with
    | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.contMDiff_extMap
    | inr c => exact (C0.C_par c).disc.contMDiff_extMap
  have hCap_ext_eq_core (d : CapIdx) (u : ClosedD2) :
      capExt d (euc2ProdToEuc4 (u.1, 0)) = capCore d u := by
    cases d with
    | inl k =>
      exact (sub24_baseCap0 outCaps (k, false)).disc.extMap_eq
        (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    | inr c =>
      exact (C0.C_par c).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCap_ext_bij (d : CapIdx) (p : StandardHandle) :
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (capExt d (handleToEuc4 p)) ∘ capExt d) (handleToEuc4 p)) := by
    cases d with
    | inl k => exact (sub24_baseCap0 outCaps (k, false)).bij_fderiv p
    | inr c => exact (C0.C_par c).bij_fderiv p
  have hCap_ext_mem_range (d : CapIdx) (p : StandardHandle) :
      capExt d (handleToEuc4 p) ∈ capRange d := by
    cases d with
    | inl k => exact ⟨p, ((sub24_baseCap0 outCaps (k, false)).disc.extMap_eq p).symm⟩
    | inr c => exact ⟨p, ((C0.C_par c).disc.extMap_eq p).symm⟩
  have hCap_range_cpt (d : CapIdx) : IsCompact (capRange d) := by
    cases d with
    | inl k => exact isCompact_range (sub24_baseCap0 outCaps (k, false)).disc.framing.continuous
    | inr c => exact isCompact_range (C0.C_par c).disc.framing.continuous
  have hCap_small (d : CapIdx) : HasControlDiameter r (sub24_r1PreSlab2 η_fill) (capRange d) := by
    cases d with
    | inl k => exact s24c_baseCap0_small outCaps (k, false)
    | inr c => exact C0.hCpar_small c
  have hCap_disj_whit (d : CapIdx) (l : Qv.Q.S.κ) :
      Disjoint (capRange d) (Set.range (Qv.Q.S.whitney l).core) := by
    cases d with
    | inl k => exact s24c_baseCap0_disj_whitney outCaps (k, false) l
    | inr c => exact s24c_parCap_disj_whitney C0 c l
  have hCap_open_clear_obs (d : CapIdx) :
      Disjoint (capCore d '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (s24cStage1Obs Qv hLift S1 K_par) := by
    cases d with
    | inl k => exact sub24_capA_open_clear_stage1Obs outCaps hClear hKpar_sub k
    | inr c => exact sub24_parCap_open_clear_stage1Obs C0 hKpar_sub c
  have hCap_bdy_sub_obs (d : CapIdx) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
      capCore d u ∈ s24cStage1Obs Qv hLift S1 K_par := by
    let a : attachingRegion :=
      (⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), by
        show (u : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1; simpa [Metric.mem_sphere] using hu⟩)
    cases d with
    | inl k =>
      have heq : (sub24_baseCap0 outCaps (k, false)).disc.core u =
          (sub24_baseCapBdry Qv (k, false)).map a :=
        (sub24_baseCap0 outCaps (k, false)).disc.agrees_boundary a
      rw [show capCore (Sum.inl k) u = _ from heq]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨k, Or.inl ⟨a, rfl⟩⟩))))))
    | inr c =>
      have heq : (C0.C_par c).disc.core u = (sub24_parCapBdry S1 C0.hG_eq c).map a :=
        (C0.C_par c).disc.agrees_boundary a
      rw [show capCore (Sum.inr c) u = _ from heq]
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, ?_⟩))
      dsimp only [sub24_parCapBdry]
      cases hc2 : c.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (S1.T c.1.1).stage.toThickened.basisA_subset _ ⟨a, rfl⟩
      · simp only [↓reduceIte]
        exact (S1.T c.1.1).stage.toThickened.basisB_subset _ ⟨a, rfl⟩
  have hCap_lf : LocallyFinite capRange := fun x => by
    obtain ⟨U₁, hU₁, hfin₁⟩ := C0.hM0_lf x
    obtain ⟨U₂, hU₂, hfin₂⟩ := C0.hCpar_lf x
    have hfin₁A : {k : Qv.Q.S.κ |
        (Set.range (sub24_baseCap0 outCaps (k, false)).disc.framing ∩ U₁).Nonempty}.Finite :=
      hfin₁.preimage (f := fun k : Qv.Q.S.κ => (k, false))
        (fun k₁ _ k₂ _ h => congrArg Prod.fst h)
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      ((hfin₁A.image Sum.inl).union (hfin₂.image Sum.inr)).subset ?_⟩
    rintro (k | c) ⟨y, hyR, hy1, hy2⟩
    · left; exact ⟨k, ⟨y, hyR, hy1⟩, rfl⟩
    · right; exact ⟨c, ⟨y, hyR, hy2⟩, rfl⟩
  -- Only finitely many `W i` can meet `capRange d`:
  have hW_meet_fin (d : CapIdx) :
      {i : B.Idx | ((SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D ∩
        capRange d).Nonempty}.Finite := by
    have hfin := B.hShell920_lf.finite_nonempty_inter_compact (hCap_range_cpt d)
    refine hfin.subset fun i ⟨y, hyW, hyR⟩ => ⟨y, ?_, hyR⟩
    have hlt := SD.hW_shell i y hyW
    have hRpos := (extra05_r1SlabClearRadius η_fill).pos
      (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
    change dist _ _ < (9 / 20 : ℝ) * _
    linarith
  -- Step 3: For each `d : CapIdx`, choose `r_bad d < 1/2 ≤ r_max d < 1`:
  have hExists_rads (d : CapIdx) :
      ∃ (r_bad r_max : ℝ),
        0 < r_bad ∧ r_bad < 1 / 2 ∧ 1 / 2 ≤ r_max ∧ r_max < 1 ∧
        -- Self-DPs of `capCore d` lie in `{‖u‖ ≤ r_bad}`:
        (∀ u v : ClosedD2, u ≠ v → capCore d u = capCore d v → ‖(u : Euc 2)‖ ≤ r_bad) ∧
        -- Cross-hits with every OTHER cap (`M_0 α` or `C0.C_par c`) lie in `{‖u‖ ≤ r_bad}`:
        (∀ (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
          (d ≠ Sum.inl α.1 ∨ α.2 = true) →
          capCore d u = (sub24_baseCap0 outCaps α).disc.core v → ‖(u : Euc 2)‖ ≤ r_bad) ∧
        (∀ (c : Sub24ParCapIdx S1) (u v : ClosedD2),
          d ≠ Sum.inr c → capCore d u = (C0.C_par c).disc.core v → ‖(u : Euc 2)‖ ≤ r_bad) ∧
        -- Attached Whitney strips lie in `{‖u‖ ≤ r_bad}`:
        (∀ i : B.Idx, ∀ s t : ℝ, |s| ≤ 1 + B.δ_strip i → |t| ≤ B.δ_strip i →
          ∀ u : ClosedD2, capCore d u = B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
            ‖(u : Euc 2)‖ ≤ r_bad) ∧
        (∀ i : B.Idx, ∀ t s : ℝ, |s| ≤ 1 + B.δ_strip i → |t| ≤ B.δ_strip i →
          ∀ u : ClosedD2, capCore d u = B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
            ‖(u : Euc 2)‖ ≤ r_bad) ∧
        -- Every hit of any `SD.W i` with `capCore d` has EITHER `‖u‖ ≤ r_bad` OR `1/2 ≤ ‖u‖ ≤ r_max`:
        (∀ i : B.Idx, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2,
          (SD.W i).wCore p = capCore d u →
            (‖(u : Euc 2)‖ < 1 / 2 → ‖(u : Euc 2)‖ ≤ r_bad) ∧
            (1 / 2 ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ ≤ r_max)) := by
    -- Build compact set `S_bad ⊆ ball 0 (1/2)` and finite set `S_out ⊆ ball 0 1`:
    let F_M0 : Set (Sub24BaseCapIdx Qv) :=
      {α | (Set.range (sub24_baseCap0 outCaps α).disc.framing ∩ capRange d).Nonempty ∧
        (d ≠ Sum.inl α.1 ∨ α.2 = true)}
    have hFM0_fin : F_M0.Finite :=
      (C0.hM0_lf.finite_nonempty_inter_compact (hCap_range_cpt d)).subset fun _ h => h.1
    let F_par : Set (Sub24ParCapIdx S1) :=
      {c | (Set.range (C0.C_par c).disc.framing ∩ capRange d).Nonempty ∧ d ≠ Sum.inr c}
    have hFpar_fin : F_par.Finite :=
      (C0.hCpar_lf.finite_nonempty_inter_compact (hCap_range_cpt d)).subset fun _ h => h.1
    let S_M0 : Set (Euc 2) :=
      ⋃ α ∈ F_M0, ((↑) : ClosedD2 → Euc 2) ''
        (capCore d ⁻¹' Set.range (sub24_baseCap0 outCaps α).disc.core)
    have hSM0_cpt : IsCompact S_M0 :=
      hFM0_fin.isCompact_biUnion fun α _ =>
        (((isCompact_range (sub24_baseCap0 outCaps α).disc.core.continuous).isClosed.preimage
          (hCap_cont d)).isCompact.image continuous_subtype_val)
    let S_par : Set (Euc 2) :=
      ⋃ c ∈ F_par, ((↑) : ClosedD2 → Euc 2) ''
        (capCore d ⁻¹' Set.range (C0.C_par c).disc.core)
    have hSpar_cpt : IsCompact S_par :=
      hFpar_fin.isCompact_biUnion fun c _ =>
        (((isCompact_range (C0.C_par c).disc.core.continuous).isClosed.preimage
          (hCap_cont d)).isCompact.image continuous_subtype_val)
    let S_dp : Set (Euc 2) :=
      {u : Euc 2 | ∃ x y : ClosedD2, x ≠ y ∧ capCore d x = capCore d y ∧ u = x.1}
    have hSdp_fin : S_dp.Finite := by
      cases d with
      | inl k =>
        refine ((outCaps.capA_finDP k).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
        rintro _ ⟨x, y, hne, hEq, rfl⟩
        exact ⟨(x, y), ⟨hne, hEq⟩, rfl⟩
      | inr c =>
        refine ((C0.hCpar_finDP c).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
        rintro _ ⟨x, y, hne, hEq, rfl⟩
        exact ⟨(x, y), ⟨hne, hEq⟩, rfl⟩
    let S_strip : Set (Euc 2) :=
      match d with
      | Sum.inl k =>
        ⋃ i ∈ {i : B.Idx | B.baseIdx i = (k, false)},
          B.φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + B.δ_strip i ∧ |p 1| ≤ B.δ_strip i}
      | Sum.inr c =>
        ⋃ i ∈ {i : B.Idx | B.parIdx i = c},
          B.φ_G i '' {p : Euc 2 | |p 0| ≤ B.δ_strip i ∧ |p 1| ≤ 1 + B.δ_strip i}
    have hSstrip_cpt : IsCompact S_strip := by
      cases d with
      | inl k =>
        refine (B.hIB_fin (k, false)).isCompact_biUnion fun i _ => ?_
        have hbox : IsCompact {p : Euc 2 | |p 0| ≤ 1 + B.δ_strip i ∧ |p 1| ≤ B.δ_strip i} := by
          refine (isCompact_closedBall (0 : Euc 2) (1 + B.δ_strip i + B.δ_strip i)).of_isClosed_subset
            ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
              (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
            (fun p hp => ?_)
          rw [mem_closedBall_zero_iff]
          have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hδ0 := B.hδs0 i
          have h1 : (p 0) ^ 2 ≤ (1 + B.δ_strip i) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hp.1
          have h2 : (p 1) ^ 2 ≤ (B.δ_strip i) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hp.2
          nlinarith [norm_nonneg p]
        exact hbox.image (B.φ_F i).continuous
      | inr c =>
        refine (B.hIA_fin c).isCompact_biUnion fun i _ => ?_
        have hbox : IsCompact {p : Euc 2 | |p 0| ≤ B.δ_strip i ∧ |p 1| ≤ 1 + B.δ_strip i} := by
          refine (isCompact_closedBall (0 : Euc 2) (B.δ_strip i + (1 + B.δ_strip i))).of_isClosed_subset
            ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
              (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
            (fun p hp => ?_)
          rw [mem_closedBall_zero_iff]
          have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hδ0 := B.hδs0 i
          have h1 : (p 0) ^ 2 ≤ (B.δ_strip i) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hp.1
          have h2 : (p 1) ^ 2 ≤ (1 + B.δ_strip i) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hp.2
          nlinarith [norm_nonneg p]
        exact hbox.image (B.φ_G i).continuous
    let S_Whits : Set (Euc 2) :=
      ⋃ i ∈ {i : B.Idx | ((SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D ∩
        capRange d).Nonempty},
        (fun pu : Euc 2 × ClosedD2 => pu.2.1) ''
          {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (SD.W i).wCore pu.1 = capCore d pu.2}
    have hSWhits_fin : S_Whits.Finite := by
      refine (hW_meet_fin d).biUnion fun i _ => ?_
      cases d with
      | inl k => exact (SD.hFin_M0 i (k, false)).image _
      | inr c => exact (SD.hFin_par i c).image _
    let S_Win : Set (Euc 2) := S_Whits ∩ Metric.ball (0 : Euc 2) (1 / 2)
    let S_Wout : Set (Euc 2) := S_Whits ∩ {u : Euc 2 | 1 / 2 ≤ ‖u‖}
    let S_bad : Set (Euc 2) := S_M0 ∪ S_par ∪ S_dp ∪ S_strip ∪ S_Win
    have hSbad_cpt : IsCompact S_bad :=
      (((hSM0_cpt.union hSpar_cpt).union hSdp_fin.isCompact).union hSstrip_cpt).union
        (hSWhits_fin.subset Set.inter_subset_left).isCompact
    have hSbad_sub : S_bad ⊆ Metric.ball (0 : Euc 2) (1 / 2) := by
      rintro u ((((hM | hP) | hD) | hSt) | hWi)
      · rcases Set.mem_iUnion₂.mp hM with ⟨α, hαF, x, hx, rfl⟩
        rcases hx with ⟨v, hv⟩
        rw [mem_ball_zero_iff]
        cases d with
        | inl k =>
          have hne_pair : ((k, false), x) ≠ (α, v) := fun h => by
            rcases hαF.2 with h1 | h2
            · exact h1 (congrArg (fun p => Sum.inl p.1.1) h)
            · have : (false : Bool) = α.2 := congrArg (fun p => p.1.2) h
              rw [h2] at this; cases this
          exact (C0.hM0_hit_inner (k, false) α x v hne_pair hv.symm).1
        | inr c => exact (C0.hHit_inner c α x v hv.symm).1
      · rcases Set.mem_iUnion₂.mp hP with ⟨c', hc'F, x, hx, rfl⟩
        rcases hx with ⟨v, hv⟩
        rw [mem_ball_zero_iff]
        cases d with
        | inl k => exact (C0.hHit_inner c' (k, false) v x hv).2
        | inr c =>
          have hne : c ≠ c' := fun h => hc'F.2 (by rw [h])
          exact ((C0.hCpar_cross_good c c' hne).1 x v hv.symm).1
      · rcases hD with ⟨x, y, hne, hEq, rfl⟩
        rw [mem_ball_zero_iff]
        cases d with
        | inl k =>
          exact (C0.hM0_hit_inner (k, false) (k, false) x y (fun h => hne (congrArg Prod.snd h)) hEq).1
        | inr c => exact (C0.hCpar_self_inner c x y hne hEq).1
      · cases d with
        | inl k =>
          rcases Set.mem_iUnion₂.mp hSt with ⟨i, _, hi⟩
          exact B.hφF_ball i hi
        | inr c =>
          rcases Set.mem_iUnion₂.mp hSt with ⟨i, _, hi⟩
          exact B.hφG_ball i hi
      · exact hWi.2
    have hSWout_cpt : IsCompact S_Wout := (hSWhits_fin.subset Set.inter_subset_left).isCompact
    have hSWout_sub : S_Wout ⊆ Metric.ball (0 : Euc 2) 1 := by
      rintro u ⟨hWh, _⟩
      rcases Set.mem_iUnion₂.mp hWh with ⟨i, _, ⟨p, x⟩, ⟨hp, hEq⟩, rfl⟩
      rw [mem_ball_zero_iff]
      have hle : ‖(x : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      refine lt_of_le_of_ne hle fun h1 => ?_
      have hmemW : (SD.W i).wCore p ∈ (SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D :=
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (SD.W i).hrW_pos _
            ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩
      exact Set.disjoint_left.mp (SD.W i).disj_K hmemW (hEq ▸ hCap_bdy_sub_obs d x h1)
    obtain ⟨r_bad, hrbad0, hrbad_lt, hrbad_ge⟩ :=
      sub24_exists_rad_lt_of_compact_in_ball (by norm_num : (0 : ℝ) < 1 / 2) hSbad_cpt hSbad_sub
    obtain ⟨r_max0, _, hrmax0_lt, hrmax0_ge⟩ :=
      sub24_exists_rad_lt_of_compact_in_ball zero_lt_one hSWout_cpt hSWout_sub
    let r_max : ℝ := max (1 / 2) r_max0
    refine ⟨r_bad, r_max, hrbad0, hrbad_lt, le_max_left _ _,
      max_lt (by norm_num) hrmax0_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hne hEq
      exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inr ⟨u, v, hne, hEq, rfl⟩)))
    · intro α u v hne hEq
      have hαF : α ∈ F_M0 := ⟨⟨(sub24_baseCap0 outCaps α).disc.core v,
        (sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v, rfl⟩,
        hEq ▸ (by cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩)⟩, hne⟩
      exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_iUnion₂.mpr ⟨α, hαF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
    · intro c u v hne hEq
      have hcF : c ∈ F_par := ⟨⟨(C0.C_par c).disc.core v,
        (C0.C_par c).disc.range_core_subset ⟨v, rfl⟩,
        hEq ▸ (by cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩)⟩, hne⟩
      exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion₂.mpr ⟨c, hcF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
    · intro i s t hs ht u hEq
      have hsh := B.hΦ_sheetF i s t hs ht
      have hball : B.φ_F i (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
        B.hφF_ball i ⟨WithLp.toLp 2 ![s, t], ⟨by simpa using hs, by simpa using ht⟩, rfl⟩
      let v : ClosedD2 := ⟨B.φ_F i (WithLp.toLp 2 ![s, t]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
      have hcore : B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
          (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v := by
        rw [hsh]
        exact (sub24_baseCap0 outCaps (B.baseIdx i)).disc.extMap_eq
          (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hcore] at hEq
      cases d with
      | inl k =>
        by_cases hbi : B.baseIdx i = (k, false)
        · have hcl := B.hF_strip_clean i (k, false) u s t hs ht (hEq.trans hcore.symm)
          refine hrbad_ge u.1 (Or.inl (Or.inr ?_))
          refine Set.mem_iUnion₂.mpr ⟨i, hbi, WithLp.toLp 2 ![s, t],
            ⟨by simpa using hs, by simpa using ht⟩, hcl.2.symm⟩
        · have hne : (Sum.inl k : CapIdx) ≠ Sum.inl (B.baseIdx i).1 ∨ (B.baseIdx i).2 = true := by
            rcases h : B.baseIdx i with ⟨m, b⟩
            cases b
            · left; intro heq; apply hbi; rw [h]; cases heq; rfl
            · right; rfl
          have hαF : B.baseIdx i ∈ F_M0 := ⟨⟨(sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v,
            (sub24_baseCap0 outCaps (B.baseIdx i)).disc.range_core_subset ⟨v, rfl⟩,
            hEq ▸ (sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩⟩, hne⟩
          exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion₂.mpr ⟨B.baseIdx i, hαF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
      | inr c =>
        have hαF : B.baseIdx i ∈ F_M0 := ⟨⟨(sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v,
          (sub24_baseCap0 outCaps (B.baseIdx i)).disc.range_core_subset ⟨v, rfl⟩,
          hEq ▸ (C0.C_par c).disc.range_core_subset ⟨u, rfl⟩⟩, Or.inl (by simp)⟩
        exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inl
          (Set.mem_iUnion₂.mpr ⟨B.baseIdx i, hαF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
    · intro i t s hs ht u hEq
      have hsh := B.hΦ_sheetG i t s hs ht
      have hball : B.φ_G i (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
        B.hφG_ball i ⟨WithLp.toLp 2 ![t, s], ⟨by simpa using ht, by simpa using hs⟩, rfl⟩
      let v : ClosedD2 := ⟨B.φ_G i (WithLp.toLp 2 ![t, s]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
      have hcore : B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
          (C0.C_par (B.parIdx i)).disc.core v := by
        rw [hsh]
        exact (C0.C_par (B.parIdx i)).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hcore] at hEq
      cases d with
      | inl k =>
        have hcF : B.parIdx i ∈ F_par := ⟨⟨(C0.C_par (B.parIdx i)).disc.core v,
          (C0.C_par (B.parIdx i)).disc.range_core_subset ⟨v, rfl⟩,
          hEq ▸ (sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩⟩, by simp⟩
        exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion₂.mpr ⟨B.parIdx i, hcF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
      | inr c =>
        by_cases hpi : B.parIdx i = c
        · have hcl := B.hG_strip_clean_global i c u t s hs ht (hEq.trans hcore.symm)
          refine hrbad_ge u.1 (Or.inl (Or.inr ?_))
          refine Set.mem_iUnion₂.mpr ⟨i, hpi, WithLp.toLp 2 ![t, s],
            ⟨by simpa using ht, by simpa using hs⟩, hcl.2.symm⟩
        · have hcF : B.parIdx i ∈ F_par := ⟨⟨(C0.C_par (B.parIdx i)).disc.core v,
            (C0.C_par (B.parIdx i)).disc.range_core_subset ⟨v, rfl⟩,
            hEq ▸ (C0.C_par c).disc.range_core_subset ⟨u, rfl⟩⟩, fun h => hpi (Sum.inr.inj h).symm⟩
          exact hrbad_ge u.1 (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion₂.mpr ⟨B.parIdx i, hcF, u, ⟨v, hEq.symm⟩, rfl⟩)))))
    · intro i p hp u hEq
      have hi_meet : ((SD.W i).Ψ_W '' Metric.thickening (SD.W i).r_W parabLens4D ∩
          capRange d).Nonempty := by
        refine ⟨(SD.W i).wCore p, ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (SD.W i).hrW_pos _
            ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ?_⟩
        rw [hEq]; cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩
      have hu_Wh : u.1 ∈ S_Whits := Set.mem_iUnion₂.mpr ⟨i, hi_meet, (p, u), ⟨hp, hEq⟩, rfl⟩
      exact ⟨fun hlt => hrbad_ge u.1 (Or.inr ⟨hu_Wh, mem_ball_zero_iff.mpr hlt⟩),
        fun hge => (hrmax0_ge u.1 ⟨hu_Wh, hge⟩).trans (le_max_right _ _)⟩
  choose r_bad r_max hrbad0 hrbad_lt hrmax_ge hrmax_lt
    hDP_bad hCrossM0_bad hCrossPar_bad hStripF_bad hStripG_bad hWhit_rads using hExists_rads
  -- Define clean nested radii `r_bad < r0 < r_lo < r_in < 1/2 ≤ r_max < r_hi < r1 < 1`:
  let r0 (d : CapIdx) : ℝ := (r_bad d + 1 / 2) / 2
  let r_lo (d : CapIdx) : ℝ := (r0 d + 1 / 2) / 2
  let r_in (d : CapIdx) : ℝ := (r_lo d + 1 / 2) / 2
  let r_hi (d : CapIdx) : ℝ := (r_max d + 1) / 2
  let r1 (d : CapIdx) : ℝ := (r_hi d + 1) / 2
  have hr_bad_lt_r0 (d : CapIdx) : r_bad d < r0 d := by dsimp only [r0]; linarith [hrbad_lt d]
  have hr0_lt_rlo (d : CapIdx) : r0 d < r_lo d := by dsimp only [r_lo, r0]; linarith [hrbad_lt d]
  have hrlo_lt_rin (d : CapIdx) : r_lo d < r_in d := by dsimp only [r_in, r_lo, r0]; linarith [hrbad_lt d]
  have hrin_lt_half (d : CapIdx) : r_in d < 1 / 2 := by dsimp only [r_in, r_lo, r0]; linarith [hrbad_lt d]
  have hrmax_lt_rhi (d : CapIdx) : r_max d < r_hi d := by dsimp only [r_hi]; linarith [hrmax_lt d]
  have hrhi_lt_r1 (d : CapIdx) : r_hi d < r1 d := by dsimp only [r1, r_hi]; linarith [hrmax_lt d]
  have hr1_lt_one (d : CapIdx) : r1 d < 1 := by dsimp only [r1, r_hi]; linarith [hrmax_lt d]
  -- Step 4: Compact pairwise-disjoint outer annuli `K_d` and pairwise-disjoint open neighborhoods `U_d`:
  let K_ann (d : CapIdx) : Set M :=
    capCore d '' {u : ClosedD2 | r_lo d ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_hi d}
  have hKann_sub_range (d : CapIdx) : K_ann d ⊆ capRange d := by
    rintro _ ⟨u, _, rfl⟩; cases d <;> exact FramedImmersedDisc.range_core_subset _ ⟨u, rfl⟩
  have hKann_cpt (d : CapIdx) : IsCompact (K_ann d) :=
    (sub24_compact_annulus_closedD2 (r_lo d) (r_hi d)).image (hCap_cont d)
  have hKann_ne (d : CapIdx) : (K_ann d).Nonempty := by
    have hnorm_half : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
    let u₀ : ClosedD2 := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], by
      rw [mem_closedBall_zero_iff, hnorm_half]; norm_num⟩
    have hu₀ : ‖(u₀ : Euc 2)‖ = 1 / 2 := hnorm_half
    exact ⟨capCore d u₀, u₀, ⟨by rw [hu₀]; linarith [hrlo_lt_rin d, hrin_lt_half d],
      by rw [hu₀]; linarith [hrmax_ge d, hrmax_lt_rhi d]⟩, rfl⟩
  have hKann_pw : Pairwise (Disjoint on K_ann) := by
    intro d₁ d₂ hne
    change Disjoint (K_ann d₁) (K_ann d₂)
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, _, hEq⟩
    cases d₂ with
    | inl k₂ =>
      have hbad := hCrossM0_bad d₁ (k₂, false) u₁ u₂ (Or.inl hne) hEq.symm
      linarith [hu₁.1, hr_bad_lt_r0 d₁, hr0_lt_rlo d₁]
    | inr c₂ =>
      have hbad := hCrossPar_bad d₁ c₂ u₁ u₂ hne hEq.symm
      linarith [hu₁.1, hr_bad_lt_r0 d₁, hr0_lt_rlo d₁]
  obtain ⟨U₀, hU0_open, hKann_U0, hU0_pw⟩ :=
    sub24_pairwise_disj_open_nhds_of_lf_compact (hCap_lf.subset hKann_sub_range)
      hKann_cpt hKann_ne hKann_pw
  -- Shrink each `U₀ d` to avoid `s24cStage1Obs`, all `M_B0`, all other caps, and `A_avoid d`:
  let Obs_M_all (d : CapIdx) : Set M :=
    s24cStage1Obs Qv hLift S1 K_par ∪
    (⋃ α : {α : Sub24BaseCapIdx Qv // d ≠ Sum.inl α.1 ∨ α.2 = true},
      Set.range (sub24_baseCap0 outCaps α.1).disc.core) ∪
    (⋃ c : {c : Sub24ParCapIdx S1 // d ≠ Sum.inr c}, Set.range (C0.C_par c.1).disc.core) ∪
    (capCore d '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r0 d ∨ r1 d ≤ ‖(u : Euc 2)‖})
  have hObs_cl (d : CapIdx) : IsClosed (Obs_M_all d) := by
    refine (((s24cStage1Obs_isClosed Qv hLift hFull S1 hKpar_cl).union ?_).union ?_).union ?_
    · exact ((C0.hM0_lf.subset fun α => (sub24_baseCap0 outCaps α).disc.range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun α =>
          (isCompact_range (sub24_baseCap0 outCaps α.1).disc.core.continuous).isClosed
    · exact ((C0.hCpar_lf.subset fun c => (C0.C_par c).disc.range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun c =>
          (isCompact_range (C0.C_par c.1).disc.core.continuous).isClosed
    · exact (((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).union
        (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))).isCompact.image
        (hCap_cont d)).isClosed
  let U_d (d : CapIdx) : Set M := U₀ d \ Obs_M_all d
  have hUd_open (d : CapIdx) : IsOpen (U_d d) := (hU0_open d).sdiff (hObs_cl d)
  have hUd_pw : Pairwise (Disjoint on U_d) :=
    fun d₁ d₂ hne => (hU0_pw hne).mono Set.sdiff_subset Set.sdiff_subset
  have hKann_Ud (d : CapIdx) : K_ann d ⊆ U_d d := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hKann_U0 d ⟨u, hu, rfl⟩, ?_⟩
    have hrlo_gt : r_bad d < r_lo d := (hr_bad_lt_r0 d).trans (hr0_lt_rlo d)
    have hrhi_lt : r_hi d < 1 := (hrhi_lt_r1 d).trans (hr1_lt_one d)
    rintro (((hS1 | hM) | hP) | ⟨u', hu', hEq⟩)
    · exact Set.disjoint_left.mp (hCap_open_clear_obs d)
        ⟨u, mem_ball_zero_iff.mpr (hu.2.trans_lt hrhi_lt), rfl⟩ hS1
    · rcases Set.mem_iUnion.mp hM with ⟨⟨α, hαne⟩, v, hv⟩
      have := hCrossM0_bad d α u v hαne hv.symm; linarith [hu.1]
    · rcases Set.mem_iUnion.mp hP with ⟨⟨c, hcne⟩, v, hv⟩
      have := hCrossPar_bad d c u v hcne hv.symm; linarith [hu.1]
    · by_cases hu_eq : u = u'
      · subst hu_eq
        rcases hu' with hle | hge
        · linarith [hu.1, hr0_lt_rlo d]
        · linarith [hu.2, hrhi_lt_r1 d]
      · have := hDP_bad d u u' hu_eq hEq.symm; linarith [hu.1]
  -- Step 5: Build per-cap pull-in diffeomorphisms `(Ψ_d, g_d, C_d)` with `C_d ⊆ U_d d`:
  have hExists_pull (d : CapIdx) :
      ∃ (Ψ_d : SmoothDiffeo4D M) (g_d : SmoothEucDiffeo 2) (C_d : Set M),
        IsCompact C_d ∧ C_d ⊆ U_d d ∧ C_d ⊆ capRange d ∧
        (∀ x, x ∉ C_d → Ψ_d x = x) ∧
        (∀ u : ClosedD2, ∃ gu : ClosedD2, gu.1 = g_d.toEquiv u.1 ∧
          Ψ_d (capCore d u) = capCore d gu) ∧
        (∀ u : Euc 2, ‖u‖ ≤ r_lo d ∨ r_hi d ≤ ‖u‖ → g_d.toEquiv u = u) ∧
        (∀ u : Euc 2, ‖u‖ ≤ r_max d → ‖g_d.toEquiv u‖ < 1 / 2) ∧
        (∀ u : Euc 2, ‖g_d.toEquiv u‖ ≤ ‖u‖) := by
    let U_ann4 : Set Euc4 :=
      {z : Euc4 | r_bad d < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1}
    have hUann4_open : IsOpen U_ann4 :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hUann4_bij : ∀ z ∈ U_ann4,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (capExt d z) ∘ capExt d) z) := by
      intro z hz
      let p : StandardHandle :=
        (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
         ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      simpa [hpz] using hCap_ext_bij d p
    let K_big : Set Euc4 :=
      (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' {u : Euc 2 | r0 d ≤ ‖u‖ ∧ ‖u‖ ≤ r1 d}
    have hKbig_cpt : IsCompact K_big :=
      (sub24_compact_norm_annulus_euc2 (r0 d) (r1 d)).image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hKbig_sub : K_big ⊆ U_ann4 := by
      rintro _ ⟨u, hu, rfl⟩
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨?_, ?_, ?_⟩
      · change r_bad d < ‖euc4FstCLM (euc2ProdToEuc4 (u, 0))‖; rw [hf]; linarith [hu.1, hr_bad_lt_r0 d]
      · change ‖euc4FstCLM (euc2ProdToEuc4 (u, 0))‖ < 1; rw [hf]; linarith [hu.2, hr1_lt_one d]
      · change ‖euc4SndCLM (euc2ProdToEuc4 (u, 0))‖ < 1; rw [hs, norm_zero]; norm_num
    have hKbig_inj : Set.InjOn (capExt d) K_big := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
      have h1 : ‖u₁‖ ≤ 1 := hu₁.2.trans (hr1_lt_one d).le
      have h2 : ‖u₂‖ ≤ 1 := hu₂.2.trans (hr1_lt_one d).le
      let x₁ : ClosedD2 := ⟨u₁, mem_closedBall_zero_iff.mpr h1⟩
      let x₂ : ClosedD2 := ⟨u₂, mem_closedBall_zero_iff.mpr h2⟩
      rw [hCap_ext_eq_core d x₁, hCap_ext_eq_core d x₂] at hEq
      by_cases hx : x₁ = x₂
      · have hu_eq : u₁ = u₂ := congrArg Subtype.val hx
        rw [hu_eq]
      · have hbad := hDP_bad d x₁ x₂ hx hEq
        linarith [hu₁.1, hr_bad_lt_r0 d]
    obtain ⟨V, hV_open, hKbig_V, hV_Uann, hV_inj⟩ :=
      sub24_open_injOn_of_compact_regular hUann4_open hKbig_cpt hKbig_sub
        (hCap_ext_cd d).contMDiffOn hUann4_bij hKbig_inj
    -- Find `0 < ρ_n < 1` so `K_supp := {r_lo ≤ ‖u‖ ≤ r_hi} × closedBall 0 ρ_n ⊆ V ∩ capExt ⁻¹' U_d`:
    let W_open : Set (Euc 2 × Euc 2) :=
      euc2ProdToEuc4 ⁻¹' (V ∩ capExt d ⁻¹' U_d d)
    have hWopen_open : IsOpen W_open :=
      (hV_open.inter ((hUd_open d).preimage (hCap_ext_cd d).continuous)).preimage
        euc2ProdToEuc4CLM.continuous
    let A_mid : Set (Euc 2) := {u : Euc 2 | r_lo d ≤ ‖u‖ ∧ ‖u‖ ≤ r_hi d}
    have hAmid_sub : A_mid ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ W_open := by
      rintro ⟨u, w⟩ ⟨hu, hw⟩
      rw [Set.mem_singleton_iff] at hw; subst hw
      have hu1 : ‖u‖ ≤ 1 := hu.2.trans ((hrhi_lt_r1 d).trans (hr1_lt_one d)).le
      refine ⟨hKbig_V ⟨u, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · linarith [hu.1, hr0_lt_rlo d]
      · linarith [hu.2, hrhi_lt_r1 d]
      · let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
        change capExt d (euc2ProdToEuc4 (x.1, 0)) ∈ U_d d
        rw [hCap_ext_eq_core d x]
        exact hKann_Ud d ⟨x, hu, rfl⟩
    obtain ⟨V₁, V₂, _, hV2_open, hAV1, h0V2, hAV2⟩ :=
      generalized_tube_lemma (sub24_compact_norm_annulus_euc2 (r_lo d) (r_hi d))
        isCompact_singleton hWopen_open hAmid_sub
    obtain ⟨δ_n, hδn0, hδn_sub⟩ := Metric.isOpen_iff.mp hV2_open (0 : Euc 2) (h0V2 rfl)
    let ρ_n : ℝ := min (δ_n / 2) (1 / 2)
    have hρn0 : 0 < ρ_n := lt_min (half_pos hδn0) (by norm_num)
    have hρn_lt1 : ρ_n < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let B_dom : Set Euc4 :=
      {z : Euc4 | r_lo d < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < r_hi d ∧ ‖euc4SndCLM z‖ < ρ_n}
    let K_supp : Set Euc4 :=
      {z : Euc4 | r_lo d ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ r_hi d ∧ ‖euc4SndCLM z‖ ≤ ρ_n}
    have hB_open : IsOpen B_dom :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hKsupp_cpt : IsCompact K_supp := by
      have hEq : K_supp = euc2ProdToEuc4 '' (A_mid ×ˢ Metric.closedBall (0 : Euc 2) ρ_n) := by
        ext z; constructor
        · intro hz
          refine ⟨(euc4FstCLM z, euc4SndCLM z), ⟨⟨hz.1, hz.2.1⟩, mem_closedBall_zero_iff.mpr hz.2.2⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
          have hf : euc4FstCLM (euc2ProdToEuc4 (u, w)) = u := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs : euc4SndCLM (euc2ProdToEuc4 (u, w)) = w := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          change r_lo d ≤ ‖euc4FstCLM (euc2ProdToEuc4 (u, w))‖ ∧
            ‖euc4FstCLM (euc2ProdToEuc4 (u, w))‖ ≤ r_hi d ∧
            ‖euc4SndCLM (euc2ProdToEuc4 (u, w))‖ ≤ ρ_n
          rw [hf, hs]; exact ⟨hu.1, hu.2, mem_closedBall_zero_iff.mp hw⟩
      rw [hEq]
      exact ((sub24_compact_norm_annulus_euc2 (r_lo d) (r_hi d)).prod
        (isCompact_closedBall (0 : Euc 2) ρ_n)).image euc2ProdToEuc4CLM.continuous
    have hBK : B_dom ⊆ K_supp := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have hKsupp_V : K_supp ⊆ V := fun z hz => by
      have h1 : (euc4FstCLM z, euc4SndCLM z) ∈ V₁ ×ˢ V₂ :=
        ⟨hAV1 ⟨hz.1, hz.2.1⟩, hδn_sub (mem_ball_zero_iff.mpr
          (hz.2.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδn0))))⟩
      have h2 := hAV2 h1
      change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) ∈ V ∩ capExt d ⁻¹' U_d d at h2
      have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [hz_eq] at h2
      exact h2.1
    have hKsupp_Ud : capExt d '' K_supp ⊆ U_d d := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 : (euc4FstCLM z, euc4SndCLM z) ∈ V₁ ×ˢ V₂ :=
        ⟨hAV1 ⟨hz.1, hz.2.1⟩, hδn_sub (mem_ball_zero_iff.mpr
          (hz.2.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδn0))))⟩
      have h2 := hAV2 h1
      change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) ∈ V ∩ capExt d ⁻¹' U_d d at h2
      have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [hz_eq] at h2
      exact h2.2
    have hKsupp_range : capExt d '' K_supp ⊆ capRange d := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 : ‖euc4FstCLM z‖ ≤ 1 := hz.2.1.trans ((hrhi_lt_r1 d).trans (hr1_lt_one d)).le
      let p : StandardHandle :=
        (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1⟩,
         ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr (hz.2.2.trans hρn_lt1.le)⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [← hpz]; exact hCap_ext_mem_range d p
    -- Build 4D radial annulus pull-in `Ξ_d` and lift via `SwarmV5.exists_smoothDiffeo4D_of_compact_supported`:
    obtain ⟨Ξ_d, g_d, _, hΞ_supp, hΞ_zero, hg_supp, hg_pull, hg_norm⟩ :=
      sub24_exists_annulusRadialPullIn4D
        (lt_trans (lt_trans (hrbad0 d) (hr_bad_lt_r0 d)) (hr0_lt_rlo d))
        (hrlo_lt_rin d)
        (hrin_lt_half d)
        (hrmax_ge d)
        (hrmax_lt_rhi d)
        hρn0
    have hΞ_id_out : ∀ z, z ∉ B_dom → Ξ_d.toEquiv z = z := fun z hz => by
      apply hΞ_supp z
      by_contra hnot
      push Not at hnot
      exact hz ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    obtain ⟨Ψ_d, hΨ_on, hΨ_out, _⟩ := SwarmV5.exists_smoothDiffeo4D_of_compact_supported
      hV_open hB_open hKsupp_cpt hBK hKsupp_V
      (hCap_ext_cd d).contMDiffOn (fun z hz => hUann4_bij z (hV_Uann hz)) hV_inj Ξ_d hΞ_id_out
    let C_d : Set M := capExt d '' K_supp
    refine ⟨Ψ_d, g_d, C_d, hKsupp_cpt.image (hCap_ext_cd d).continuous, hKsupp_Ud, hKsupp_range,
      fun x hx => hΨ_out x (fun hB => hx (Set.image_mono hBK hB)), ?_, hg_supp, hg_pull, hg_norm⟩
    intro u
    let gu : ClosedD2 :=
      ⟨g_d.toEquiv u.1, mem_closedBall_zero_iff.mpr
        ((hg_norm u.1).trans (mem_closedBall_zero_iff.mp u.2))⟩
    refine ⟨gu, rfl, ?_⟩
    by_cases hmid : r_lo d ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_hi d
    · have hzK : euc2ProdToEuc4 (u.1, 0) ∈ K_supp := by
        have hf : euc4FstCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = u.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).1 = u.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change r_lo d ≤ ‖euc4FstCLM (euc2ProdToEuc4 (u.1, 0))‖ ∧
          ‖euc4FstCLM (euc2ProdToEuc4 (u.1, 0))‖ ≤ r_hi d ∧
          ‖euc4SndCLM (euc2ProdToEuc4 (u.1, 0))‖ ≤ ρ_n
        rw [hf, hs, norm_zero]; exact ⟨hmid.1, hmid.2, hρn0.le⟩
      rw [← hCap_ext_eq_core d u, hΨ_on _ hzK, hΞ_zero u.1]
      exact hCap_ext_eq_core d gu
    · have hgu_eq : gu = u := Subtype.ext (hg_supp u.1 (by
        by_contra hnot; push Not at hnot; exact hmid ⟨hnot.1.le, hnot.2.le⟩))
      rw [hgu_eq]
      apply hΨ_out
      rintro ⟨z, hzB, hzEq⟩
      by_cases h01 : r0 d ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r1 d
      · have huV : euc2ProdToEuc4 (u.1, 0) ∈ V := hKbig_V ⟨u.1, h01, rfl⟩
        have hzEq' : capExt d z = capExt d (euc2ProdToEuc4 (u.1, 0)) :=
          hzEq.trans (hCap_ext_eq_core d u).symm
        have hz_eq := hV_inj (hKsupp_V (hBK hzB)) huV hzEq'
        have hf := congrArg euc4FstCLM hz_eq
        have hfu : euc4FstCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = u.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).1 = u.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hfu] at hf
        exact hmid ⟨hf ▸ hzB.1.le, hf ▸ hzB.2.1.le⟩
      · have hnot01 : ‖(u : Euc 2)‖ ≤ r0 d ∨ r1 d ≤ ‖(u : Euc 2)‖ := by
          by_contra hnot; push Not at hnot; exact h01 ⟨hnot.1.le, hnot.2.le⟩
        have hmemU : capCore d u ∈ U_d d := hzEq ▸ hKsupp_Ud ⟨z, hBK hzB, rfl⟩
        exact hmemU.2 (Or.inr ⟨u, hnot01, rfl⟩)
  choose Ψ_d g_d C_d hCd_cpt hCd_Ud hCd_range hΨd_fix hΨd_core hgd_supp hgd_pull hgd_norm
    using hExists_pull
  -- Step 6: Glue ALL `Ψ_d` simultaneously into ONE global `Ψ_all : SmoothDiffeo4D M`:
  obtain ⟨Ψ_all, hΨall_U, hΨall_out, hΨall_move⟩ :=
    sub24_glue_disjoint_smoothDiffeo4D hUd_open hCd_cpt hCd_Ud hUd_pw
      (hCap_lf.subset hCd_range) Ψ_d hΨd_fix
  -- Key pointwise properties of `Ψ_all`:
  have hΨall_fix_stage1Obs : ∀ x ∈ s24cStage1Obs Qv hLift S1 K_par, Ψ_all x = x := fun x hx =>
    hΨall_out x fun hmem => by
      rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      exact (hCd_Ud d hd).2 (Or.inl (Or.inl (Or.inl hx)))
  have hΨall_fix_whit : ∀ l x, x ∈ Set.range (Qv.Q.S.whitney l).core → Ψ_all x = x := fun l x hx =>
    hΨall_out x fun hmem => by
      rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      exact Set.disjoint_left.mp (hCap_disj_whit d l) (hCd_range d hd) hx
  have hΨall_fix_M_B0 : ∀ k x, x ∈ Set.range (sub24_baseCap0 outCaps (k, true)).disc.core →
      Ψ_all x = x := fun k x hx =>
    hΨall_out x fun hmem => by
      rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      exact (hCd_Ud d hd).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(k, true), Or.inr rfl⟩, hx⟩))))
  have hΨall_fix_M_B0_nhds : ∀ k (v : ClosedD2),
      (Ψ_all ∘ discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc) =ᶠ[𝓝 v.1]
        discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc := by
    intro k v
    have hC_cl : IsClosed (⋃ d, C_d d) :=
      (hCap_lf.subset hCd_range).isClosed_iUnion fun d => (hCd_cpt d).isClosed
    have hnot : discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc v.1 ∉ ⋃ d, C_d d := by
      rintro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      have hcore : discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc v.1 =
          (sub24_baseCap0 outCaps (k, true)).disc.core v :=
        (sub24_baseCap0 outCaps (k, true)).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact (hCd_Ud d hd).2 (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨⟨(k, true), Or.inr rfl⟩, v, hcore.symm⟩))))
    have hcd : Continuous (discCoreMap4D (sub24_baseCap0 outCaps (k, true)).disc) :=
      ((sub24_baseCap0 outCaps (k, true)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    filter_upwards [(hC_cl.isOpen_compl.preimage hcd).mem_nhds hnot] with w hw
    exact hΨall_out _ hw
  have hΨall_capCore (d : CapIdx) (u : ClosedD2) :
      ∃ gu : ClosedD2, gu.1 = (g_d d).toEquiv u.1 ∧ Ψ_all (capCore d u) = capCore d gu := by
    obtain ⟨gu, hgu1, hgu_eq⟩ := hΨd_core d u
    refine ⟨gu, hgu1, ?_⟩
    by_cases hmem : capCore d u ∈ C_d d
    · rw [hΨall_U d _ (hCd_Ud d hmem)]; exact hgu_eq
    · have hnot : capCore d u ∉ ⋃ d', C_d d' := by
        rintro hU; rcases Set.mem_iUnion.mp hU with ⟨d', hd'⟩
        by_cases hdd' : d' = d
        · subst hdd'; exact hmem hd'
        · have hU' := hCd_Ud d' hd'
          cases d with
          | inl k =>
            exact hU'.2 (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨⟨(k, false), Or.inl hdd'⟩, u, rfl⟩))))
          | inr c =>
            exact hU'.2 (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨⟨c, hdd'⟩, u, rfl⟩)))
      rw [hΨall_out _ hnot, ← hΨd_fix d _ hmem, hgu_eq]
  have hΨall_capCore_inv (d : CapIdx) (v : ClosedD2) :
      ∃ u : ClosedD2, u.1 = (g_d d).toEquiv.symm v.1 ∧
        Ψ_all (capCore d u) = capCore d v := by
    have hv_norm : ‖(g_d d).toEquiv.symm v.1‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hhi : r_hi d ≤ ‖(g_d d).toEquiv.symm v.1‖ :=
        ((hrhi_lt_r1 d).trans (hr1_lt_one d)).le.trans hgt.le
      have hfix := hgd_supp d _ (Or.inr hhi)
      rw [(g_d d).toEquiv.apply_symm_apply] at hfix
      have hv1 : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      rw [hfix] at hv1
      linarith
    let u : ClosedD2 := ⟨(g_d d).toEquiv.symm v.1, mem_closedBall_zero_iff.mpr hv_norm⟩
    obtain ⟨gu, hgu1, hgu_eq⟩ := hΨall_capCore d u
    have hguv : gu = v := Subtype.ext (by rw [hgu1]; exact (g_d d).toEquiv.apply_symm_apply v.1)
    exact ⟨u, rfl, hguv ▸ hgu_eq⟩
  -- Local congruence `Ψ_all ∘ capCoreMap d ∘ (g_d d).symm = capCoreMap d` on `OpenD2`:
  have hΨall_capCoreMap_nhds (d : CapIdx) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ < 1) :
      (Ψ_all ∘ capCoreMap d ∘ (g_d d).toEquiv.symm) =ᶠ[𝓝 v.1] capCoreMap d := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)] with w hw
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw1⟩
    obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv d wD
    have hcm_u : capCoreMap d ((g_d d).toEquiv.symm w) = capCore d u := by
      rw [← hu1]
      cases d with
      | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      | inr c => exact (C0.C_par c).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcm_w : capCoreMap d w = capCore d wD := by
      cases d with
      | inl k => exact (sub24_baseCap0 outCaps (k, false)).disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)
      | inr c => exact (C0.C_par c).disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)
    change Ψ_all (capCoreMap d ((g_d d).toEquiv.symm w)) = capCoreMap d w
    rw [hcm_u, hcm_w, hu_eq]
  -- `Ψ_all` fixes every `parabSheetF` and `parabSheetG` strip pointwise:
  have hΨall_fix_Fstrip (i : B.Idx) (s t : ℝ) (hs : |s| ≤ 1 + B.δ_strip i) (ht : |t| ≤ B.δ_strip i) :
      Ψ_all (B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))) =
        B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) := by
    apply hΨall_out
    rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
    have hball : B.φ_F i (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
      B.hφF_ball i ⟨WithLp.toLp 2 ![s, t], ⟨by simpa using hs, by simpa using ht⟩, rfl⟩
    let v : ClosedD2 := ⟨B.φ_F i (WithLp.toLp 2 ![s, t]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
    have hcore : B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
        (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core v := by
      rw [B.hΦ_sheetF i s t hs ht]
      exact (sub24_baseCap0 outCaps (B.baseIdx i)).disc.extMap_eq
        (v, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hU := hCd_Ud d hd
    by_cases hbi : d = Sum.inl (B.baseIdx i).1 ∧ (B.baseIdx i).2 = false
    · rcases hbi with ⟨hd_eq, hb_eq⟩
      have hbad := hStripF_bad d i s t hs ht v (by
        rw [hcore, hd_eq]
        change (sub24_baseCap0 outCaps ((B.baseIdx i).1, false)).disc.core v = _
        have : ((B.baseIdx i).1, false) = B.baseIdx i := Prod.ext rfl hb_eq.symm
        rw [this])
      have hv_r0 : ‖(v : Euc 2)‖ ≤ r0 d := by
        dsimp only [r0]; linarith [hrbad_lt d]
      exact hU.2 (Or.inr ⟨v, Or.inl hv_r0, by
        rw [hcore, hd_eq]
        change (sub24_baseCap0 outCaps ((B.baseIdx i).1, false)).disc.core v = _
        have : ((B.baseIdx i).1, false) = B.baseIdx i := Prod.ext rfl hb_eq.symm
        rw [this]⟩)
    · have hne : d ≠ Sum.inl (B.baseIdx i).1 ∨ (B.baseIdx i).2 = true := by
        by_cases h1 : d = Sum.inl (B.baseIdx i).1
        · right; cases hb : (B.baseIdx i).2
          · exact False.elim (hbi ⟨h1, hb⟩)
          · rfl
        · exact Or.inl h1
      exact hU.2 (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨⟨B.baseIdx i, hne⟩, v, hcore.symm⟩))))
  have hΨall_fix_Gstrip (i : B.Idx) (t s : ℝ) (hs : |s| ≤ 1 + B.δ_strip i) (ht : |t| ≤ B.δ_strip i) :
      Ψ_all (B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))) =
        B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) := by
    apply hΨall_out
    rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
    have hball : B.φ_G i (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
      B.hφG_ball i ⟨WithLp.toLp 2 ![t, s], ⟨by simpa using ht, by simpa using hs⟩, rfl⟩
    let v : ClosedD2 := ⟨B.φ_G i (WithLp.toLp 2 ![t, s]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)⟩
    have hcore : B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
        (C0.C_par (B.parIdx i)).disc.core v := by
      rw [B.hΦ_sheetG i t s hs ht]
      exact (C0.C_par (B.parIdx i)).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hU := hCd_Ud d hd
    by_cases hpi : d = Sum.inr (B.parIdx i)
    · have hbad := hStripG_bad d i t s hs ht v (by rw [hcore, hpi]; rfl)
      have hv_r0 : ‖(v : Euc 2)‖ ≤ r0 d := by
        dsimp only [r0]; linarith [hrbad_lt d]
      exact hU.2 (Or.inr ⟨v, Or.inl hv_r0, by rw [hcore, hpi]; rfl⟩)
    · exact hU.2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨B.parIdx i, hpi⟩, v, hcore.symm⟩)))
  -- Step 7: Shell bound `< (9/20) * R_W` for `Ψ_all ∘ (W0 i).Ψ_W` (NEVER compounds!):
  have hWnew_shell (i : B.Idx) :
      ∀ y ∈ (Ψ_all ∘ (W0 i).Ψ_W) '' Metric.thickening (W0 i).r_W parabLens4D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
          (9 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) := by
    rintro _ ⟨z, hz, rfl⟩
    set p₀ := (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
    set R := extra05_r1SlabClearRadius η_fill (r p₀)
    have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
    have hy0 : dist (r p₀) (r ((W0 i).Ψ_W z)) < (2 / 5 : ℝ) * R :=
      SD.hW_shell i _ (hW0_sub i ⟨z, hz, rfl⟩)
    rcases hΨall_move ((W0 i).Ψ_W z) with hfix | ⟨d, hxC, hΨC⟩
    · change dist (r p₀) (r (Ψ_all ((W0 i).Ψ_W z))) < (9 / 20 : ℝ) * R
      rw [hfix]; linarith
    · change dist (r p₀) (r (Ψ_all ((W0 i).Ψ_W z))) < (9 / 20 : ℝ) * R
      have hη1 := s24c_r1SlabClear_le_of_shell hy0
      have hd12 : dist (r ((W0 i).Ψ_W z)) (r (Ψ_all ((W0 i).Ψ_W z))) <
          extra05_r1SlabClearRadius η_fill (r ((W0 i).Ψ_W z)) / 144 := by
        have h := hCap_small d _ (hCd_range d hxC) _ (hCd_range d hΨC)
        rwa [s24c_r1PreSlab2_eq_div] at h
      have htri := dist_triangle (r p₀) (r ((W0 i).Ψ_W z)) (r (Ψ_all ((W0 i).Ψ_W z)))
      linarith
  -- Step 8: Package `W_new i` via `sub24_whitney_postcompose_global` and verify every invariant:
  let W_new (i : B.Idx) : FramedWhitneyDiscOnCollar4D r (extra05_r1SlabClearRadius η_fill)
      (s24cStage1Obs Qv hLift S1 K_par) (SD.ρ' i) (Ψ_all ∘ SD.Φ' i) :=
    sub24_whitney_postcompose_global (W0 i) Ψ_all hΨall_fix_stage1Obs
      ((sub24_shell920_hasControlDiameter ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))).mono
        (fun y hy => hWnew_shell i y hy))
  have hWnew_core (i : B.Idx) (p : Euc 2) : (W_new i).wCore p = Ψ_all ((SD.W i).wCore p) := rfl
  -- Helper: `W0 i` core smoothness on an open neighborhood of `parabLens2D`:
  have hW_core_sm (i : B.Idx) (p : Euc 2) (hp : p ∈ parabLens2D) :
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (SD.W i).wCore p :=
    (SD.W i).exists_open_smooth_core.choose_spec.2.2.contMDiffAt
      ((SD.W i).exists_open_smooth_core.choose_spec.1.mem_nhds
        ((SD.W i).exists_open_smooth_core.choose_spec.2.1 hp))
  have hCap_coreMap_sm (d : CapIdx) (u : Euc 2) :
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (capCoreMap d) u := by
    cases d with
    | inl k =>
      exact ((sub24_baseCap0 outCaps (k, false)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff) u
    | inr c =>
      exact ((C0.C_par c).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff) u
  have hM0_coreMap_sm (α : Sub24BaseCapIdx Qv) (u : Euc 2) :
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (sub24_baseCap0 outCaps α).disc) u :=
    ((sub24_baseCap0 outCaps α).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff) u
  refine ⟨{
    ρ' := SD.ρ'
    Φ' := fun i => Ψ_all ∘ SD.Φ' i
    W := W_new
    hρ'0 := SD.hρ'0
    hρ'1 := SD.hρ'1
    hΦ'_sm := fun i => Ψ_all.contMDiff_fwd.comp_contMDiffOn (SD.hΦ'_sm i)
    hΦ'_inj := fun i x hx y hy hEq => SD.hΦ'_inj i hx hy (Ψ_all.injective hEq)
    hΦ'_bij := fun i z hz => Ψ_all.bijective_fderiv_comp
      ((SD.hΦ'_sm i).contMDiffAt (Metric.isOpen_thickening.mem_nhds hz)) (SD.hΦ'_bij i z hz)
    hCol_pw := fun i j hne => by
      change Disjoint _ _
      rw [Set.image_comp, Set.image_comp, Set.disjoint_left]
      have hd := (B.hCol_bdry_pw hne).mono
        ((SD.hCol_sub i).trans (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _)))
        ((SD.hCol_sub j).trans (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi j).le _)))
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h2⟩
      exact Set.disjoint_left.mp hd hx ((Ψ_all.injective h2.symm) ▸ hy)
    hCol_disj_stage1Obs := fun i => by
      rw [Set.image_comp, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hObs
      have hx' : x ∈ s24cStage1Obs Qv hLift S1 K_par :=
        (Ψ_all.injective (hΨall_fix_stage1Obs _ hObs).symm) ▸ hObs
      have hsub_obs : s24cStage1Obs Qv hLift S1 K_par ⊆
          s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
        rintro y ((((hV | hC) | hP) | hT) | hL)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hV)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hC)))
        · exact Or.inl (Or.inl (Or.inr (hKpar_sub hP)))
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hL
      exact Set.disjoint_left.mp (B.hCol_disj_stage1Obs i)
        (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _) (SD.hCol_sub i hx))
        (hsub_obs hx')
    hCol_disj_whitney := fun i l => by
      rw [Set.image_comp, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hW
      have hx' : x ∈ Set.range (Qv.Q.S.whitney l).core :=
        (Ψ_all.injective (hΨall_fix_whit l _ hW).symm) ▸ hW
      exact Set.disjoint_left.mp (B.hCol_disj_whitney i l)
        (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _) (SD.hCol_sub i hx)) hx'
    hrtop_le_strip := hW0_rtop
    hW_shell := hWnew_shell
    hF_eq := fun i s t hs ht => by
      have hrt : (W_new i).r_top = (W0 i).r_top := rfl
      rw [hrt] at hs ht
      have hδ0 := B.hδs0 i
      have hs0 : |s| ≤ 1 + (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have ht0 : |t| ≤ (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have hs1 : |s| ≤ 1 + B.δ_strip i := by linarith [hW0_rtop i]
      have ht1 : |t| ≤ B.δ_strip i := by linarith [hW0_rtop i]
      change Ψ_all (SD.Φ' i (parabSheetF (WithLp.toLp 2 ![s, t]))) = _
      rw [SD.hF_eq i s t hs0 ht0, hΨall_fix_Fstrip i s t hs1 ht1]
    hG_eq := fun i t s hs ht => by
      have hrt : (W_new i).r_top = (W0 i).r_top := rfl
      rw [hrt] at hs ht
      have hδ0 := B.hδs0 i
      have hs0 : |s| ≤ 1 + (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have ht0 : |t| ≤ (SD.W i).r_top / 8 := by linarith [hW0_rtop_le_orig i]
      have hs1 : |s| ≤ 1 + B.δ_strip i := by linarith [hW0_rtop i]
      have ht1 : |t| ≤ B.δ_strip i := by linarith [hW0_rtop i]
      change Ψ_all (SD.Φ' i (parabSheetG (WithLp.toLp 2 ![t, s]))) = _
      rw [SD.hG_eq i t s hs0 ht0, hΨall_fix_Gstrip i t s hs1 ht1]
    hOff_Farc := fun i j p hp s hs hEq => by
      rw [hWnew_core, ← hΨall_fix_Fstrip j s 0 hs (by simp [(B.hδs0 j).le])] at hEq
      exact SD.hOff_Farc i j p hp s hs (Ψ_all.injective hEq)
    hOff_Garc := fun i j p hp s hs hEq => by
      rw [hWnew_core, ← hΨall_fix_Gstrip j 0 s hs (by simp [(B.hδs0 j).le])] at hEq
      exact SD.hOff_Garc i j p hp s hs (Ψ_all.injective hEq)
    hM0_hit_inner := fun i α p v hp hEq => by
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        have hSD : (SD.W i).wCore p = capCore (Sum.inl k) u :=
          Ψ_all.injective (hEq.trans hu_eq.symm)
        have hgv : (g_d (Sum.inl k)).toEquiv u.1 = v.1 := by
          rw [hu1, (g_d (Sum.inl k)).toEquiv.apply_symm_apply]
        by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
        · have hu_bad := (hWhit_rads (Sum.inl k) i p hp u hSD).1 hu_lt
          have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inl k) := by
            dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inl k)]
          have hfix := hgd_supp (Sum.inl k) u.1 (Or.inl hu_lo)
          rw [← hgv, hfix]; exact hu_lt
        · push Not at hu_lt
          have hu_max := (hWhit_rads (Sum.inl k) i p hp u hSD).2 hu_lt
          rw [← hgv]; exact hgd_pull (Sum.inl k) u.1 hu_max
      · -- `M_B0 k`: `Ψ_all` fixes it pointwise, and `{1/2 ≤ ‖v‖}` lies in `exactNeckAndSlab ⊆ s24cStage1Obs`:
        by_contra hge; push Not at hge
        have hmem_obs : (sub24_baseCap0 outCaps (k, true)).disc.core v ∈
            s24cStage1Obs Qv hLift S1 K_par := by
          have hcol := outCaps.toF3S2.validB.hCollar k (v, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr ?_⟩)))))
          exact ⟨_, ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hge, rfl⟩, rfl⟩, hcol.symm⟩
        have hmemW : (W_new i).wCore p ∈ (W_new i).Ψ_W '' Metric.thickening (W_new i).r_W parabLens4D :=
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (W_new i).hrW_pos _
              ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩
        exact Set.disjoint_left.mp (W_new i).disj_K hmemW (hEq ▸ hmem_obs)
    hPar_hit_inner := fun i c p v hp hEq => by
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      have hSD : (SD.W i).wCore p = capCore (Sum.inr c) u :=
        Ψ_all.injective (hEq.trans hu_eq.symm)
      have hgv : (g_d (Sum.inr c)).toEquiv u.1 = v.1 := by
        rw [hu1, (g_d (Sum.inr c)).toEquiv.apply_symm_apply]
      by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
      · have hu_bad := (hWhit_rads (Sum.inr c) i p hp u hSD).1 hu_lt
        have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inr c) := by
          dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inr c)]
        have hfix := hgd_supp (Sum.inr c) u.1 (Or.inl hu_lo)
        rw [← hgv, hfix]; exact hu_lt
      · push Not at hu_lt
        have hu_max := (hWhit_rads (Sum.inr c) i p hp u hSD).2 hu_lt
        rw [← hgv]; exact hgd_pull (Sum.inr c) u.1 hu_max
    hFin_M0 := fun i α => by
      rcases α with ⟨k, b⟩
      cases b
      · let f_map : Euc 2 × ClosedD2 → Euc 2 × ClosedD2 := fun pu =>
          (pu.1, ⟨(g_d (Sum.inl k)).toEquiv pu.2.1, mem_closedBall_zero_iff.mpr
            ((hgd_norm (Sum.inl k) pu.2.1).trans (mem_closedBall_zero_iff.mp pu.2.2))⟩)
        refine ((SD.hFin_M0 i (k, false)).image f_map).subset ?_
        rintro ⟨p, v⟩ ⟨hp, hEq⟩
        obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        refine ⟨(p, u), ⟨hp, Ψ_all.injective (hEq.trans hu_eq.symm)⟩,
          Prod.ext rfl (Subtype.ext ?_)⟩
        change (g_d (Sum.inl k)).toEquiv u.1 = v.1
        rw [hu1, (g_d (Sum.inl k)).toEquiv.apply_symm_apply]
      · refine (SD.hFin_M0 i (k, true)).subset ?_
        rintro ⟨p, v⟩ ⟨hp, hEq⟩
        exact ⟨hp, Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm)⟩
    hTr_M0 := fun i α p v hp hEq => by
      have hp_lens : p ∈ parabLens2D := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, false)).disc.core u :=
          Ψ_all.injective (hEq.trans hu_eq.symm)
        have hTr0 := SD.hTr_M0 i (k, false) p u hp hSD
        have hTr1 := isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
          (hW_core_sm i p hp_lens) (hM0_coreMap_sm (k, false) u.1) hTr0
        have hW_eq : (W_new i).wCore = Ψ_all ∘ (SD.W i).wCore := funext (hWnew_core i)
        have hTr2 : IsManifoldTransverseAt 4 (W_new i).wCore
            ((Ψ_all ∘ capCoreMap (Sum.inl k)) ∘ (g_d (Sum.inl k)).toEquiv.symm) p v.1 :=
          sub24_transverse_precomp_right_diffeo (g_d (Sum.inl k)).symm
            (by rw [hW_eq]; change IsManifoldTransverseAt 4 _ (Ψ_all ∘ discCoreMap4D (sub24_baseCap0 outCaps (k, false)).disc) _ _; simpa [SmoothEucDiffeo.symm, hu1] using hTr1)
            ((Ψ_all.contMDiff_fwd _).comp _ (hCap_coreMap_sm (Sum.inl k) _))
        have hv_lt1 : ‖(v : Euc 2)‖ < 1 := by
          have hv_in : ‖(v : Euc 2)‖ < 1 / 2 := by
            have hgv : (g_d (Sum.inl k)).toEquiv u.1 = v.1 := by
              rw [hu1, (g_d (Sum.inl k)).toEquiv.apply_symm_apply]
            by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
            · have hu_bad := (hWhit_rads (Sum.inl k) i p hp u hSD).1 hu_lt
              have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inl k) := by
                dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inl k)]
              rw [← hgv, hgd_supp (Sum.inl k) u.1 (Or.inl hu_lo)]; exact hu_lt
            · push Not at hu_lt
              rw [← hgv]; exact hgd_pull (Sum.inl k) u.1 ((hWhit_rads (Sum.inl k) i p hp u hSD).2 hu_lt)
          linarith
        exact sub24_transverse_congr_nhds_right (hΨall_capCoreMap_nhds (Sum.inl k) v hv_lt1) hTr2
      · have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, true)).disc.core v :=
          Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm)
        have hTr1 := isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
          (hW_core_sm i p hp_lens) (hM0_coreMap_sm (k, true) v.1) (SD.hTr_M0 i (k, true) p v hp hSD)
        exact sub24_transverse_congr_nhds_right (hΨall_fix_M_B0_nhds k v) hTr1
    hNoDP_W_M0 := fun i α p v hp hEq p' hp' hne hEq' => by
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, _, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        exact SD.hNoDP_W_M0 i (k, false) p u hp (Ψ_all.injective (hEq.trans hu_eq.symm))
          p' hp' hne (Ψ_all.injective hEq')
      · exact SD.hNoDP_W_M0 i (k, true) p v hp
          (Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm))
          p' hp' hne (Ψ_all.injective hEq')
    hNoDP_M0_M0 := fun i α p v hp hEq v' hv' => by
      rcases α with ⟨k, b⟩
      cases b
      · obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inl k) v
        obtain ⟨u', hu'1, hu'_eq⟩ := hΨall_capCore_inv (Sum.inl k) v'
        have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, false)).disc.core u :=
          Ψ_all.injective (hEq.trans hu_eq.symm)
        have huu' : u' = u := SD.hNoDP_M0_M0 i (k, false) p u hp hSD u'
          (Ψ_all.injective (hu'_eq.trans hv'))
        exact Subtype.ext ((g_d (Sum.inl k)).toEquiv.symm.injective (by rw [← hu'1, ← hu1, huu']))
      · have hSD : (SD.W i).wCore p = (sub24_baseCap0 outCaps (k, true)).disc.core v :=
          Ψ_all.injective (hEq.trans (hΨall_fix_M_B0 k _ ⟨v, rfl⟩).symm)
        exact SD.hNoDP_M0_M0 i (k, true) p v hp hSD v'
          (Ψ_all.injective ((hΨall_fix_M_B0 k _ ⟨v', rfl⟩).trans hv'))
    hNoCross_M0_M0 := fun i α β hne p v hp hEq ⟨w, hw⟩ => by
      have hPre (γ : Sub24BaseCapIdx Qv) (x : ClosedD2) :
          ∃ x₀ : ClosedD2, Ψ_all ((sub24_baseCap0 outCaps γ).disc.core x₀) =
            (sub24_baseCap0 outCaps γ).disc.core x := by
        rcases γ with ⟨m, b⟩
        cases b
        · obtain ⟨x₀, _, hx₀⟩ := hΨall_capCore_inv (Sum.inl m) x; exact ⟨x₀, hx₀⟩
        · exact ⟨x, hΨall_fix_M_B0 m _ ⟨x, rfl⟩⟩
      obtain ⟨v₀, hv₀⟩ := hPre α v
      obtain ⟨w₀, hw₀⟩ := hPre β w
      exact SD.hNoCross_M0_M0 i α β hne p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨w₀, Ψ_all.injective (hw₀.trans hw)⟩
    hNoPar_M0 := fun i α c p v hp hEq ⟨w, hw⟩ => by
      have hPre (γ : Sub24BaseCapIdx Qv) (x : ClosedD2) :
          ∃ x₀ : ClosedD2, Ψ_all ((sub24_baseCap0 outCaps γ).disc.core x₀) =
            (sub24_baseCap0 outCaps γ).disc.core x := by
        rcases γ with ⟨m, b⟩
        cases b
        · obtain ⟨x₀, _, hx₀⟩ := hΨall_capCore_inv (Sum.inl m) x; exact ⟨x₀, hx₀⟩
        · exact ⟨x, hΨall_fix_M_B0 m _ ⟨x, rfl⟩⟩
      obtain ⟨v₀, hv₀⟩ := hPre α v
      obtain ⟨w₀, _, hw₀⟩ := hΨall_capCore_inv (Sum.inr c) w
      exact SD.hNoPar_M0 i α c p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨w₀, Ψ_all.injective (hw₀.trans hw)⟩
    hFin_par := fun i c => by
      let f_map : Euc 2 × ClosedD2 → Euc 2 × ClosedD2 := fun pu =>
        (pu.1, ⟨(g_d (Sum.inr c)).toEquiv pu.2.1, mem_closedBall_zero_iff.mpr
          ((hgd_norm (Sum.inr c) pu.2.1).trans (mem_closedBall_zero_iff.mp pu.2.2))⟩)
      refine ((SD.hFin_par i c).image f_map).subset ?_
      rintro ⟨p, v⟩ ⟨hp, hEq⟩
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      refine ⟨(p, u), ⟨hp, Ψ_all.injective (hEq.trans hu_eq.symm)⟩,
        Prod.ext rfl (Subtype.ext ?_)⟩
      change (g_d (Sum.inr c)).toEquiv u.1 = v.1
      rw [hu1, (g_d (Sum.inr c)).toEquiv.apply_symm_apply]
    hTr_par := fun i c p v hp hEq => by
      have hp_lens : p ∈ parabLens2D := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      have hSD : (SD.W i).wCore p = (C0.C_par c).disc.core u :=
        Ψ_all.injective (hEq.trans hu_eq.symm)
      have hTr0 := SD.hTr_par i c p u hp hSD
      have hTr1 := isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
        (hW_core_sm i p hp_lens) (hCap_coreMap_sm (Sum.inr c) u.1) hTr0
      have hW_eq : (W_new i).wCore = Ψ_all ∘ (SD.W i).wCore := funext (hWnew_core i)
      have hTr2 : IsManifoldTransverseAt 4 (W_new i).wCore
          ((Ψ_all ∘ capCoreMap (Sum.inr c)) ∘ (g_d (Sum.inr c)).toEquiv.symm) p v.1 :=
        sub24_transverse_precomp_right_diffeo (g_d (Sum.inr c)).symm
          (by rw [hW_eq]; simpa [SmoothEucDiffeo.symm, hu1] using hTr1)
          ((Ψ_all.contMDiff_fwd _).comp _ (hCap_coreMap_sm (Sum.inr c) _))
      have hv_lt1 : ‖(v : Euc 2)‖ < 1 := by
        have hv_in : ‖(v : Euc 2)‖ < 1 / 2 := by
          have hgv : (g_d (Sum.inr c)).toEquiv u.1 = v.1 := by
            rw [hu1, (g_d (Sum.inr c)).toEquiv.apply_symm_apply]
          by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
          · have hu_bad := (hWhit_rads (Sum.inr c) i p hp u hSD).1 hu_lt
            have hu_lo : ‖(u : Euc 2)‖ ≤ r_lo (Sum.inr c) := by
              dsimp only [r_lo, r0]; linarith [hrbad_lt (Sum.inr c)]
            rw [← hgv, hgd_supp (Sum.inr c) u.1 (Or.inl hu_lo)]; exact hu_lt
          · push Not at hu_lt
            rw [← hgv]; exact hgd_pull (Sum.inr c) u.1 ((hWhit_rads (Sum.inr c) i p hp u hSD).2 hu_lt)
        linarith
      exact sub24_transverse_congr_nhds_right (hΨall_capCoreMap_nhds (Sum.inr c) v hv_lt1) hTr2
    hNoDP_W_par := fun i c p v hp hEq p' hp' hne hEq' => by
      obtain ⟨u, _, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      exact SD.hNoDP_W_par i c p u hp (Ψ_all.injective (hEq.trans hu_eq.symm))
        p' hp' hne (Ψ_all.injective hEq')
    hNoDP_par_par := fun i c p v hp hEq v' hv' => by
      obtain ⟨u, hu1, hu_eq⟩ := hΨall_capCore_inv (Sum.inr c) v
      obtain ⟨u', hu'1, hu'_eq⟩ := hΨall_capCore_inv (Sum.inr c) v'
      have hSD : (SD.W i).wCore p = (C0.C_par c).disc.core u :=
        Ψ_all.injective (hEq.trans hu_eq.symm)
      have huu' : u' = u := SD.hNoDP_par_par i c p u hp hSD u'
        (Ψ_all.injective (hu'_eq.trans hv'))
      exact Subtype.ext ((g_d (Sum.inr c)).toEquiv.symm.injective (by rw [← hu'1, ← hu1, huu']))
    hFin_cross := fun i j hne => (SD.hFin_cross i j hne).subset fun ⟨p, q⟩ ⟨hp, hq, hEq⟩ =>
      ⟨hp, hq, Ψ_all.injective hEq⟩
    hCross_int := fun i j hne p hp q hq hEq => SD.hCross_int i j hne p hp q hq (Ψ_all.injective hEq)
    hTr_cross := fun i j hne p hp q hq =>
      isManifoldTransverseAt_comp_diffeo Ψ_all.contMDiff_fwd Ψ_all.contMDiff_bwd
        (hW_core_sm i p hp) (hW_core_sm j q hq) (SD.hTr_cross i j hne p hp q hq)
    hNoDP_cross := fun i j hne p hp q hq hEq p' hp' hne' hEq' =>
      SD.hNoDP_cross i j hne p hp q hq (Ψ_all.injective hEq) p' hp' hne' (Ψ_all.injective hEq')
    hNoM0_cross := fun i j hne α p v hp hEq ⟨q, hq, hqEq⟩ => by
      have hPre (γ : Sub24BaseCapIdx Qv) (x : ClosedD2) :
          ∃ x₀ : ClosedD2, Ψ_all ((sub24_baseCap0 outCaps γ).disc.core x₀) =
            (sub24_baseCap0 outCaps γ).disc.core x := by
        rcases γ with ⟨m, b⟩
        cases b
        · obtain ⟨x₀, _, hx₀⟩ := hΨall_capCore_inv (Sum.inl m) x; exact ⟨x₀, hx₀⟩
        · exact ⟨x, hΨall_fix_M_B0 m _ ⟨x, rfl⟩⟩
      obtain ⟨v₀, hv₀⟩ := hPre α v
      exact SD.hNoM0_cross i j hne α p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨q, hq, Ψ_all.injective hqEq⟩
    hNoPar_cross := fun i j hne c p v hp hEq ⟨q, hq, hqEq⟩ => by
      obtain ⟨v₀, _, hv₀⟩ := hΨall_capCore_inv (Sum.inr c) v
      exact SD.hNoPar_cross i j hne c p v₀ hp (Ψ_all.injective (hEq.trans hv₀.symm))
        ⟨q, hq, Ψ_all.injective hqEq⟩
    hCross_uniq := fun i p hp j₁ q₁ j₂ q₂ h1 h2 hq1 hq2 hEq1 hEq2 =>
      SD.hCross_uniq i p hp j₁ q₁ j₂ q₂ h1 h2 hq1 hq2 (Ψ_all.injective hEq1) (Ψ_all.injective hEq2)
    hFin_whit := fun i l => (SD.hFin_whit i l).subset fun p ⟨hp, w, hw⟩ =>
      ⟨hp, w, Ψ_all.injective ((hΨall_fix_whit l _ ⟨w, rfl⟩).trans hw)⟩
  }⟩

end OuterAnnulusPullIn

#print axioms sub24_exists_annulusRadialPullIn4D
#print axioms sub24_pullIn_outerAnnulus_hits

end Poincare4DModern.Core
