import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C2_PhiBlendDerivAndCoreInj4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01C3: Outer 4D `fderiv` Bijectivity
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C3_OuterFDerivBijAndBumped4D`)

Closes the master outer-annulus 4D `fderiv` bijectivity theorem **`childATap_Q_out_bijective_fderiv`**
on ALL of `{29/32 ≤ ‖fst z‖ ≤ 1, ‖snd z‖ ≤ 1}`, completely independent of `σ_tiny` and `ε_t1`:
- On `(248/256, 1]`: upper-block-triangular composition with `tr.H_inv ∘ childA_polarOut`.
- On `(236/256, 248/256]`: lower-block-triangular composition with `tr.H_inv ∘ childA_polarOut`.
- On `[29/32, 236/256]`: radial cone (`childATap_PhiBlend_deriv_r_bounds`) + tangential/normal
  perturbation (`cb.hDθ_near`, `cb.hDw_near`) at `η = 1 / (64 * (1 + M_H / a_min))`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section ChildATapOuterFDerivBij

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Polar radial-direction map `u ↦ ρ(‖u‖) • childATap_unitDir φ u` has injective `fderiv`
whenever `u ≠ 0`, `ρ ‖u‖ ≠ 0`, and `deriv ρ ‖u‖ ≠ 0`. -/
private lemma childATap_01c3_polarMap_inj {ρ : ℝ → ℝ} {φ : ℝ} {x : Euc 2}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hx : x ≠ 0)
    (hρ_ne : ρ ‖x‖ ≠ 0) (hdρ_ne : deriv ρ ‖x‖ ≠ 0) :
    Function.Injective (fderiv ℝ (fun u : Euc 2 => ρ ‖u‖ • childATap_unitDir φ u) x) := by
  let f : Euc 2 → Euc 2 := fun u => ρ ‖u‖ • childATap_unitDir φ u
  have hf_diff : DifferentiableAt ℝ f x :=
    ((hρ_cd.contDiffAt.comp x (childATap_contDiffAt_norm_euc2 hx)).smul
      (contDiffAt_childATap_unitDir φ hx)).differentiableAt (by simp)
  set r := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  set θ := r⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  set θ' := childATap_unitDir φ x
  have hθ' : ‖θ'‖ = 1 := norm_childATap_unitDir φ hx
  -- Radial derivative along `γ_r(s) = (r + s) • θ`.
  have hfr : fderiv ℝ f x θ = deriv ρ r • θ' := by
    let γ_r : ℝ → Euc 2 := fun s => (r + s) • θ
    have hγ0 : γ_r 0 = x := by
      dsimp only [γ_r, θ]; rw [add_zero, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hγd : HasDerivAt γ_r θ 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) r).add (hasDerivAt_id 0)).smul_const θ
      simpa using h1
    have h1 : HasDerivAt (f ∘ γ_r) (fderiv ℝ f x θ) 0 :=
      (hγ0 ▸ hf_diff.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) (γ_r 0)).comp_hasDerivAt 0 hγd
    have hev : (f ∘ γ_r) =ᶠ[𝓝 (0 : ℝ)] fun s => ρ (r + s) • θ' := by
      have hUo : IsOpen {s : ℝ | 0 < r + s} := isOpen_lt continuous_const (continuous_const.add continuous_id)
      filter_upwards [hUo.mem_nhds (show (0 : ℝ) < r + 0 by linarith)] with s hs
      dsimp only [Function.comp_apply, f, γ_r]
      rw [norm_smul, Real.norm_of_nonneg hs.le, hθ, mul_one, childATap_unitDir_smul_pos φ hs θ]
      have hθx : childATap_unitDir φ θ = θ' := by
        dsimp only [θ, θ']; exact childATap_unitDir_smul_pos φ (inv_pos.mpr hr_pos) x
      rw [hθx]
    have h2 : HasDerivAt (fun s => ρ (r + s) • θ') (deriv ρ r • θ') 0 := by
      have hdρ : HasDerivAt ρ (deriv ρ (r + 0)) (r + 0) :=
        (hρ_cd.differentiable (by simp) (r + 0)).hasDerivAt
      simpa only [Function.comp_def, add_zero, mul_one] using
        (hdρ.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add r)).smul_const θ'
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  -- Angular derivative along `γ_θ(s) = rotAngle2D s x`.
  have hfθ : fderiv ℝ f x (childATap_perp2D x) = ρ r • childATap_perp2D θ' := by
    let γ_θ : ℝ → Euc 2 := fun s => rotAngle2D s x
    have hγ0 : γ_θ 0 = x := rotAngle2D_zero x
    have hγd : HasDerivAt γ_θ (childATap_perp2D x) 0 := by
      simpa only [rotAngle2D_zero] using childATap_hasDerivAt_rotAngle2D x 0
    have h1 : HasDerivAt (f ∘ γ_θ) (fderiv ℝ f x (childATap_perp2D x)) 0 :=
      (hγ0 ▸ hf_diff.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) (γ_θ 0)).comp_hasDerivAt 0 hγd
    have hEq : (f ∘ γ_θ) = fun s => ρ r • rotAngle2D s θ' := funext fun s => by
      dsimp only [Function.comp_apply, f, γ_θ, r, θ']
      rw [norm_rotAngle2D, childATap_unitDir_rotAngle2D]
    have h2 : HasDerivAt (fun s => ρ r • rotAngle2D s θ') (ρ r • childATap_perp2D θ') 0 := by
      convert (childATap_hasDerivAt_rotAngle2D θ' 0).const_smul (ρ r) using 1
      rw [rotAngle2D_zero]
    rw [hEq] at h1
    exact h1.unique h2
  have hperp_x : childATap_perp2D x = r • childATap_perp2D θ := by
    ext i; fin_cases i
    · change -x 1 = r * -(r⁻¹ * x 1); field_simp [hr_pos.ne']
    · change x 0 = r * (r⁻¹ * x 0); field_simp [hr_pos.ne']
  rw [injective_iff_map_eq_zero]
  intro v hv
  set a := ⟪θ, v⟫
  set b := ⟪childATap_perp2D θ, v⟫
  have hv_dec : v = a • θ + (b / r) • childATap_perp2D x := by
    have hbr : (b / r) • childATap_perp2D x = b • childATap_perp2D θ := by
      rw [hperp_x, smul_smul, div_mul_cancel₀ b hr_pos.ne']
    rw [hbr]; exact childATap_decomp_ortho hθ v
  have hcomb : (a * deriv ρ r) • θ' + ((b / r) * ρ r) • childATap_perp2D θ' = 0 := by
    calc (a * deriv ρ r) • θ' + ((b / r) * ρ r) • childATap_perp2D θ'
        = a • fderiv ℝ f x θ + (b / r) • fderiv ℝ f x (childATap_perp2D x) := by
          rw [hfr, hfθ, smul_smul, smul_smul]
      _ = fderiv ℝ f x (a • θ + (b / r) • childATap_perp2D x) := by
          rw [map_add, ContinuousLinearMap.map_smul (fderiv ℝ f x) a θ,
            ContinuousLinearMap.map_smul (fderiv ℝ f x) (b / r) (childATap_perp2D x)]
      _ = fderiv ℝ f x v := by rw [← hv_dec]
      _ = 0 := hv
  have ha0 : a = 0 := by
    have hi := congrArg (fun w : Euc 2 => ⟪θ', w⟫) hcomb
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hθ', one_pow, mul_one, inner_self_childATap_perp2D, mul_zero, add_zero, inner_zero_right] at hi
    exact (mul_eq_zero.mp hi).resolve_right hdρ_ne
  have hb0 : b = 0 := by
    have hi := congrArg (fun w : Euc 2 => ⟪childATap_perp2D θ', w⟫) hcomb
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm θ' (childATap_perp2D θ'),
      inner_self_childATap_perp2D, mul_zero, zero_add, real_inner_self_eq_norm_sq,
      norm_childATap_perp2D, hθ', one_pow, mul_one, inner_zero_right] at hi
    have hbr := (mul_eq_zero.mp hi).resolve_right hρ_ne
    exact (div_eq_zero_iff.mp hbr).resolve_right hr_pos.ne'
  rw [hv_dec, ha0, hb0, zero_div, zero_smul, zero_smul, add_zero]

private lemma childATap_01c3_contDiff_one_add_tProf (ε_s ε_t0 : ℝ) (y0 : Euc 2) :
    ContDiff ℝ ∞ (fun t : ℝ => 1 + childATap_tProf ε_s ε_t0 t y0) :=
  contDiff_const.add ((contDiff_childATap_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const))

omit [SecondCountableTopology M] in
/-- Bijective 4D `fderiv` of `childATap_H_entry` on `{235/256 < ‖fst z‖ ≤ 1, ‖snd z‖ ≤ 1}`. -/
private lemma childATap_01c3_H_entry_bij_fderiv
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    {z : Euc4} (hz1 : 235 / 256 < ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny) z) := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  let preTap : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4
      ((1 + childATap_tProf ε_s ε_t0 ‖euc4FstCLM q‖ (euc4SndCLM q)) • childATap_unitDir φ (euc4FstCLM q),
       childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM q‖ (euc4SndCLM q))
  let H_out : Euc4 → Euc4 := tr.H_inv ∘ childA_polarOut isB
  set r := ‖euc4FstCLM z‖; set y := euc4SndCLM z
  have hx_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hθ' : ‖childATap_unitDir φ (euc4FstCLM z)‖ = 1 := norm_childATap_unitDir φ hx_ne
  have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 y
  have ht_pos : 0 < 1 + childATap_tProf ε_s ε_t0 r y := by linarith [hp.hεs0]
  have ht_le14 : childATap_tProf ε_s ε_t0 r y ≤ 1 / 4 := (htb.2.trans ht_δH).trans cb.hδ_le
  have hws : ‖childATap_wShrink τ s ε_t1 sgn σ_tiny r y‖ < 13 / 16 :=
    childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 r hz3
  have hpre_eq : ∀ q : Euc4, 1 / 2 < ‖euc4FstCLM q‖ →
      0 < 1 + childATap_tProf ε_s ε_t0 ‖euc4FstCLM q‖ (euc4SndCLM q) →
      childA_polarOut isB (preTap q) =
        s2bCollarOutPt (!isB) (childATap_unitDir φ (euc4FstCLM q))
          (childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM q‖ (euc4SndCLM q))
          (childATap_tProf ε_s ε_t0 ‖euc4FstCLM q‖ (euc4SndCLM q)) := fun q hq1 hq2 => by
    unfold childA_polarOut preTap
    rw [childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq]
    have hθq : ‖childATap_unitDir φ (euc4FstCLM q)‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith))
    have hn : ‖(1 + childATap_tProf ε_s ε_t0 ‖euc4FstCLM q‖ (euc4SndCLM q)) •
        childATap_unitDir φ (euc4FstCLM q)‖ = 1 + childATap_tProf ε_s ε_t0 ‖euc4FstCLM q‖ (euc4SndCLM q) := by
      rw [norm_smul, Real.norm_of_nonneg hq2.le, hθq, mul_one]
    rw [hn, smul_smul, inv_mul_cancel₀ hq2.ne', one_smul, add_sub_cancel_left]
  have hpre_dom : preTap z ∈ childA_polarOutDom := by
    have hnorm_fst : ‖euc4FstCLM (preTap z)‖ = 1 + childATap_tProf ε_s ε_t0 r y := by
      dsimp only [preTap]; rw [childATap_fst_euc2Prod_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, hθ', mul_one]
    exact ⟨by linarith [hp.hεs0], by linarith, by dsimp only [preTap]; rw [childATap_snd_euc2Prod_eq]; linarith⟩
  have hpre_V : childA_polarOut isB (preTap z) ∈ tr.V_col := by
    rw [hpre_eq z (by linarith) ht_pos]
    exact cb.hV_mem hθ' (by linarith) (by linarith [hp.hεs0]) (htb.2.trans ht_δH)
  have hpre_cdAt : ContDiffAt ℝ ∞ preTap z := by
    have hnorm := (childATap_contDiffAt_norm_euc2 hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
    have hdir := (contDiffAt_childATap_unitDir φ hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
    have ht := (contDiff_childATap_tProf ε_s ε_t0).contDiffAt.comp z (hnorm.prodMk euc4SndCLM.contDiff.contDiffAt)
    have hw := (contDiff_childATap_wShrink τ s ε_t1 sgn σ_tiny).contDiffAt.comp z (hnorm.prodMk euc4SndCLM.contDiff.contDiffAt)
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp z (((contDiffAt_const.add ht).smul hdir).prodMk hw)
  have hev_H : childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny =ᶠ[𝓝 z] H_out ∘ preTap := by
    let g_t : Euc4 → ℝ := fun q => 1 + childATap_tProf ε_s ε_t0 ‖euc4FstCLM q‖ (euc4SndCLM q)
    have hgt_c : Continuous g_t :=
      continuous_const.add ((contDiff_childATap_tProf ε_s ε_t0).continuous.comp
        (euc4FstCLM.continuous.norm.prodMk euc4SndCLM.continuous))
    have hU : IsOpen ({q : Euc4 | 1 / 2 < ‖euc4FstCLM q‖} ∩ {q : Euc4 | 0 < g_t q}) :=
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter (isOpen_lt continuous_const hgt_c)
    filter_upwards [hU.mem_nhds ⟨show 1 / 2 < r by linarith, ht_pos⟩] with q ⟨hq1, hq2⟩
    dsimp only [Function.comp_apply, H_out, childATap_H_entry, childATap_H_col]
    rw [hpre_eq q hq1 hq2]
  have hd_pol : DifferentiableAt ℝ (childA_polarOut isB) (preTap z) :=
    ((contDiffOn_childA_polarOut isB).contDiffAt (isOpen_childA_polarOutDom.mem_nhds hpre_dom)).differentiableAt (by simp)
  have hd_Hinv : DifferentiableAt ℝ tr.H_inv (childA_polarOut isB (preTap z)) :=
    (tr.hHinv_cd.contDiffAt (tr.hV_open.mem_nhds hpre_V)).differentiableAt (by simp)
  have hHout_bij : Function.Bijective (fderiv ℝ H_out (preTap z)) := by
    change Function.Bijective (fderiv ℝ (tr.H_inv ∘ childA_polarOut isB) (preTap z))
    rw [fderiv_comp (preTap z) hd_Hinv hd_pol]
    exact (tr.hHinv_bij _ hpre_V).comp (childA_polarOut_bij_fderiv isB hpre_dom)
  rw [hev_H.fderiv_eq, fderiv_comp z (hd_Hinv.comp (preTap z) hd_pol) (hpre_cdAt.differentiableAt (by simp))]
  refine hHout_bij.comp ?_
  -- Prove `fderiv ℝ preTap z` is injective (hence bijective on `Euc4`).
  have hinj : Function.Injective (fderiv ℝ preTap z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_cases hr248 : 248 / 256 < r
    · -- Upper-triangular block (`r > 248/256`): `wShrink = childA_wIn` depends ONLY on `y`.
      have hev_s : (euc4SndCLM ∘ preTap) =ᶠ[𝓝 z] childA_wIn τ s ε_t1 sgn ∘ euc4SndCLM := by
        filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hr248] with q hq
        dsimp only [Function.comp_apply, preTap]; rw [childATap_snd_euc2Prod_eq, childATap_wShrink_eq_wIn hq.le]
      have h1 := (euc4SndCLM.hasFDerivAt.comp z (hpre_cdAt.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_s.symm
      have h2 := ((contDiff_childA_wIn τ s ε_t1 sgn).differentiable (by simp) y).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt
      have hvy : euc4SndCLM v = 0 := by
        have h0 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h0
        exact (childA_wIn_bij_fderiv hp.hεt1_pos sgn (by linarith)).1 (h0.symm.trans (map_zero _).symm)
      -- Horizontal slice `u ↦ (1 + tProf ‖u‖ y) • unitDir φ u`.
      let γ_x : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, y)
      let j_x : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
      have hγx0 : γ_x (euc4FstCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hγx_fd : HasFDerivAt γ_x j_x (euc4FstCLM z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp (euc4FstCLM z)
          ((hasFDerivAt_id (𝕜 := ℝ) (euc4FstCLM z)).prodMk (hasFDerivAt_const y (euc4FstCLM z)))
      have hA := (euc4FstCLM.hasFDerivAt.comp (γ_x (euc4FstCLM z))
        (hγx0 ▸ (hpre_cdAt.differentiableAt (by simp)).hasFDerivAt)).comp (euc4FstCLM z) hγx_fd
      let ρy : ℝ → ℝ := fun t => 1 + childATap_tProf ε_s ε_t0 t y
      have hslice : (euc4FstCLM ∘ preTap) ∘ γ_x = fun u => ρy ‖u‖ • childATap_unitDir φ u := funext fun u => by
        dsimp only [Function.comp_apply, preTap, γ_x, ρy]; rw [childATap_fst_euc2Prod_eq, childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq]
      rw [hslice] at hA
      have hρy_cd : ContDiff ℝ ∞ ρy := childATap_01c3_contDiff_one_add_tProf ε_s ε_t0 y
      have hdρy_ne : deriv ρy r ≠ 0 := by
        rw [show deriv ρy r = deriv (fun t => childATap_tProf ε_s ε_t0 t y) r from deriv_const_add _]
        exact (deriv_childATap_tProf_r_neg (ε_s := ε_s) hp.hεt0_pos (by linarith) hz2 y).ne
      have hv_eq : j_x (euc4FstCLM v) = v := by
        change euc2ProdToEuc4 (euc4FstCLM v, 0) = v; rw [← hvy]; exact euc2ProdToEuc4_euc4ToEuc2Prod v
      have hvx : euc4FstCLM v = 0 := by
        have h0 : fderiv ℝ (fun u => ρy ‖u‖ • childATap_unitDir φ u) (euc4FstCLM z) (euc4FstCLM v) = 0 := by
          rw [hA.fderiv]; simp only [ContinuousLinearMap.comp_apply, hv_eq, hγx0, hv, map_zero]
        exact (childATap_01c3_polarMap_inj hρy_cd hx_ne ht_pos.ne' hdρy_ne) (h0.trans (map_zero _).symm)
      have hv_id : v = euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
      rw [hv_id, hvx, hvy]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    · -- Lower-triangular block (`r ≤ 248/256 < 63/64`): `tProf` is `y`-independent!
      push Not at hr248
      let ρ0 : ℝ → ℝ := fun t => 1 + childATap_tProf ε_s ε_t0 t 0
      have hρ0_cd : ContDiff ℝ ∞ ρ0 := childATap_01c3_contDiff_one_add_tProf ε_s ε_t0 0
      have hev_f : (euc4FstCLM ∘ preTap) =ᶠ[𝓝 z] (fun u : Euc 2 => ρ0 ‖u‖ • childATap_unitDir φ u) ∘ euc4FstCLM := by
        filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
          (show r < 63 / 64 by linarith)] with q hq
        dsimp only [Function.comp_apply, preTap, ρ0]
        rw [childATap_fst_euc2Prod_eq, childATap_tProf_indep_y hq.le (euc4SndCLM q), childATap_tProf_indep_y hq.le 0]
      have hf0_diff : DifferentiableAt ℝ (fun u : Euc 2 => ρ0 ‖u‖ • childATap_unitDir φ u) (euc4FstCLM z) :=
        ((hρ0_cd.contDiffAt.comp (euc4FstCLM z) (childATap_contDiffAt_norm_euc2 hx_ne)).smul
          (contDiffAt_childATap_unitDir φ hx_ne)).differentiableAt (by simp)
      have h1 := (euc4FstCLM.hasFDerivAt.comp z (hpre_cdAt.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_f.symm
      have h2 := hf0_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
      have hρ0_pos : 0 < ρ0 r := by
        have h := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 0; dsimp only [ρ0]; linarith [hp.hεs0]
      have hdρ0_ne : deriv ρ0 r ≠ 0 := by
        rw [show deriv ρ0 r = deriv (fun t => childATap_tProf ε_s ε_t0 t 0) r from deriv_const_add _]
        exact (deriv_childATap_tProf_r_neg (ε_s := ε_s) hp.hεt0_pos (by linarith) hz2 0).ne
      have hvx : euc4FstCLM v = 0 := by
        have h0 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h0
        exact (childATap_01c3_polarMap_inj hρ0_cd hx_ne hρ0_pos.ne' hdρ0_ne) (h0.symm.trans (map_zero _).symm)
      -- Vertical slice `y' ↦ wShrink r y'`.
      let γ_y : Euc 2 → Euc4 := fun y' => euc2ProdToEuc4 (euc4FstCLM z, y')
      let j_y : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
      have hγy0 : γ_y y = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hγy_fd : HasFDerivAt γ_y j_y y :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp y ((hasFDerivAt_const (euc4FstCLM z) y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
      have hA := (euc4SndCLM.hasFDerivAt.comp (γ_y y)
        (hγy0 ▸ (hpre_cdAt.differentiableAt (by simp)).hasFDerivAt)).comp y hγy_fd
      have hslice : (euc4SndCLM ∘ preTap) ∘ γ_y = fun y' => childATap_wShrink τ s ε_t1 sgn σ_tiny r y' := funext fun y' => by
        dsimp only [Function.comp_apply, preTap, γ_y, r]
        rw [childATap_snd_euc2Prod_eq, childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq]
      rw [hslice] at hA
      have hv_eq : j_y (euc4SndCLM v) = v := by
        change euc2ProdToEuc4 (0, euc4SndCLM v) = v; rw [← hvx]; exact euc2ProdToEuc4_euc4ToEuc2Prod v
      have hvy : euc4SndCLM v = 0 := by
        have h0 : fderiv ℝ (fun y' => childATap_wShrink τ s ε_t1 sgn σ_tiny r y') y (euc4SndCLM v) = 0 := by
          rw [hA.fderiv]; simp only [ContinuousLinearMap.comp_apply, hv_eq, hγy0, hv, map_zero]
        exact (childATap_wShrink_bij_fderiv_y hp.hεt1_pos sgn hσ0 hσ1 r (by linarith)).1 (h0.trans (map_zero _).symm)
      have hv_id : v = euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
      rw [hv_id, hvx, hvy]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

omit [SecondCountableTopology M] in
/-- Bijective 4D `fderiv` of `childATap_Q_out` on the blend zone `{29/32 ≤ ‖fst z‖ ≤ 236/256, ‖snd z‖ ≤ 1}`. -/
private lemma childATap_01c3_blend_bij_fderiv
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hc0 : 0 < c_Lam) (hc_half : c_Lam ≤ 1 / 2)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 236 / 256) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam) z) := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  set Q := childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam
  have hz_dom := childATap_Q_out_mem_dom (sgn := sgn) cb hp hτ hs hσ0 hσ1 ht_δH (by linarith) (by linarith) hz3
  have hQ_diff : DifferentiableAt ℝ Q z :=
    ((contDiffOn_childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam).contDiffAt
      ((isOpen_childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny).mem_nhds hz_dom)).differentiableAt (by simp)
  set x := euc4FstCLM z; set y := euc4SndCLM z; set r := ‖x‖
  have hr_pos : 0 < r := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hr_pos
  set θ := r⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  set θ' := childATap_unitDir φ x
  have hθ' : ‖θ'‖ = 1 := norm_childATap_unitDir φ hx_ne
  set w := WithLp.toLp 2 ![8 * τ, 8 * s] + σ_tiny • childATap_wInOff ε_t1 sgn y
  have hw_le : ‖w‖ ≤ 15 / 16 := by
    have h1 := childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 r hz3
    rw [childATap_wShrink_eq_tiny (by linarith)] at h1; linarith
  set t := childATap_tProf ε_s ε_t0 r 0
  have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le (show r ≤ 1 by linarith only [hz2]) 0
  have ht0 : 0 ≤ t := by linarith only [htb.1, hp.hεs0]
  have ht1 : t ≤ cb.δ_H := htb.2.trans ht_δH
  have hdomH : ((θ', w), t) ∈ childATap_H_colDom tr := cb.hV_mem hθ' hw_le ht0 ht1
  have hdH : DifferentiableAt ℝ (childATap_H_col tr) ((θ', w), t) :=
    ((contDiffOn_childATap_H_col tr).contDiffAt ((isOpen_childATap_H_colDom tr).mem_nhds hdomH)).differentiableAt (by simp)
  set β := childATap_beta r; set lam_r := 1 - c_Lam * (61 / 64 - r)
  set s_r := (1 - β) + β * lam_r
  have hβ := childATap_beta_bounds r
  have hsr_ge : 1 / 2 ≤ s_r := by
    have hlam_ge : 1 / 2 ≤ lam_r := by dsimp only [lam_r]; nlinarith
    dsimp only [s_r]; nlinarith
  set C0 := cb.M_H / cb.a_min
  set η := 1 / (64 * (1 + C0))
  have hC0_ge4 : 4 ≤ C0 := by dsimp only [C0]; rw [le_div_iff₀ cb.ha_pos]; linarith [cb.hM_ge4]
  -- 1. Radial directional derivative `L (θ, 0) = v_r`.
  obtain ⟨v_r, hvr_d, P, hP_pos, hP_le, hvr_n⟩ :=
    childATap_PhiBlend_deriv_r_bounds cb hp.hεs0 hp.hεt0_pos hεt0_le hc0 ht_δH ht_cLam hθ' hw_le hz1 (by linarith)
  have hLr : fderiv ℝ Q z (euc2ProdToEuc4 (θ, 0)) = v_r := by
    let γ_r : ℝ → Euc4 := fun u => euc2ProdToEuc4 ((r + u) • θ, y)
    have hγ0 : γ_r 0 = z := by
      dsimp only [γ_r, θ]; rw [add_zero, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hγd : HasDerivAt γ_r (euc2ProdToEuc4 (θ, 0)) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).const_add r).smul_const θ
      rw [one_smul] at h1
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 y))
    have h1 := (hγ0 ▸ hQ_diff.hasFDerivAt : HasFDerivAt Q (fderiv ℝ Q z) (γ_r 0)).comp_hasDerivAt 0 hγd
    have hev : (Q ∘ γ_r) =ᶠ[𝓝 (0 : ℝ)] fun u => childATap_PhiBlend tr ε_s ε_t0 c_Lam (r + u) θ' w := by
      have hU : IsOpen {u : ℝ | 0 < r + u ∧ r + u < 244 / 256} :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt (continuous_const.add continuous_id) continuous_const)
      filter_upwards [hU.mem_nhds ⟨by linarith, by linarith⟩] with u ⟨hu0, hu1⟩
      dsimp only [Function.comp_apply, Q, γ_r]
      have hfn : ‖euc4FstCLM (euc2ProdToEuc4 ((r + u) • θ, y))‖ = r + u := by
        rw [childATap_fst_euc2Prod_eq, norm_smul, Real.norm_of_nonneg hu0.le, hθ, mul_one]
      rw [childATap_Q_out_eq_PhiBlend_of_le_244 (hr := by linarith [hfn]), hfn,
        childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq, childATap_unitDir_smul_pos φ hu0 θ]
      have hθx : childATap_unitDir φ θ = θ' := childATap_unitDir_smul_pos φ (inv_pos.mpr hr_pos) x
      rw [hθx]
    have h2 : HasDerivAt (fun u => childATap_PhiBlend tr ε_s ε_t0 c_Lam (r + u) θ' w) v_r 0 := by
      have hvr0 : HasDerivAt (fun s => childATap_PhiBlend tr ε_s ε_t0 c_Lam s θ' w) v_r (r + 0) := by rwa [add_zero]
      have hcomp := hvr0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add r)
      rwa [one_smul] at hcomp
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  -- 2. Angular directional derivative `L (perp2D x, 0) = v_θ`.
  set dH_θ := fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((childATap_perp2D θ', 0), 0)
  set v_θ : Euc4 := s_r • euc2ProdToEuc4 (childATap_perp2D θ', 0) +
    (1 - β) • (dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0))
  have hLθ : fderiv ℝ Q z (euc2ProdToEuc4 (childATap_perp2D x, 0)) = v_θ := by
    let γ_θ : ℝ → Euc4 := fun u => euc2ProdToEuc4 (rotAngle2D u x, y)
    have hγ0 : γ_θ 0 = z := by dsimp only [γ_θ]; rw [rotAngle2D_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hγd : HasDerivAt γ_θ (euc2ProdToEuc4 (childATap_perp2D x, 0)) 0 := by
      have hrot : HasDerivAt (fun u => rotAngle2D u x) (childATap_perp2D x) 0 := by
        simpa only [rotAngle2D_zero] using childATap_hasDerivAt_rotAngle2D x 0
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hrot.prodMk (hasDerivAt_const 0 y))
    have h1 := (hγ0 ▸ hQ_diff.hasFDerivAt : HasFDerivAt Q (fderiv ℝ Q z) (γ_θ 0)).comp_hasDerivAt 0 hγd
    have hEq : (Q ∘ γ_θ) = fun u => childATap_PhiBlend tr ε_s ε_t0 c_Lam r (rotAngle2D u θ') w := funext fun u => by
      dsimp only [Function.comp_apply, Q, γ_θ]
      have hfn : ‖euc4FstCLM (euc2ProdToEuc4 (rotAngle2D u x, y))‖ = r := by
        rw [childATap_fst_euc2Prod_eq, norm_rotAngle2D]
      rw [childATap_Q_out_eq_PhiBlend_of_le_244 (hr := by linarith [hfn]), hfn,
        childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq, childATap_unitDir_rotAngle2D]
    have hrot' : HasDerivAt (fun u => rotAngle2D u θ') (childATap_perp2D θ') 0 := by
      simpa only [rotAngle2D_zero] using childATap_hasDerivAt_rotAngle2D θ' 0
    have hd1 : HasDerivAt (fun u => childATap_H_col tr ((rotAngle2D u θ', w), t)) dH_θ 0 := by
      have hfd : HasFDerivAt (childATap_H_col tr) (fderiv ℝ (childATap_H_col tr) ((θ', w), t))
          ((rotAngle2D 0 θ', w), t) := by rw [rotAngle2D_zero]; exact hdH.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 ((hrot'.prodMk (hasDerivAt_const 0 w)).prodMk (hasDerivAt_const 0 t))
    have hd2 : HasDerivAt (fun u => euc2ProdToEuc4 (lam_r • rotAngle2D u θ', w))
        (lam_r • euc2ProdToEuc4 (childATap_perp2D θ', 0)) 0 := by
      have h := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hrot'.const_smul lam_r).prodMk (hasDerivAt_const 0 w))
      convert h using 1
      · funext u; rfl
      · ext i; fin_cases i <;> simp [euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4]
    have h2 : HasDerivAt (fun u => childATap_PhiBlend tr ε_s ε_t0 c_Lam r (rotAngle2D u θ') w) v_θ 0 := by
      have h := (hd1.const_smul (1 - β)).add (hd2.const_smul β)
      convert h using 1
      · funext u; rfl
      · ext i
        simp only [v_θ, s_r, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hEq] at h1; exact h1.unique h2
  -- 3. Vertical directional derivative `L (0, vy) = v_w`.
  have hLy : ∀ vy : Euc 2,
      let dw := σ_tiny • fderiv ℝ (childATap_wInOff ε_t1 sgn) y vy
      fderiv ℝ Q z (euc2ProdToEuc4 (0, vy)) =
        euc2ProdToEuc4 (0, dw) +
          (1 - β) • (fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw)) := fun vy => by
    set dw := σ_tiny • fderiv ℝ (childATap_wInOff ε_t1 sgn) y vy
    let γ_y : ℝ → Euc4 := fun u => euc2ProdToEuc4 (x, y + u • vy)
    have hγ0 : γ_y 0 = z := by dsimp only [γ_y]; rw [zero_smul, add_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hy_d : HasDerivAt (fun u : ℝ => y + u • vy) vy 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const vy).const_add y
      rwa [one_smul] at h1
    have hγd : HasDerivAt γ_y (euc2ProdToEuc4 (0, vy)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk hy_d)
    have h1 := (hγ0 ▸ hQ_diff.hasFDerivAt : HasFDerivAt Q (fderiv ℝ Q z) (γ_y 0)).comp_hasDerivAt 0 hγd
    let wCurve : ℝ → Euc 2 := fun u => WithLp.toLp 2 ![8 * τ, 8 * s] + σ_tiny • childATap_wInOff ε_t1 sgn (y + u • vy)
    have hEq : (Q ∘ γ_y) = fun u => childATap_PhiBlend tr ε_s ε_t0 c_Lam r θ' (wCurve u) := funext fun u => by
      dsimp only [Function.comp_apply, Q, γ_y, wCurve]
      have hfn : ‖euc4FstCLM (euc2ProdToEuc4 (x, y + u • vy))‖ = r := by rw [childATap_fst_euc2Prod_eq]
      rw [childATap_Q_out_eq_PhiBlend_of_le_244 (hr := by linarith [hfn]), hfn,
        childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq]
    have hw_d : HasDerivAt wCurve dw 0 := by
      have hfd := ((contDiff_childATap_wInOff ε_t1 sgn).differentiable (by simp) y).hasFDerivAt
      have hcomp := (show HasFDerivAt (childATap_wInOff ε_t1 sgn) _ (y + (0 : ℝ) • vy) by
        simpa using hfd).comp_hasDerivAt 0 hy_d
      exact (hcomp.const_smul σ_tiny).const_add _
    have hd1 : HasDerivAt (fun u => childATap_H_col tr ((θ', wCurve u), t))
        (fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0)) 0 := by
      have hw0 : wCurve 0 = w := by dsimp only [wCurve, w]; rw [zero_smul, add_zero]
      have hfd : HasFDerivAt (childATap_H_col tr) (fderiv ℝ (childATap_H_col tr) ((θ', w), t))
          ((θ', wCurve 0), t) := by rw [hw0]; exact hdH.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (((hasDerivAt_const 0 θ').prodMk hw_d).prodMk (hasDerivAt_const 0 t))
    have hd2 : HasDerivAt (fun u => euc2ProdToEuc4 (lam_r • θ', wCurve u)) (euc2ProdToEuc4 (0, dw)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (lam_r • θ')).prodMk hw_d)
    have h2 : HasDerivAt (fun u => childATap_PhiBlend tr ε_s ε_t0 c_Lam r θ' (wCurve u))
        (euc2ProdToEuc4 (0, dw) +
          (1 - β) • (fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw))) 0 := by
      have h := (hd1.const_smul (1 - β)).add (hd2.const_smul β)
      convert h using 1
      · funext u; rfl
      · ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hEq] at h1; exact h1.unique h2
  -- 4. Injectivity via orthogonal projection + perturbation bound `η = 1 / (64 * (1 + C0))`.
  have hperp_x : childATap_perp2D x = r • childATap_perp2D θ := by
    ext i; fin_cases i
    · change -x 1 = r * -(r⁻¹ * x 1); field_simp [hr_pos.ne']
    · change x 0 = r * (r⁻¹ * x 0); field_simp [hr_pos.ne']
  have hinj : Function.Injective (fderiv ℝ Q z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set a := ⟪θ, euc4FstCLM v⟫
    set b := ⟪childATap_perp2D θ, euc4FstCLM v⟫
    set b' := b / r
    set vy := euc4SndCLM v
    set dw := σ_tiny • fderiv ℝ (childATap_wInOff ε_t1 sgn) y vy
    have hv_dec : v = a • euc2ProdToEuc4 (θ, 0) + b' • euc2ProdToEuc4 (childATap_perp2D x, 0) +
        euc2ProdToEuc4 (0, vy) := by
      have hbr : b' • childATap_perp2D x = b • childATap_perp2D θ := by
        dsimp only [b']; rw [hperp_x, smul_smul, div_mul_cancel₀ b hr_pos.ne']
      have hfx : euc4FstCLM v = a • θ + b' • childATap_perp2D x := by
        rw [hbr]; exact childATap_decomp_ortho hθ (euc4FstCLM v)
      have hv_id : v = euc2ProdToEuc4 (euc4FstCLM v, vy) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
      rw [hv_id, hfx]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    set err : Euc4 := b' • ((1 - β) • (dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0))) +
      (1 - β) • (fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw))
    have hsum0 : a • v_r + (b' * s_r) • euc2ProdToEuc4 (childATap_perp2D θ', 0) +
        euc2ProdToEuc4 (0, dw) + err = 0 := by
      have h1 := congrArg (fderiv ℝ Q z) hv_dec
      rw [hv, map_add, map_add, ContinuousLinearMap.map_smul (fderiv ℝ Q z) a (euc2ProdToEuc4 (θ, 0)),
        ContinuousLinearMap.map_smul (fderiv ℝ Q z) b' (euc2ProdToEuc4 (childATap_perp2D x, 0)),
        hLr, hLθ, hLy vy] at h1
      ext i
      have hi := congrArg (fun u : Euc4 => u i) h1
      simp only [v_θ, err, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith only [hi]
    have herr_le : ‖err‖ ≤ η * (|b'| + ‖dw‖) := by
      have h1 := cb.hDθ_near hθ' hw_le ht0 ht1
      have h2 := cb.hDw_near hθ' hw_le ht0 ht1 dw
      calc ‖err‖
          ≤ ‖b' • ((1 - β) • (dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0)))‖ +
              ‖(1 - β) • (fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw))‖ :=
            norm_add_le _ _
        _ = |b'| * (1 - β) * ‖dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0)‖ +
              (1 - β) * ‖fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw)‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (show 0 ≤ 1 - β by linarith only [hβ.2]), mul_assoc]
        _ ≤ |b'| * η + η * ‖dw‖ := by
            have hA : |b'| * (1 - β) * ‖dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0)‖ ≤ |b'| * η := by
              have h1' : (1 - β) * ‖dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0)‖ ≤ η := by
                nlinarith only [hβ.1, hβ.2, h1, norm_nonneg (dH_θ - euc2ProdToEuc4 (childATap_perp2D θ', 0))]
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1' (abs_nonneg b')
            have hB : (1 - β) * ‖fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw)‖ ≤ η * ‖dw‖ := by
              nlinarith only [hβ.1, hβ.2, h2, norm_nonneg (fderiv ℝ (childATap_H_col tr) ((θ', w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw))]
            linarith only [hA, hB]
        _ = η * (|b'| + ‖dw‖) := by ring
    -- Project along `θ'` to bound `|a| * P ≤ ‖err‖`.
    have haP_le : |a| * P ≤ η * (|b'| + ‖dw‖) := by
      have hi := congrArg (fun u : Euc4 => ⟪θ', euc4FstCLM u⟫) hsum0
      simp only [map_add, map_smul, childATap_fst_euc2Prod_eq, map_zero, inner_add_right,
        real_inner_smul_right, inner_self_childATap_perp2D, inner_zero_right, mul_zero, add_zero] at hi
      have habs : |a * ⟪θ', euc4FstCLM v_r⟫| ≤ ‖err‖ := by
        have heq : a * ⟪θ', euc4FstCLM v_r⟫ = -⟪θ', euc4FstCLM err⟫ := by linarith
        rw [heq, abs_neg]
        have hcs := abs_real_inner_le_norm θ' (euc4FstCLM err)
        rw [hθ', one_mul] at hcs
        exact hcs.trans (childATap_norm_fst_le err)
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hP_pos hP_le)] at habs
      have h1 : |a| * P ≤ |a| * ⟪θ', euc4FstCLM v_r⟫ := mul_le_mul_of_nonneg_left hP_le (abs_nonneg a)
      exact (h1.trans habs).trans herr_le
    have havr_le : ‖a • v_r‖ ≤ C0 * η * (|b'| + ‖dw‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |a| * ‖v_r‖ ≤ |a| * (C0 * P) := mul_le_mul_of_nonneg_left hvr_n (abs_nonneg a)
        _ = C0 * (|a| * P) := by ring
        _ ≤ C0 * (η * (|b'| + ‖dw‖)) := mul_le_mul_of_nonneg_left haP_le (by linarith [hC0_ge4])
        _ = C0 * η * (|b'| + ‖dw‖) := by ring
    -- Project along `perp2D θ'` and `snd`.
    have hb'_le : (1 / 2 : ℝ) * |b'| ≤ (1 + C0) * η * (|b'| + ‖dw‖) := by
      have hi := congrArg (fun u : Euc4 => ⟪childATap_perp2D θ', euc4FstCLM u⟫) hsum0
      simp only [map_add, map_smul, childATap_fst_euc2Prod_eq, map_zero, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_childATap_perp2D, hθ', one_pow,
        mul_one, inner_zero_right, add_zero] at hi
      have heq : b' * s_r = -⟪childATap_perp2D θ', euc4FstCLM (a • v_r + err)⟫ := by
        rw [map_add, map_smul, inner_add_right, real_inner_smul_right]; linarith
      have habs : |b' * s_r| ≤ ‖a • v_r‖ + ‖err‖ := by
        rw [heq, abs_neg]
        have hcs := abs_real_inner_le_norm (childATap_perp2D θ') (euc4FstCLM (a • v_r + err))
        rw [norm_childATap_perp2D, hθ', one_mul] at hcs
        exact hcs.trans ((childATap_norm_fst_le _).trans (norm_add_le _ _))
      rw [abs_mul, abs_of_pos (show 0 < s_r by linarith [hsr_ge])] at habs
      have h1 : (1 / 2 : ℝ) * |b'| ≤ |b'| * s_r := by nlinarith [hsr_ge, abs_nonneg b']
      linarith [h1, habs, havr_le, herr_le]
    have hdw_le : ‖dw‖ ≤ (1 + C0) * η * (|b'| + ‖dw‖) := by
      have hsnd := congrArg euc4SndCLM hsum0
      simp only [map_add, map_smul, childATap_snd_euc2Prod_eq, map_zero, smul_zero, add_zero] at hsnd
      have heq : dw = -euc4SndCLM (a • v_r + err) := by
        rw [map_add, map_smul]; exact eq_neg_of_add_eq_zero_left (by rw [← hsnd]; abel)
      calc ‖dw‖ = ‖-euc4SndCLM (a • v_r + err)‖ := by rw [heq]
        _ = ‖euc4SndCLM (a • v_r + err)‖ := norm_neg _
        _ ≤ ‖a • v_r‖ + ‖err‖ := (childATap_norm_snd_le _).trans (norm_add_le _ _)
        _ ≤ (1 + C0) * η * (|b'| + ‖dw‖) := by linarith [havr_le, herr_le]
    have hη_simp : (1 + C0) * η = 1 / 64 := by
      dsimp only [η]; field_simp [show (1 + C0) ≠ 0 by linarith [hC0_ge4]]
    rw [hη_simp] at hb'_le hdw_le
    have hb'0 : b' = 0 := abs_eq_zero.mp (by linarith [abs_nonneg b', norm_nonneg dw])
    have hdw0 : dw = 0 := norm_eq_zero.mp (by linarith [abs_nonneg b', norm_nonneg dw])
    have ha0 : a = 0 := by
      rw [hb'0, hdw0, abs_zero, norm_zero, add_zero, mul_zero] at haP_le
      exact abs_eq_zero.mp (by nlinarith [hP_pos, abs_nonneg a])
    have hvy0 : vy = 0 := by
      have h1 : fderiv ℝ (childATap_wInOff ε_t1 sgn) y vy = 0 := (smul_eq_zero.mp hdw0).resolve_left hσ0.ne'
      exact (childATap_wInOff_bij_fderiv hp.hεt1_pos sgn (by linarith)).1 (h1.trans (map_zero _).symm)
    rw [hv_dec, ha0, hb'0, hvy0, zero_smul, zero_smul, add_zero, zero_add]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

omit [SecondCountableTopology M] in
/-- **Master Outer `fderiv` Bijectivity Theorem (`childATap_Q_out_bijective_fderiv`)**:
`fderiv ℝ (childATap_Q_out ...)` is bijective at EVERY point of `{29/32 ≤ ‖fst z‖ ≤ 1, ‖snd z‖ ≤ 1}`
for EVERY `σ_tiny ∈ (0, 1]` and EVERY tight `S2BShellParams` satisfying `ε_s + 4 ε_t0 ≤ cb.δ_H` and
`cb.M_H * (ε_s + 4 ε_t0) ≤ c_Lam / 64`! -/
theorem childATap_Q_out_bijective_fderiv
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hc0 : 0 < c_Lam) (hc_half : c_Lam ≤ 1 / 2)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam) z) := by
  by_cases hr236 : 236 / 256 < ‖euc4FstCLM z‖
  · have hev : childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam =ᶠ[𝓝 z]
        childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny := by
      filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hr236] with q hq
      exact childATap_Q_out_eq_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam hq.le
    rw [hev.fderiv_eq]
    exact childATap_01c3_H_entry_bij_fderiv cb hp hτ hs hσ0 hσ1 ht_δH (by linarith) hz2 hz3
  · exact childATap_01c3_blend_bij_fderiv cb hp hτ hs hσ0 hσ1 hc0 hc_half ht_δH ht_cLam hz1 (le_of_not_gt hr236) hz3

end ChildATapOuterFDerivBij

#print axioms Poincare4DModern.Core.childATap_Q_out_bijective_fderiv

end Poincare4DModern.Core
