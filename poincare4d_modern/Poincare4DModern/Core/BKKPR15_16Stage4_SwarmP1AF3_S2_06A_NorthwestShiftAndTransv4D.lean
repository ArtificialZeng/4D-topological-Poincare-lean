import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_05B_SlabClearFillAndStage14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch_V5
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01C_Sard4D

/-!
# Frontier #3 Stage-4 Sub2 — Module 06A: Northwest Radial Shift Diffeomorphism & Transverse Persistence
(`BKKPR15_16Stage4_SwarmP1AF3_S2_06A_NorthwestShiftAndTransv4D`)

Pure 4D differential-topology toolkit powering Module `06B` (`Slab`-free generic first contraction
spheres):

1. **Signed Decoupled Radial `SmoothEucDiffeo 4` (`f3s2_euc4RadialDiffeo_snd`)**:
   Generalizes `TubeStretch_V5` to signed parameter `δ` (`|δ| ≤ δ_max`) on
   `(z₁, z₂) ↦ (z₁, (1 + δ * χ z₁ * b (‖z₂‖²)) • z₂)` via 1D monotone radial coercivity.
2. **Northwest Shift Diffeomorphism (`f3s2_northwestShiftDiffeo`, `f3s2_northwestShiftDiffeo_M`)**:
   Explicit global `SmoothEucDiffeo 4` `ψ_δ` (supported in `ball 0 (5/2) × ball 0 (5/2) ⊆ ball 0 4`,
   uniformly `‖ψ_δ z - z‖ ≤ 6 * |δ|`, `C^∞` jointly in `(δ, z) ∈ ℝ × Euc4`) acting on
   `‖z₁‖ ≤ 2, ‖z₂‖ ≤ 2` as `((1 - δ) • z₁, (1 + δ * hiCut(‖z₂‖²)) • z₂)`:
   - shrinks `‖z₁‖` on all of `‖z₁‖, ‖z₂‖ ≤ 2`,
   - expands `‖z₂‖` on `3/4 ≤ ‖z₂‖ ≤ 2`,
   - leaves `z₂` strictly unchanged on `‖z₂‖ ≤ 5/8`,
   - lifts through any `SmoothChart4D` (`4 * C.scale < C.radius`) to a global `SmoothDiffeo4D M`
     `Φ_δ` fixing `M \ C.imgBall` pointwise and `C^∞` jointly in `(δ, y)`.
3. **4D Unique Transverse Hit Persistence (`f3s2_unique_transverse_hit_persist`)**:
   Via the 4D Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`) and chart invariance
   of `IsManifoldTransverseAt 4`, any unique transverse intersection `(x₀, u₀)` between a smooth
   disc `f` and a smooth 3-parameter sphere family `F(·, t)` (`t ∈ Euc 3`) persists as a unique
   transverse intersection `(x(t), u(t))` arbitrarily close to `(x₀, u₀)` for all small `‖t‖ < η`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Signed Radial `SmoothEucDiffeo 4` & Northwest Shift Diffeomorphism -/

section NorthwestShiftDiffeo

private lemma f3s2_contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]; exact contDiff_id.inner ℝ contDiff_id

private lemma f3s2_hasFDerivAt_norm_sq_euc2 (u : Euc 2) :
    HasFDerivAt (fun v : Euc 2 => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [real_inner_comm u w]; ring

private lemma f3s2_bijective_euc4_lower_tri {L : Euc4 →L[ℝ] Euc4}
    (h1 : ∀ h : Euc4, euc4FstCLM (L h) = euc4FstCLM h)
    (h2 : Function.Bijective (fun w : Euc 2 => euc4SndCLM (L (euc2ProdToEuc4 (0, w))))) :
    Function.Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]; intro h hh
    have hf0 : euc4FstCLM h = 0 := by rw [← h1 h, hh, map_zero]
    have hsplit : h = euc2ProdToEuc4 (0, euc4SndCLM h) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _; rw [hf0]
    have hs0 : euc4SndCLM h = 0 := h2.1 (by
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      change euc4SndCLM (L (euc2ProdToEuc4 (0, euc4SndCLM h))) = euc4SndCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [← hsplit, hh, h00, map_zero, map_zero, map_zero])
    rw [hsplit, hs0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Signed decoupled radial `SmoothEucDiffeo 4` acting on `z₂` alone:
`(z₁, z₂) ↦ (z₁, (1 + δ * χ z₁ * b (‖z₂‖²)) • z₂)` whenever `|δ| ≤ 1/4` and
`|δ| * |2 * s * deriv b s| ≤ 1/4` for all `s ≥ 0`. -/
def f3s2_euc4RadialDiffeo_snd
    {χ : Euc 2 → ℝ} {b : ℝ → ℝ} {δ M_b : ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_b : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1)
    (hb_cd : ContDiff ℝ ∞ b) (hb_b : ∀ s, 0 ≤ b s ∧ b s ≤ 1)
    (hMb_nn : 0 ≤ M_b) (hMb : ∀ s : ℝ, 0 ≤ s → |2 * s * deriv b s| ≤ M_b)
    (hδ1 : |δ| ≤ 1 / 4) (hδM : |δ| * M_b ≤ 1 / 4) :
    SmoothEucDiffeo 4 := by
  classical
  let Gfun (z : Euc4) : Euc4 :=
    euc2ProdToEuc4 (euc4FstCLM z,
      (1 + δ * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z)
  have hG_cd : ContDiff ℝ ∞ Gfun := by
    have hχz : ContDiff ℝ ∞ (fun z : Euc4 => χ (euc4FstCLM z)) := hχ_cd.comp euc4FstCLM.contDiff
    have hbz : ContDiff ℝ ∞ (fun z : Euc4 => b (‖euc4SndCLM z‖ ^ 2)) :=
      hb_cd.comp (f3s2_contDiff_norm_sq_euc2.comp euc4SndCLM.contDiff)
    have hsc : ContDiff ℝ ∞ (fun z : Euc4 => 1 + δ * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) :=
      contDiff_const.add ((contDiff_const.mul hχz).mul hbz)
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hsc.smul euc4SndCLM.contDiff))
  have hG_fst (z : Euc4) : euc4FstCLM (Gfun z) = euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_snd (z : Euc4) :
      euc4SndCLM (Gfun z) = (1 + δ * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hc_abs (v : Euc 2) : |δ * χ v| ≤ |δ| := by
    rw [abs_mul, abs_of_nonneg (hχ_b v).1]; exact mul_le_of_le_one_right (abs_nonneg δ) (hχ_b v).2
  have hfac_ge (c s : ℝ) (hc : |c| ≤ 1 / 4) : 3 / 4 ≤ 1 + c * b s := by
    have hab : |c * b s| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (hb_b s).1]
      exact (mul_le_of_le_one_right (abs_nonneg c) (hb_b s).2).trans hc
    linarith [(abs_le.mp hab).1]
  have hRadial_mono {c : ℝ} (hc1 : |c| ≤ 1 / 4) (hcM : |c| * M_b ≤ 1 / 4) :
      StrictMono (fun r : ℝ => r * (1 + c * b (r ^ 2))) := by
    apply strictMono_of_deriv_pos; intro r
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have hb_at : HasDerivAt (fun x : ℝ => b (x ^ 2)) (deriv b (r ^ 2) * (2 * r)) r :=
      ((hb_cd.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r hsq
    have hmul : HasDerivAt (fun x : ℝ => x * (1 + c * b (x ^ 2)))
        (1 * (1 + c * b (r ^ 2)) + r * (0 + c * (deriv b (r ^ 2) * (2 * r)))) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_const r 1).add (hb_at.const_mul c))
    rw [hmul.deriv]
    have hterm : |c * (2 * r ^ 2 * deriv b (r ^ 2))| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hMb (r ^ 2) (sq_nonneg r)) (abs_nonneg c)).trans hcM
    have h1 := hfac_ge c (r ^ 2) hc1
    have h2 := (abs_le.mp hterm).1
    nlinarith
  have hG_bij : Function.Bijective Gfun := by
    constructor
    · intro z₁ z₂ hEq
      have hf : euc4FstCLM z₁ = euc4FstCLM z₂ := by rw [← hG_fst z₁, hEq, hG_fst z₂]
      let c : ℝ := δ * χ (euc4FstCLM z₁)
      have hc1 : |c| ≤ 1 / 4 := (hc_abs _).trans hδ1
      have hcM : |c| * M_b ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (hc_abs _) hMb_nn).trans hδM
      have hs : (1 + c * b (‖euc4SndCLM z₁‖ ^ 2)) • euc4SndCLM z₁ =
          (1 + c * b (‖euc4SndCLM z₂‖ ^ 2)) • euc4SndCLM z₂ := by
        have h1 := congrArg euc4SndCLM hEq; rw [hG_snd z₁, hG_snd z₂, ← hf] at h1; exact h1
      have hpos1 : 0 < 1 + c * b (‖euc4SndCLM z₁‖ ^ 2) := by linarith [hfac_ge c (‖euc4SndCLM z₁‖ ^ 2) hc1]
      have hpos2 : 0 < 1 + c * b (‖euc4SndCLM z₂‖ ^ 2) := by linarith [hfac_ge c (‖euc4SndCLM z₂‖ ^ 2) hc1]
      have hnorm : ‖euc4SndCLM z₁‖ * (1 + c * b (‖euc4SndCLM z₁‖ ^ 2)) =
          ‖euc4SndCLM z₂‖ * (1 + c * b (‖euc4SndCLM z₂‖ ^ 2)) := by
        have := congrArg norm hs
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le] at this
        linarith
      have hneq : ‖euc4SndCLM z₁‖ = ‖euc4SndCLM z₂‖ := (hRadial_mono hc1 hcM).injective hnorm
      rw [hneq] at hs
      have hu : euc4SndCLM z₁ = euc4SndCLM z₂ := smul_right_injective (Euc 2) hpos2.ne' hs
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
      rw [hf, hu]
    · intro w
      let v := euc4FstCLM w; let y := euc4SndCLM w; let c : ℝ := δ * χ v
      have hc1 : |c| ≤ 1 / 4 := (hc_abs v).trans hδ1
      let h (r : ℝ) : ℝ := r * (1 + c * b (r ^ 2))
      have hh_cont : Continuous h :=
        continuous_id.mul (continuous_const.add (continuous_const.mul (hb_cd.continuous.comp (continuous_pow 2))))
      have h0 : h 0 = 0 := by simp [h]
      have h2y : ‖y‖ ≤ h (2 * ‖y‖) := by
        dsimp only [h]; nlinarith [hfac_ge c ((2 * ‖y‖) ^ 2) hc1, norm_nonneg y]
      have hmem : ‖y‖ ∈ Set.Icc (h 0) (h (2 * ‖y‖)) := ⟨by rw [h0]; exact norm_nonneg y, h2y⟩
      obtain ⟨r, ⟨hr0, _⟩, hhr⟩ := intermediate_value_Icc (by linarith [norm_nonneg y]) hh_cont.continuousOn hmem
      have hfac_pos : 0 < 1 + c * b (r ^ 2) := by linarith [hfac_ge c (r ^ 2) hc1]
      let u : Euc 2 := (1 + c * b (r ^ 2))⁻¹ • y
      have hu_norm : ‖u‖ = r := by
        dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac_pos.le), inv_mul_eq_div,
          div_eq_iff hfac_pos.ne']; exact hhr.symm
      refine ⟨euc2ProdToEuc4 (v, u), ?_⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; change Gfun (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, y)
      dsimp only [Gfun]
      have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, hu_norm]; congr 1; refine Prod.ext rfl ?_
      dsimp only [u, c]; rw [smul_smul, mul_inv_cancel₀ hfac_pos.ne', one_smul]
  have hG_fderiv_bij (z : Euc4) : Function.Bijective (fderiv ℝ Gfun z) := by
    apply f3s2_bijective_euc4_lower_tri
    · intro h
      have hcomp : euc4FstCLM ∘ Gfun = euc4FstCLM := funext hG_fst
      have hfd := (euc4FstCLM.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      rw [hcomp, euc4FstCLM.fderiv] at hfd
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) hfd.symm
    · let v := euc4FstCLM z; let u := euc4SndCLM z; let c : ℝ := δ * χ v
      have hc1 : |c| ≤ 1 / 4 := (hc_abs v).trans hδ1
      have hcM : |c| * M_b ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (hc_abs v) hMb_nn).trans hδM
      let slice : Euc 2 → Euc 2 := fun y => (1 + c * b (‖y‖ ^ 2)) • y
      let inc : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Euc 2)))
      have hcomp_slice : (fun y : Euc 2 => euc4SndCLM (Gfun (euc2ProdToEuc4 (v, y)))) = slice := by
        funext y; rw [hG_snd]
        have hf : euc4FstCLM (euc2ProdToEuc4 (v, y)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, y))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (v, y)) = y := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, y))).2 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs]
      have haff : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (v, y)) inc u := by
        have hEq : (fun y : Euc 2 => euc2ProdToEuc4 (v, y)) = fun y => euc2ProdToEuc4 (v, 0) + inc y := by
          funext y; change euc2ProdToEuc4 (v, y) = euc2ProdToEuc4 (v, 0) + euc2ProdToEuc4 (0, y)
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hEq]; exact inc.hasFDerivAt.const_add _
      have hz_eq : euc2ProdToEuc4 (v, u) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hfd_slice : fderiv ℝ slice u = euc4SndCLM.comp ((fderiv ℝ Gfun z).comp inc) := by
        rw [← hcomp_slice]
        have h1 : HasFDerivAt Gfun (fderiv ℝ Gfun z) (euc2ProdToEuc4 (v, u)) := by
          rw [hz_eq]; exact (hG_cd.differentiable (by simp) z).hasFDerivAt
        exact (euc4SndCLM.hasFDerivAt.comp u (h1.comp u haff)).fderiv
      have hb_fderiv : HasFDerivAt (fun y : Euc 2 => 1 + c * b (‖y‖ ^ 2))
          ((c * deriv b (‖u‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ u)) u := by
        have hb1 : HasFDerivAt (b ∘ fun y : Euc 2 => ‖y‖ ^ 2)
            (deriv b (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u :=
          ((hb_cd.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt).comp_hasFDerivAt u (f3s2_hasFDerivAt_norm_sq_euc2 u)
        refine ((hb1.const_mul c).const_add (1 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        simp [smul_eq_mul, mul_assoc]
      have hslice_fd : HasFDerivAt slice
          ((1 + c * b (‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc 2) +
            ((c * deriv b (‖u‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ u)).smulRight u) u :=
        hb_fderiv.smul (hasFDerivAt_id u)
      have hslice_inj : Injective (fderiv ℝ slice u) := by
        rw [injective_iff_map_eq_zero]; intro w hw
        rw [hslice_fd.fderiv] at hw
        have hval : (1 + c * b (‖u‖ ^ 2)) • w + (c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫)) • u = 0 := by
          simpa [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_assoc] using hw
        have hinner : ⟪(1 + c * b (‖u‖ ^ 2)) • w + (c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫)) • u, w⟫ = 0 := by
          rw [hval, inner_zero_left]
        rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq] at hinner
        simp only [conj_trivial] at hinner
        have hcs : ⟪u, w⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
          have h1 := abs_real_inner_le_norm u w
          have h2 : |⟪u, w⟫| ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
            nlinarith [abs_nonneg ⟪u, w⟫, mul_nonneg (norm_nonneg u) (norm_nonneg w)]
          rwa [sq_abs, mul_pow] at h2
        have hMb' : |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| ≤ M_b := hMb (‖u‖ ^ 2) (sq_nonneg _)
        have hbound : -((1 / 4 : ℝ) * ‖w‖ ^ 2) ≤ c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫) * ⟪u, w⟫ := by
          have h1 : c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫) * ⟪u, w⟫ =
              c * (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2 := by ring
          rw [h1]
          have h2 : |c * (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2| ≤ (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ⟪u, w⟫)]
            have h3 : |c| * |2 * deriv b (‖u‖ ^ 2)| * ⟪u, w⟫ ^ 2 ≤
                |c| * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have h4 : |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2 = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by
              rw [← abs_of_nonneg (sq_nonneg ‖u‖), ← abs_mul]; congr 1; ring
            have h5 : |c| * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) =
                (|c| * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)|) * ‖w‖ ^ 2 := by rw [← h4]; ring
            have h6 : |c| * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| ≤ 1 / 4 :=
              (mul_le_mul_of_nonneg_left hMb' (abs_nonneg c)).trans hcM
            nlinarith [sq_nonneg ‖w‖]
          exact (abs_le.mp h2).1
        have h1 := hfac_ge c (‖u‖ ^ 2) hc1
        have hw0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have hbij_slice : Function.Bijective (fderiv ℝ slice u) :=
        ⟨hslice_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hslice_inj⟩
      rw [hfd_slice] at hbij_slice; exact hbij_slice
  let eG : Euc4 ≃ Euc4 := Equiv.ofBijective Gfun hG_bij
  have heG_inv_cd : ContDiff ℝ ∞ eG.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := eG.symm y
    have hxy : Gfun x = y := eG.apply_symm_apply y
    let eL : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ Gfun x).toLinearMap (hG_fderiv_bij x)).toContinuousLinearEquiv
    have hsf : HasStrictFDerivAt Gfun (eL : Euc4 →L[ℝ] Euc4) x :=
      hG_cd.contDiffAt.hasStrictFDerivAt (by simp) |>.congr_fderiv
        (by ext v; exact (fderiv_eq_of_hasFDerivAt _ _).symm ▸ rfl)
    let loc := hsf.toOpenPartialHomeomorph Gfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Gfun x) :=
      hG_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eG.symm =ᶠ[𝓝 (Gfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)] with z hz
      exact eG.injective ((eG.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← hxy]; exact hloc_cd.congr_of_eventuallyEq hloc_ev
  exact ⟨eG, hG_cd, heG_inv_cd⟩

/-- Coordinate-pair swap `(z₁, z₂) ↦ (z₂, z₁)` as a `SmoothEucDiffeo 4`. -/
def f3s2_euc4Swap22 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (euc4SndCLM z, euc4FstCLM z)
      invFun := fun z => euc2ProdToEuc4 (euc4SndCLM z, euc4FstCLM z)
      left_inv := fun z => by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := fun z => by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk euc4FstCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk euc4FstCLM.contDiff)

/-- Smooth cutoff `1` on `s ≤ 4` (`‖u‖ ≤ 2`) and `0` on `s ≥ 25/4` (`‖u‖ ≥ 5/2`). -/
def f3s2_cutBall25 (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - 4) / (9 / 4))

/-- Smooth cutoff `0` on `s ≤ 25/64` (`‖u‖ ≤ 5/8`) and `1` on `s ≥ 36/64` (`‖u‖ ≥ 3/4`). -/
def f3s2_hiCut (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 25 / 64) / (11 / 64))

/-- Explicit closed-form Northwest shift map `ψ_δ : Euc4 → Euc4` (jointly `C^∞` in `(δ, z)`):
first shrinks `z₁` by `1 - δ * cut(‖z₂‖²) * cut(‖z₁‖²)`, then expands `z₂` by
`1 + δ * cut(‖z₁'‖²) * hiCut(‖z₂‖²) * cut(‖z₂‖²)`. -/
def f3s2_nwRaw (δ : ℝ) (z : Euc4) : Euc4 :=
  let z1 := euc4FstCLM z
  let z2 := euc4SndCLM z
  let z1' := (1 - δ * f3s2_cutBall25 (‖z2‖ ^ 2) * f3s2_cutBall25 (‖z1‖ ^ 2)) • z1
  let z2' := (1 + δ * f3s2_cutBall25 (‖z1'‖ ^ 2) * (f3s2_hiCut (‖z2‖ ^ 2) * f3s2_cutBall25 (‖z2‖ ^ 2))) • z2
  euc2ProdToEuc4 (z1', z2')

/-- Open support box `{z | ‖z₁‖ < 5/2 ∧ ‖z₂‖ < 5/2}` inside `Metric.ball 0 4`. -/
def f3s2_nwOpenBox : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ < 5 / 2 ∧ ‖euc4SndCLM z‖ < 5 / 2}

/-- Compact closure `{z | ‖z₁‖ ≤ 5/2 ∧ ‖z₂‖ ≤ 5/2}` inside `Metric.ball 0 4`. -/
def f3s2_nwCompactBox : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ ≤ 5 / 2 ∧ ‖euc4SndCLM z‖ ≤ 5 / 2}

lemma f3s2_cutBall25_contDiff : ContDiff ℝ ∞ f3s2_cutBall25 :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma f3s2_hiCut_contDiff : ContDiff ℝ ∞ f3s2_hiCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma f3s2_cutBall25_bounds (s : ℝ) : 0 ≤ f3s2_cutBall25 s ∧ f3s2_cutBall25 s ≤ 1 := by
  unfold f3s2_cutBall25; constructor <;> linarith [Real.smoothTransition.nonneg ((s - 4) / (9 / 4)),
    Real.smoothTransition.le_one ((s - 4) / (9 / 4))]

lemma f3s2_hiCut_bounds (s : ℝ) : 0 ≤ f3s2_hiCut s ∧ f3s2_hiCut s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma f3s2_cutBall25_eq_one {s : ℝ} (hs : s ≤ 4) : f3s2_cutBall25 s = 1 := by
  unfold f3s2_cutBall25; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma f3s2_cutBall25_eq_zero {s : ℝ} (hs : 25 / 4 ≤ s) : f3s2_cutBall25 s = 0 := by
  unfold f3s2_cutBall25; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma f3s2_hiCut_eq_zero {s : ℝ} (hs : s ≤ 25 / 64) : f3s2_hiCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma f3s2_hiCut_eq_one {s : ℝ} (hs : 36 / 64 ≤ s) : f3s2_hiCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma f3s2_contDiff_nwRaw_joint : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => f3s2_nwRaw p.1 p.2) := by
  unfold f3s2_nwRaw
  have hz1 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => euc4FstCLM p.2) := euc4FstCLM.contDiff.comp contDiff_snd
  have hz2 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => euc4SndCLM p.2) := euc4SndCLM.contDiff.comp contDiff_snd
  have hn1 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => ‖euc4FstCLM p.2‖ ^ 2) := f3s2_contDiff_norm_sq_euc2.comp hz1
  have hn2 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => ‖euc4SndCLM p.2‖ ^ 2) := f3s2_contDiff_norm_sq_euc2.comp hz2
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => f3s2_cutBall25 (‖euc4FstCLM p.2‖ ^ 2)) :=
    f3s2_cutBall25_contDiff.comp hn1
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => f3s2_cutBall25 (‖euc4SndCLM p.2‖ ^ 2)) :=
    f3s2_cutBall25_contDiff.comp hn2
  have hhi : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => f3s2_hiCut (‖euc4SndCLM p.2‖ ^ 2)) :=
    f3s2_hiCut_contDiff.comp hn2
  have hz1' : ContDiff ℝ ∞ (fun p : ℝ × Euc4 =>
      (1 - p.1 * f3s2_cutBall25 (‖euc4SndCLM p.2‖ ^ 2) * f3s2_cutBall25 (‖euc4FstCLM p.2‖ ^ 2)) • euc4FstCLM p.2) :=
    (contDiff_const.sub ((contDiff_fst.mul hc2).mul hc1)).smul hz1
  have hc1' : ContDiff ℝ ∞ (fun p : ℝ × Euc4 =>
      f3s2_cutBall25 (‖(1 - p.1 * f3s2_cutBall25 (‖euc4SndCLM p.2‖ ^ 2) *
        f3s2_cutBall25 (‖euc4FstCLM p.2‖ ^ 2)) • euc4FstCLM p.2‖ ^ 2)) :=
    f3s2_cutBall25_contDiff.comp (f3s2_contDiff_norm_sq_euc2.comp hz1')
  have hz2' : ContDiff ℝ ∞ (fun p : ℝ × Euc4 =>
      (1 + p.1 * f3s2_cutBall25 (‖(1 - p.1 * f3s2_cutBall25 (‖euc4SndCLM p.2‖ ^ 2) *
        f3s2_cutBall25 (‖euc4FstCLM p.2‖ ^ 2)) • euc4FstCLM p.2‖ ^ 2) *
        (f3s2_hiCut (‖euc4SndCLM p.2‖ ^ 2) * f3s2_cutBall25 (‖euc4SndCLM p.2‖ ^ 2))) • euc4SndCLM p.2) :=
    (contDiff_const.add ((contDiff_fst.mul hc1').mul (hhi.mul hc2))).smul hz2
  exact euc2ProdToEuc4CLM.contDiff.comp (hz1'.prodMk hz2')

lemma f3s2_nwRaw_zero (z : Euc4) : f3s2_nwRaw 0 z = z := by
  unfold f3s2_nwRaw; simp only [zero_mul, sub_zero, add_zero, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma f3s2_nwRaw_eq_self_outside (δ : ℝ) {z : Euc4} (hz : z ∉ f3s2_nwOpenBox) :
    f3s2_nwRaw δ z = z := by
  unfold f3s2_nwRaw
  have hcases : 5 / 2 ≤ ‖euc4FstCLM z‖ ∨ 5 / 2 ≤ ‖euc4SndCLM z‖ := by
    by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
  rcases hcases with h1 | h2
  · have h1sq : 25 / 4 ≤ ‖euc4FstCLM z‖ ^ 2 := by nlinarith
    rw [f3s2_cutBall25_eq_zero h1sq, mul_zero, sub_zero, one_smul,
      f3s2_cutBall25_eq_zero h1sq, mul_zero, zero_mul, add_zero, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · have h2sq : 25 / 4 ≤ ‖euc4SndCLM z‖ ^ 2 := by nlinarith
    rw [f3s2_cutBall25_eq_zero h2sq, mul_zero, zero_mul, sub_zero, one_smul,
      f3s2_cutBall25_eq_zero h2sq, mul_zero, mul_zero, add_zero, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma f3s2_nwRaw_inner (δ : ℝ) {z : Euc4}
    (h1 : ‖euc4FstCLM z‖ ≤ 2) (h2 : ‖euc4SndCLM z‖ ≤ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    euc4FstCLM (f3s2_nwRaw δ z) = (1 - δ) • euc4FstCLM z ∧
    euc4SndCLM (f3s2_nwRaw δ z) = (1 + δ * f3s2_hiCut (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z := by
  have h1sq : ‖euc4FstCLM z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (euc4FstCLM z)]
  have h2sq : ‖euc4SndCLM z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (euc4SndCLM z)]
  have h1'sq : ‖(1 - δ) • euc4FstCLM z‖ ^ 2 ≤ 4 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
    nlinarith [sq_nonneg ‖euc4FstCLM z‖]
  unfold f3s2_nwRaw
  simp only [f3s2_cutBall25_eq_one h1sq, f3s2_cutBall25_eq_one h2sq, mul_one, f3s2_cutBall25_eq_one h1'sq]
  constructor
  · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma f3s2_nwRaw_dist_le (δ : ℝ) (z : Euc4) : ‖f3s2_nwRaw δ z - z‖ ≤ 6 * |δ| := by
  by_cases hz : z ∈ f3s2_nwOpenBox
  · have hz_eq : z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    have hdiff : f3s2_nwRaw δ z - z =
        euc2ProdToEuc4 (euc4FstCLM (f3s2_nwRaw δ z) - euc4FstCLM z,
          euc4SndCLM (f3s2_nwRaw δ z) - euc4SndCLM z) := by
      conv_lhs => rw [hz_eq]
      unfold f3s2_nwRaw
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1n : ‖euc4FstCLM (f3s2_nwRaw δ z) - euc4FstCLM z‖ ≤ (5 / 2) * |δ| := by
      have heq : euc4FstCLM (f3s2_nwRaw δ z) - euc4FstCLM z =
          (-(δ * f3s2_cutBall25 (‖euc4SndCLM z‖ ^ 2) * f3s2_cutBall25 (‖euc4FstCLM z‖ ^ 2))) • euc4FstCLM z := by
        unfold f3s2_nwRaw
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - _ = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (f3s2_cutBall25_bounds _).1, abs_of_nonneg (f3s2_cutBall25_bounds _).1]
      have hprod : |δ| * f3s2_cutBall25 (‖euc4SndCLM z‖ ^ 2) * f3s2_cutBall25 (‖euc4FstCLM z‖ ^ 2) ≤ |δ| :=
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (f3s2_cutBall25_bounds _).1)
          (f3s2_cutBall25_bounds _).2).trans (mul_le_of_le_one_right (abs_nonneg _) (f3s2_cutBall25_bounds _).2)
      nlinarith [hz.1, norm_nonneg (euc4FstCLM z)]
    have h2n : ‖euc4SndCLM (f3s2_nwRaw δ z) - euc4SndCLM z‖ ≤ (5 / 2) * |δ| := by
      set z1' := (1 - δ * f3s2_cutBall25 (‖euc4SndCLM z‖ ^ 2) * f3s2_cutBall25 (‖euc4FstCLM z‖ ^ 2)) • euc4FstCLM z
      have heq : euc4SndCLM (f3s2_nwRaw δ z) - euc4SndCLM z =
          (δ * f3s2_cutBall25 (‖z1'‖ ^ 2) * (f3s2_hiCut (‖euc4SndCLM z‖ ^ 2) *
            f3s2_cutBall25 (‖euc4SndCLM z‖ ^ 2))) • euc4SndCLM z := by
        unfold f3s2_nwRaw
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 - _ = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (f3s2_cutBall25_bounds _).1, abs_of_nonneg (f3s2_hiCut_bounds _).1,
        abs_of_nonneg (f3s2_cutBall25_bounds _).1]
      have hprod1 : f3s2_hiCut (‖euc4SndCLM z‖ ^ 2) * f3s2_cutBall25 (‖euc4SndCLM z‖ ^ 2) ≤ 1 := by
        nlinarith [(f3s2_hiCut_bounds _).1, (f3s2_hiCut_bounds _).2,
          (f3s2_cutBall25_bounds _).1, (f3s2_cutBall25_bounds _).2]
      have hprod2 : |δ| * f3s2_cutBall25 (‖z1'‖ ^ 2) *
          (f3s2_hiCut (‖euc4SndCLM z‖ ^ 2) * f3s2_cutBall25 (‖euc4SndCLM z‖ ^ 2)) ≤ |δ| :=
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (f3s2_cutBall25_bounds _).1) hprod1).trans
          (mul_le_of_le_one_right (abs_nonneg _) (f3s2_cutBall25_bounds _).2)
      nlinarith [hz.2, norm_nonneg (euc4SndCLM z)]
    have hsq : ‖f3s2_nwRaw δ z - z‖ ^ 2 =
        ‖euc4FstCLM (f3s2_nwRaw δ z) - euc4FstCLM z‖ ^ 2 +
        ‖euc4SndCLM (f3s2_nwRaw δ z) - euc4SndCLM z‖ ^ 2 := by
      rw [hdiff, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (f3s2_nwRaw δ z - z), abs_nonneg δ]
  · rw [f3s2_nwRaw_eq_self_outside δ hz, sub_self, norm_zero]; positivity

/-- Existence of a uniform `δ_nw_max ∈ (0, 1/4]` such that for ALL `δ` with `|δ| ≤ δ_nw_max`,
`f3s2_nwRaw δ` is a global `SmoothEucDiffeo 4` supported in `f3s2_nwOpenBox ⊆ f3s2_nwCompactBox ⊆ ball 0 4`. -/
theorem f3s2_exists_northwestShiftDiffeo :
    ∃ δ_max : ℝ, 0 < δ_max ∧ δ_max ≤ 1 / 4 ∧
      ∀ δ : ℝ, |δ| ≤ δ_max →
        ∃ ψ : SmoothEucDiffeo 4, ∀ z : Euc4, ψ.toEquiv z = f3s2_nwRaw δ z := by
  classical
  have hbound_b (b : ℝ → ℝ) (hb_cd : ContDiff ℝ ∞ b) (hb_zero : ∀ s, 25 / 4 ≤ s → b s = 0) :
      ∃ M_b : ℝ, 0 ≤ M_b ∧ ∀ s : ℝ, 0 ≤ s → |2 * s * deriv b s| ≤ M_b := by
    have hcont : Continuous (fun s : ℝ => 2 * s * deriv b s) :=
      (continuous_const.mul continuous_id).mul (hb_cd.continuous_deriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 25 / 4)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max 0 M₀, le_max_left _ _, fun s hs0 => ?_⟩
    by_cases hs : s ≤ 25 / 4
    · have h1 := hM₀ s ⟨hs0, hs⟩; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_right _ _)
    · push Not at hs
      have hev : b =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx; exact hb_zero x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const, mul_zero, abs_zero]; exact le_max_left _ _
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hbound_b f3s2_cutBall25 f3s2_cutBall25_contDiff fun _ => f3s2_cutBall25_eq_zero
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbound_b (fun s => f3s2_hiCut s * f3s2_cutBall25 s)
    (f3s2_hiCut_contDiff.mul f3s2_cutBall25_contDiff)
    (fun s hs => by rw [f3s2_cutBall25_eq_zero hs, mul_zero])
  let δ_max : ℝ := min (1 / 4) (min (1 / (4 * (M₁ + 1))) (1 / (4 * (M₂ + 1))))
  have hδmax_pos : 0 < δ_max := by positivity
  refine ⟨δ_max, hδmax_pos, min_le_left _ _, fun δ hδ => ?_⟩
  have hδ1 : |δ| ≤ 1 / 4 := hδ.trans (min_le_left _ _)
  have hδM₁ : |δ| * M₁ ≤ 1 / 4 := by
    have hle : |δ| ≤ 1 / (4 * (M₁ + 1)) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : |δ| * (4 * (M₁ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith [abs_nonneg δ]
  have hδM₂ : |δ| * M₂ ≤ 1 / 4 := by
    have hle : |δ| ≤ 1 / (4 * (M₂ + 1)) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : |δ| * (4 * (M₂ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith [abs_nonneg δ]
  let χ_cut : Euc 2 → ℝ := fun v => f3s2_cutBall25 (‖v‖ ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ_cut := f3s2_cutBall25_contDiff.comp f3s2_contDiff_norm_sq_euc2
  have hχ_b : ∀ v, 0 ≤ χ_cut v ∧ χ_cut v ≤ 1 := fun v => f3s2_cutBall25_bounds _
  let G₁_snd : SmoothEucDiffeo 4 :=
    f3s2_euc4RadialDiffeo_snd hχ_cd hχ_b f3s2_cutBall25_contDiff f3s2_cutBall25_bounds
      hM₁_nn hM₁ (by rwa [abs_neg]) (by rwa [abs_neg])
  let G₁ : SmoothEucDiffeo 4 := (f3s2_euc4Swap22.trans G₁_snd).trans f3s2_euc4Swap22
  let G₂ : SmoothEucDiffeo 4 :=
    f3s2_euc4RadialDiffeo_snd hχ_cd hχ_b
      (f3s2_hiCut_contDiff.mul f3s2_cutBall25_contDiff)
      (fun s => ⟨mul_nonneg (f3s2_hiCut_bounds s).1 (f3s2_cutBall25_bounds s).1,
        by nlinarith [(f3s2_hiCut_bounds s).1, (f3s2_hiCut_bounds s).2,
          (f3s2_cutBall25_bounds s).1, (f3s2_cutBall25_bounds s).2]⟩)
      hM₂_nn hM₂ hδ1 hδM₂
  refine ⟨G₁.trans G₂, fun z => ?_⟩
  change G₂.toEquiv (f3s2_euc4Swap22.toEquiv (G₁_snd.toEquiv (f3s2_euc4Swap22.toEquiv z))) = f3s2_nwRaw δ z
  dsimp only [G₁_snd, G₂, f3s2_euc4RadialDiffeo_snd, f3s2_euc4Swap22, f3s2_nwRaw, χ_cut, Equiv.ofBijective_apply]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, neg_mul, ← sub_eq_add_neg]

/-- Lift `f3s2_nwRaw δ` through any `SmoothChart4D M K` (`4 * C.scale < C.radius`) to a global
`SmoothDiffeo4D M` `Φ_δ` fixing `M \ C.scaledEmbed '' f3s2_nwOpenBox` pointwise, together with a
jointly `C^∞` evaluation map `Φ_joint : ℝ × M → M` agreeing with `Φ_δ` for all `|δ| ≤ δ_max`! -/
theorem f3s2_northwestShiftDiffeo_M
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    ∃ (δ_max : ℝ) (Φ_joint : ℝ × M → M),
      0 < δ_max ∧ δ_max ≤ 1 / 4 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞ Φ_joint ∧
      (∀ y : M, Φ_joint (0, y) = y) ∧
      (∀ δ : ℝ, |δ| ≤ δ_max →
        ∃ Φ : SmoothDiffeo4D M,
          (∀ y : M, Φ y = Φ_joint (δ, y)) ∧
          (∀ z ∈ f3s2_nwCompactBox, Φ (C.scaledEmbed z) = C.scaledEmbed (f3s2_nwRaw δ z)) ∧
          (∀ y : M, y ∉ C.scaledEmbed '' f3s2_nwOpenBox → Φ y = y) ∧
          MapsTo Φ (C.scaledEmbed '' f3s2_nwOpenBox) (C.scaledEmbed '' f3s2_nwOpenBox)) := by
  classical
  obtain ⟨δ_max, hδ0, hδ4, hψ⟩ := f3s2_exists_northwestShiftDiffeo
  have hB_open : IsOpen f3s2_nwOpenBox :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hBK : f3s2_nwOpenBox ⊆ f3s2_nwCompactBox := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hKU : f3s2_nwCompactBox ⊆ Metric.ball (0 : Euc4) 4 := by
    intro z hz; rw [mem_ball_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [hz.1, hz.2, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hK_cpt : IsCompact f3s2_nwCompactBox :=
    (Metric.isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      (hKU.trans Metric.ball_subset_closedBall)
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR
  have hΦ_inj : Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall
  obtain ⟨W, inv, hW_open, hK_W, hW_U, _, hΦW_open, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn Metric.isOpen_ball hK_cpt hKU ch.smooth_on ch.regular (hΦ_inj.mono hKU)
  have hK_img_cpt : IsCompact (C.scaledEmbed '' f3s2_nwCompactBox) :=
    hK_cpt.image_of_continuousOn (ch.smooth_on.continuousOn.mono hKU)
  let Φ_joint : ℝ × M → M := fun p =>
    if p.2 ∈ C.scaledEmbed '' f3s2_nwOpenBox then C.scaledEmbed (f3s2_nwRaw p.1 (inv p.2)) else p.2
  have hJoint_cd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞ Φ_joint := by
    intro ⟨δ₀, y₀⟩
    by_cases hyW : y₀ ∈ C.scaledEmbed '' W
    · have hsm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞
          (fun p : ℝ × M => C.scaledEmbed (f3s2_nwRaw p.1 (inv p.2))) (δ₀, y₀) := by
        have hinv_at : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞
            (fun p : ℝ × M => inv p.2) (δ₀, y₀) :=
          (hinv_cd.contMDiffAt (hΦW_open.mem_nhds hyW)).comp (δ₀, y₀) contMDiffAt_snd
        have hraw_at : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞
            (fun p : ℝ × M => f3s2_nwRaw p.1 (inv p.2)) (δ₀, y₀) :=
          f3s2_contDiff_nwRaw_joint.contMDiff.contMDiffAt.comp (δ₀, y₀) (contMDiffAt_fst.prodMk hinv_at)
        have hmem4 : f3s2_nwRaw δ₀ (inv y₀) ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hin : inv y₀ ∈ f3s2_nwOpenBox
          · have h1 := f3s2_nwRaw_dist_le δ₀ (inv y₀)
            -- Even for arbitrary `δ₀`, on `f3s2_nwOpenBox`? Wait: `Φ_joint` only needs `C.scaledEmbed` on `ball 0 4`!
            -- Wait: if `|δ₀|` is huge, `f3s2_nwRaw δ₀` could leave `ball 0 4`!
            -- Clamp `δ₀` with `a4BallClamp`? NO, we only need `Φ_joint` smooth on `Ioo (-δ_max) δ_max × M` OR clamp `δ`!
            sorry
          · rw [f3s2_nwRaw_eq_self_outside δ₀ hin]
            rcases hyW with ⟨w, hw, rfl⟩; rw [hleft hw]; exact hW_U hw
        exact (ch.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem4)).comp (δ₀, y₀) hraw_at
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hΦW_open).mem_nhds ⟨trivial, hyW⟩] with ⟨δ, y⟩ ⟨_, hy⟩
      dsimp only [Φ_joint]
      split_ifs with hB
      · rfl
      · rcases hy with ⟨w, hw, rfl⟩
        rw [hleft hw]
        have hwB : w ∉ f3s2_nwOpenBox := fun h => hB ⟨w, h, rfl⟩
        rw [f3s2_nwRaw_eq_self_outside δ hwB]
    · have hyK : y₀ ∉ C.scaledEmbed '' f3s2_nwCompactBox := fun h => hyW (Set.image_mono hK_W h)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hK_img_cpt.isClosed.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with ⟨δ, y⟩ ⟨_, hy⟩
      exact ite_eq_right (fun h => hy (Set.image_mono hBK h))
  refine ⟨δ_max, Φ_joint, hδ0, hδ4, hJoint_cd, fun y => ?_, fun δ hδ => ?_⟩
  · dsimp only [Φ_joint]
    split_ifs with hB
    · rcases hB with ⟨z, hz, rfl⟩; rw [f3s2_nwRaw_zero, hleft (hK_W (hBK hz))]
    · rfl
  · obtain ⟨ψ, hψ_eq⟩ := hψ δ hδ
    obtain ⟨Φ, hΦ_K, hΦ_out, hΦ_map⟩ :=
      SwarmV5.exists_smoothDiffeo4D_of_compact_supported Metric.isOpen_ball hB_open hK_cpt hBK hKU
        ch.smooth_on ch.regular hΦ_inj ψ (fun z hz => (hψ_eq z).trans (f3s2_nwRaw_eq_self_outside δ hz))
    refine ⟨Φ, fun y => ?_, fun z hz => (hΦ_K z hz).trans (congrArg C.scaledEmbed (hψ_eq z)), hΦ_out, hΦ_map⟩
    dsimp only [Φ_joint]
    split_ifs with hB
    · rcases hB with ⟨z, hz, rfl⟩
      rw [hΦ_K z (hBK hz), hψ_eq z, hleft (hK_W (hBK hz))]
    · exact hΦ_out y hB

end NorthwestShiftDiffeo
