import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — Module 03A1: 4D Torus Push-Down Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_03A1_TorusPushPrimitives4D`)

Provides the four self-contained 4D differential-topology primitives used by the BKKPR Fig. 16.12
push-down-to-base engine (`S2B_03A2` & `S2B_03A`):

1. **`s2b_exists_ray_radialStretch4D`**:
   Ray-preserving radial normal stretch `Ξ : SmoothEucDiffeo 4` preserving `euc4FstCLM` identically,
   scaling `euc4SndCLM z` by a scalar `λ ≥ 1` (preserving normal ray direction so `v 1 ≠ 0` stays
   nonzero!), acting linearly as `(v, u) ↦ (v, (R_mid / r_n) • u)` on `{χ v = 1} × closedBall 0 r_n`,
   and pushing `{χ v = 1, (t / R_mid) * r_n < ‖u‖}` past `t < ‖u'‖`.
2. **`s2b_exists_flat_graph_shear4D`**:
   Global `C^∞` diffeomorphism `Sh : SmoothEucDiffeo 4` preserving `(z 0, z 2, z 3)` identically,
   fixing everything outside `Ioo (a₀ - 2δ) (a₀ + 2δ) × Ioo (b₀ - 2δ) (b₀ + 2δ) × ball 0 R_out`,
   and shearing `z 1 ↦ z 1 + Δ (euc4SndCLM z)` identically on `[a₀ - δ, a₀ + δ] × [b₀ - δ, b₀ + δ] × closedBall 0 R_mid`
   whenever `|Δ v|` is small relative to `δ`.
3. **`s2b_seam_transverse_entry`**:
   Unified 3D-seam outward-entry lemma: when two smooth open embeddings `F₁, F₂` agree along a
   hypersurface `{h₁ = 0} ↦ {h₂ = 0}` with disjoint negative sides `{h₁ < 0} ↦ {h₂ ≥ 0}`, stepping
   strictly into `{h₁ > 0}` enters `{h₂ < 0}` strictly and transversely.
4. **`s2b_cap_local_replace_single`** & **`s2b_cap_local_replace_fin`**:
   Replaces a `SmoothCap4D b` on finitely many pairwise-disjoint interior balls `B(u_i, δ_i) ⊂ OpenD2`
   by `Φ_i ∘ C` where each `Φ_i : SmoothDiffeo4D M` fixes an open annulus around `∂B(u_i, δ_i)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

/-! ## Section 1: Ray-Preserving Radial Normal Stretch (`s2b_exists_ray_radialStretch4D`) -/

section RayRadialStretch

private lemma s2b_contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma s2b_hasFDerivAt_norm_sq_euc2 (u : Euc 2) :
    HasFDerivAt (fun v : Euc 2 => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [real_inner_comm, two_smul]

private lemma s2b_bijective_euc4_of_lower_tri (L : Euc4 →L[ℝ] Euc4)
    (hfst : ∀ h : Euc4, euc4FstCLM (L h) = euc4FstCLM h)
    (hslice : Function.Bijective (euc4SndCLM.comp (L.comp
      (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Euc 2))))))) :
    Function.Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro h hLh
    have h1 : euc4FstCLM h = 0 := by
      have := hfst h; rw [hLh, map_zero] at this; exact this.symm
    let u := euc4SndCLM h
    have hh : h = euc2ProdToEuc4 (0, u) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _
      rw [h1]
    have hu0 : u = 0 := by
      apply hslice.1
      change euc4SndCLM (L (euc2ProdToEuc4 (0, u))) = euc4SndCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [← hh, hLh]
      have h0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      simp [h0]
    rw [hh, hu0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Ray-Preserving 4D Radial Normal Stretch (`s2b_exists_ray_radialStretch4D`)**:
Strengthens `SwarmV5.exists_swarmTwoRound_tubeRadialStretch4D` with explicit ray preservation
`∃ λ ≥ 1, euc4SndCLM (Ξ z) = λ • euc4SndCLM z`, ensuring `v 1 ≠ 0` (e.g. off `C_y.core`) is
strictly preserved everywhere! -/
theorem s2b_exists_ray_radialStretch4D
    {B_v : Set (Euc 2)} {χ : Euc 2 → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bounds : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1)
    (hχ_zero : ∀ v, v ∉ B_v → χ v = 0)
    {R_mid R_out r_req : ℝ}
    (hRmid : 0 < R_mid) (hRout : R_mid < R_out) (hr_req : 0 < r_req) :
    ∃ (Ξ : SmoothEucDiffeo 4) (r_n : ℝ),
      0 < r_n ∧ r_n ≤ r_req ∧
      (∀ z : Euc4, euc4FstCLM (Ξ.toEquiv z) = euc4FstCLM z) ∧
      (∀ z : Euc4, ∃ lam : ℝ, 1 ≤ lam ∧ euc4SndCLM (Ξ.toEquiv z) = lam • euc4SndCLM z) ∧
      (∀ z : Euc4, euc4FstCLM z ∉ B_v ∨ R_out ≤ ‖euc4SndCLM z‖ → Ξ.toEquiv z = z) ∧
      (∀ z : Euc4, ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM (Ξ.toEquiv z)‖) ∧
      (∀ (v u : Euc 2), χ v = 1 → ‖u‖ ≤ r_n →
        Ξ.toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, (R_mid / r_n) • u)) ∧
      (∀ (v u : Euc 2) (t : ℝ), χ v = 1 → 0 < t → t ≤ R_mid →
        (t / R_mid) * r_n < ‖u‖ → t < ‖euc4SndCLM (Ξ.toEquiv (euc2ProdToEuc4 (v, u)))‖) := by
  classical
  have hden : 0 < R_out ^ 2 - R_mid ^ 2 := by nlinarith
  let b (s : ℝ) : ℝ := Real.smoothTransition ((R_out ^ 2 - s) / (R_out ^ 2 - R_mid ^ 2))
  have hb_cd : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hb_bounds (s : ℝ) : 0 ≤ b s ∧ b s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb_one {s : ℝ} (hs : s ≤ R_mid ^ 2) : b s = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hden).mpr (by linarith))
  have hb_zero {s : ℝ} (hs : R_out ^ 2 ≤ s) : b s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have hderiv_cont : Continuous (fun s : ℝ => 2 * s * deriv b s) :=
    (continuous_const.mul continuous_id).mul (hb_cd.continuous_deriv (by simp))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R_out ^ 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let M_b : ℝ := max 0 M₀
  have hMb_nn : 0 ≤ M_b := le_max_left _ _
  have hMb_bound (s : ℝ) (hs0 : 0 ≤ s) : |2 * s * deriv b s| ≤ M_b := by
    by_cases hs : s ≤ R_out ^ 2
    · exact (by simpa [Real.norm_eq_abs] using hM₀ s ⟨hs0, hs⟩ : |2 * s * deriv b s| ≤ M₀).trans
        (le_max_right _ _)
    · push Not at hs
      have hev : b =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
        exact hb_zero hx.le
      rw [hev.deriv_eq, deriv_const, mul_zero, abs_zero]
      exact hMb_nn
  let ε : ℝ := 1 / (2 * (M_b + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_Mb : ε * M_b ≤ 1 / 2 := by
    dsimp only [ε]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let Gfun (z : Euc4) : Euc4 :=
    euc2ProdToEuc4 (euc4FstCLM z,
      (1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z)
  have hG_cd : ContDiff ℝ ∞ Gfun := by
    have hsc : ContDiff ℝ ∞ (fun z : Euc4 => 1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) :=
      contDiff_const.add ((contDiff_const.mul (hχ_cd.comp euc4FstCLM.contDiff)).mul
        (hb_cd.comp (s2b_contDiff_norm_sq_euc2.comp euc4SndCLM.contDiff)))
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hsc.smul euc4SndCLM.contDiff))
  have hG_fst (z : Euc4) : euc4FstCLM (Gfun z) = euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_snd (z : Euc4) :
      euc4SndCLM (Gfun z) = (1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hRadial_mono {c : ℝ} (hc0 : 0 ≤ c) (hcε : c ≤ ε) :
      StrictMono (fun r : ℝ => r * (1 + c * b (r ^ 2))) := by
    apply strictMono_of_deriv_pos; intro r
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hb_at : HasDerivAt (fun x : ℝ => b (x ^ 2)) (deriv b (r ^ 2) * (2 * r)) r := by
      simpa [Function.comp_def] using ((hb_cd.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r hsq
    have hmul : HasDerivAt (fun x : ℝ => x * (1 + c * b (x ^ 2)))
        (1 * (1 + c * b (r ^ 2)) + r * (0 + c * (deriv b (r ^ 2) * (2 * r)))) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_const r 1).add (hb_at.const_mul c))
    rw [hmul.deriv]
    have hterm := (abs_le.mp (hMb_bound (r ^ 2) (sq_nonneg r))).1
    have hneg : -(c * M_b) ≤ c * (2 * r ^ 2 * deriv b (r ^ 2)) := by nlinarith
    have hcb : 0 ≤ c * b (r ^ 2) := mul_nonneg hc0 (hb_bounds _).1
    have hcM : c * M_b ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hcε hMb_nn).trans hε_Mb
    linarith
  have hG_bij : Bijective Gfun := by
    constructor
    · intro z₁ z₂ hEq
      have hf : euc4FstCLM z₁ = euc4FstCLM z₂ := by rw [← hG_fst z₁, hEq, hG_fst z₂]
      let c : ℝ := ε * χ (euc4FstCLM z₁)
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds _).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds _).2
      have hs : (1 + c * b (‖euc4SndCLM z₁‖ ^ 2)) • euc4SndCLM z₁ =
          (1 + c * b (‖euc4SndCLM z₂‖ ^ 2)) • euc4SndCLM z₂ := by
        have h1 := congrArg euc4SndCLM hEq; rw [hG_snd z₁, hG_snd z₂, ← hf] at h1; exact h1
      have hpos1 : 0 < 1 + c * b (‖euc4SndCLM z₁‖ ^ 2) := by
        linarith [mul_nonneg hc0 (hb_bounds (‖euc4SndCLM z₁‖ ^ 2)).1]
      have hpos2 : 0 < 1 + c * b (‖euc4SndCLM z₂‖ ^ 2) := by
        linarith [mul_nonneg hc0 (hb_bounds (‖euc4SndCLM z₂‖ ^ 2)).1]
      have hnorm : ‖euc4SndCLM z₁‖ * (1 + c * b (‖euc4SndCLM z₁‖ ^ 2)) =
          ‖euc4SndCLM z₂‖ * (1 + c * b (‖euc4SndCLM z₂‖ ^ 2)) := by
        have := congrArg norm hs
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le] at this
        linarith
      have hneq : ‖euc4SndCLM z₁‖ = ‖euc4SndCLM z₂‖ := (hRadial_mono hc0 hcε).injective hnorm
      rw [hneq] at hs
      have hu : euc4SndCLM z₁ = euc4SndCLM z₂ := smul_right_injective (Euc 2) hpos2.ne' hs
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
      rw [hf, hu]
    · intro w
      let v := euc4FstCLM w; let y := euc4SndCLM w; let c : ℝ := ε * χ v
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds v).1
      let h (r : ℝ) : ℝ := r * (1 + c * b (r ^ 2))
      have hh_cont : Continuous h :=
        continuous_id.mul (continuous_const.add (continuous_const.mul (hb_cd.continuous.comp (continuous_pow 2))))
      have hy_le : ‖y‖ ≤ h ‖y‖ := by dsimp only [h]; nlinarith [mul_nonneg hc0 (hb_bounds (‖y‖ ^ 2)).1, norm_nonneg y]
      obtain ⟨r, ⟨hr0, _⟩, hhr⟩ := intermediate_value_Icc (norm_nonneg y) hh_cont.continuousOn
        ⟨by simp [h], hy_le⟩
      have hfac_pos : 0 < 1 + c * b (r ^ 2) := by linarith [mul_nonneg hc0 (hb_bounds (r ^ 2)).1]
      let u : Euc 2 := (1 + c * b (r ^ 2))⁻¹ • y
      have hu_norm : ‖u‖ = r := by
        dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac_pos.le),
          inv_mul_eq_div, div_eq_iff hfac_pos.ne']; exact hhr.symm
      refine ⟨euc2ProdToEuc4 (v, u), ?_⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; change Gfun (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, y)
      dsimp only [Gfun]
      have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, hu_norm]; congr 1; refine Prod.ext rfl ?_
      dsimp only [u, c]; rw [smul_smul, mul_inv_cancel₀ hfac_pos.ne', one_smul]
  have hG_fderiv_bij (z : Euc4) : Bijective (fderiv ℝ Gfun z) := by
    apply s2b_bijective_euc4_of_lower_tri
    · intro h
      have hfd := (euc4FstCLM.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      have hcomp : euc4FstCLM ∘ Gfun = euc4FstCLM := funext hG_fst
      rw [hcomp, euc4FstCLM.fderiv] at hfd
      simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) hfd.symm)
    · let v := euc4FstCLM z; let u := euc4SndCLM z; let c : ℝ := ε * χ v
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds v).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds v).2
      let slice : Euc 2 → Euc 2 := fun y => (1 + c * b (‖y‖ ^ 2)) • y
      let inc : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Euc 2)))
      have hcomp_slice : (fun y : Euc 2 => euc4SndCLM (Gfun (euc2ProdToEuc4 (v, y)))) = slice := by
        funext y; rw [hG_snd]
        have hf : euc4FstCLM (euc2ProdToEuc4 (v, y)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, y))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (v, y)) = y := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, y))).2 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs]
      have hinc_apply (w : Euc 2) : inc w = euc2ProdToEuc4 (0, w) := rfl
      have haff : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (v, y)) inc u := by
        have hEq : (fun y : Euc 2 => euc2ProdToEuc4 (v, y)) = fun y => euc2ProdToEuc4 (v, 0) + inc y := by
          funext y; rw [hinc_apply]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hEq]; exact inc.hasFDerivAt.const_add _
      have hfd_slice : fderiv ℝ slice u = euc4SndCLM.comp ((fderiv ℝ Gfun z).comp inc) := by
        rw [← hcomp_slice]
        have h1 : HasFDerivAt Gfun (fderiv ℝ Gfun z) (euc2ProdToEuc4 (v, u)) := by
          rw [show euc2ProdToEuc4 (v, u) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
          exact (hG_cd.differentiable (by simp) z).hasFDerivAt
        exact (euc4SndCLM.hasFDerivAt.comp u (h1.comp u haff)).fderiv
      have hb_fderiv : HasFDerivAt (fun y : Euc 2 => 1 + c * b (‖y‖ ^ 2))
          ((c * deriv b (‖u‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ u)) u := by
        have hb1 : HasFDerivAt (b ∘ fun y : Euc 2 => ‖y‖ ^ 2)
            (deriv b (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u :=
          ((hb_cd.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt).comp_hasFDerivAt u
            (s2b_hasFDerivAt_norm_sq_euc2 u)
        exact ((hb1.const_mul c).const_add (1 : ℝ)).congr_fderiv
          (ContinuousLinearMap.ext fun w => by simp [smul_eq_mul, mul_assoc])
      have hslice_fd : HasFDerivAt slice
          ((1 + c * b (‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc 2) +
            ((c * deriv b (‖u‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ u)).smulRight u) u :=
        hb_fderiv.smul (hasFDerivAt_id u)
      have hslice_inj : Injective (fderiv ℝ slice u) := by
        rw [injective_iff_map_eq_zero]; intro w hw
        have h0 : @inner ℝ (Euc 2) _ (fderiv ℝ slice u w) w = 0 := by rw [hw, inner_zero_left]
        rw [hslice_fd.fderiv] at h0
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          smul_eq_mul, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
          RCLike.conj_to_real] at h0
        have hcs : (@inner ℝ (Euc 2) _ u w) ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
          have := abs_real_inner_le_norm u w
          rw [← sq_abs (@inner ℝ (Euc 2) _ u w)]
          nlinarith [abs_nonneg (@inner ℝ (Euc 2) _ u w), norm_nonneg u, norm_nonneg w]
        have hMb' : |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| ≤ M_b := hMb_bound (‖u‖ ^ 2) (sq_nonneg ‖u‖)
        have hterm : -(c * M_b * ‖w‖ ^ 2) ≤ c * deriv b (‖u‖ ^ 2) * (2 * @inner ℝ (Euc 2) _ u w) * @inner ℝ (Euc 2) _ u w := by
          have h1 : |c * deriv b (‖u‖ ^ 2) * (2 * @inner ℝ (Euc 2) _ u w) * @inner ℝ (Euc 2) _ u w| =
              c * |2 * deriv b (‖u‖ ^ 2)| * (@inner ℝ (Euc 2) _ u w) ^ 2 := by
            have heq : c * deriv b (‖u‖ ^ 2) * (2 * @inner ℝ (Euc 2) _ u w) * @inner ℝ (Euc 2) _ u w =
                (c * (2 * deriv b (‖u‖ ^ 2))) * (@inner ℝ (Euc 2) _ u w) ^ 2 := by ring
            rw [heq, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (sq_nonneg (@inner ℝ (Euc 2) _ u w))]
          have h2 : c * |2 * deriv b (‖u‖ ^ 2)| * (@inner ℝ (Euc 2) _ u w) ^ 2 ≤
              c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 := by
            have h3 : |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2 = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by
              calc |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2
                  = |2 * deriv b (‖u‖ ^ 2)| * |‖u‖ ^ 2| := by rw [abs_of_nonneg (sq_nonneg ‖u‖)]
                _ = |(2 * deriv b (‖u‖ ^ 2)) * ‖u‖ ^ 2| := (abs_mul _ _).symm
                _ = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by congr 1; ring
            calc c * |2 * deriv b (‖u‖ ^ 2)| * (@inner ℝ (Euc 2) _ u w) ^ 2
                ≤ c * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (mul_nonneg hc0 (abs_nonneg _))
              _ = c * (|2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2) * ‖w‖ ^ 2 := by ring
              _ = c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 := by rw [h3]
          have h5 : c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 ≤ c * M_b * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMb' hc0) (sq_nonneg _)
          linarith [(abs_le.mp (h1.le.trans (h2.trans h5))).1]
        have hcM : c * M_b ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hcε hMb_nn).trans hε_Mb
        have hcb : 0 ≤ c * b (‖u‖ ^ 2) := mul_nonneg hc0 (hb_bounds _).1
        have hw0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have hbij_slice : Bijective (fderiv ℝ slice u) :=
        ⟨hslice_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hslice_inj⟩
      rwa [hfd_slice] at hbij_slice
  let eG : Euc4 ≃ Euc4 := Equiv.ofBijective Gfun hG_bij
  have heG_inv_cd : ContDiff ℝ ∞ eG.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := eG.symm y
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Gfun x)
      (LinearMap.ker_eq_bot.mpr (hG_fderiv_bij x).1)
      (LinearMap.range_eq_top.mpr (hG_fderiv_bij x).2)
    have hsf : HasStrictFDerivAt Gfun (eL : Euc4 →L[ℝ] Euc4) x :=
      hG_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph Gfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Gfun x) :=
      hG_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eG.symm =ᶠ[𝓝 (Gfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)] with z hz
      exact eG.injective ((eG.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← eG.apply_symm_apply y]
    exact hloc_cd.congr_of_eventuallyEq hloc_ev
  let G : SmoothEucDiffeo 4 := ⟨eG, hG_cd, heG_inv_cd⟩
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr_req hRmid) hinv_lt
  let r_n : ℝ := (1 + ε)⁻¹ ^ n * R_mid
  have hrn_pos : 0 < r_n := mul_pos (pow_pos (inv_pos.mpr h1ε_pos) n) hRmid
  have hrn_le : r_n ≤ r_req := ((lt_div_iff₀ hRmid).mp hn).le
  have hIter_fst : ∀ m z, euc4FstCLM ((G.iterate4D_v5 m).toEquiv z) = euc4FstCLM z := by
    intro m; induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, ih]; exact hG_fst z
  have hIter_ray : ∀ m z, ∃ lam : ℝ, 1 ≤ lam ∧
      euc4SndCLM ((G.iterate4D_v5 m).toEquiv z) = lam • euc4SndCLM z := by
    intro m; induction m with
    | zero => intro z; exact ⟨1, le_rfl, (one_smul ℝ _).symm⟩
    | succ m ih =>
      intro z
      obtain ⟨lam₁, hlam₁, h1⟩ := ih (G.toEquiv z)
      let lam₀ : ℝ := 1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)
      have hlam₀ : 1 ≤ lam₀ := by
        dsimp only [lam₀]
        linarith [mul_nonneg (mul_nonneg hε_pos.le (hχ_bounds (euc4FstCLM z)).1)
          (hb_bounds (‖euc4SndCLM z‖ ^ 2)).1]
      refine ⟨lam₁ * lam₀, by nlinarith, ?_⟩
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, h1, show euc4SndCLM (G.toEquiv z) = lam₀ • euc4SndCLM z from hG_snd z,
        smul_smul]
  have hIter_supp : ∀ m z, euc4FstCLM z ∉ B_v ∨ R_out ≤ ‖euc4SndCLM z‖ →
      (G.iterate4D_v5 m).toEquiv z = z := by
    have hstep : ∀ z, euc4FstCLM z ∉ B_v ∨ R_out ≤ ‖euc4SndCLM z‖ → G.toEquiv z = z := by
      intro z hz; change Gfun z = z; dsimp only [Gfun]
      rcases hz with hB | hR
      · rw [hχ_zero _ hB, mul_zero, zero_mul, add_zero, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · rw [hb_zero (by nlinarith [norm_nonneg (euc4SndCLM z)]), mul_zero, add_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
    intro m; induction m with
    | zero => intro z _; rfl
    | succ m ih => intro z hz; rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, hstep z hz, ih z hz]
  have hIter_norm : ∀ m z, ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM ((G.iterate4D_v5 m).toEquiv z)‖ := by
    intro m z
    obtain ⟨lam, hlam, hEq⟩ := hIter_ray m z
    rw [hEq, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hIter_lin : ∀ m (v u : Euc 2), χ v = 1 → (1 + ε) ^ m * ‖u‖ ≤ R_mid →
      (G.iterate4D_v5 m).toEquiv (euc2ProdToEuc4 (v, u)) =
        euc2ProdToEuc4 (v, ((1 + ε) ^ m) • u) := by
    intro m; induction m with
    | zero => intro v u _ _; simp [SmoothEucDiffeo.iterate4D_v5]
    | succ m ih =>
      intro v u hχ1 hle
      have h1_le : ‖u‖ ≤ R_mid := by
        have hp : (1 : ℝ) ≤ (1 + ε) ^ (m + 1) := one_le_pow₀ (by linarith)
        nlinarith [norm_nonneg u]
      have hG1 : G.toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, (1 + ε) • u) := by
        change Gfun (euc2ProdToEuc4 (v, u)) = _; dsimp only [Gfun]
        have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs, hχ1, mul_one, hb_one (by nlinarith [norm_nonneg u])]
        simp [mul_one]
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, hG1]
      have hle' : (1 + ε) ^ m * ‖(1 + ε) • u‖ ≤ R_mid := by
        rw [norm_smul, Real.norm_of_nonneg h1ε_pos.le]
        have : (1 + ε) ^ m * ((1 + ε) * ‖u‖) = (1 + ε) ^ (m + 1) * ‖u‖ := by ring
        linarith
      rw [ih v ((1 + ε) • u) hχ1 hle', smul_smul, pow_succ]
  have hIter_mono : ∀ m (v u : Euc 2) (t : ℝ), χ v = 1 → 0 < t → t ≤ R_mid →
      (1 + ε)⁻¹ ^ m * t < ‖u‖ →
      t < ‖euc4SndCLM ((G.iterate4D_v5 m).toEquiv (euc2ProdToEuc4 (v, u)))‖ := by
    intro m; induction m with
    | zero =>
      intro v u t _ _ _ hlt
      simpa [SmoothEucDiffeo.iterate4D_v5, euc4SndCLM] using hlt
    | succ m ih =>
      intro v u t hχ1 ht0 htR hlt
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
      by_cases hu_big : R_mid ≤ ‖u‖
      · by_cases hgt : t < ‖u‖
        · have h1 := hIter_norm (m + 1) (euc2ProdToEuc4 (v, u))
          rw [SmoothEucDiffeo.iterate4D_apply_succ_v5] at h1
          have hs : ‖euc4SndCLM (euc2ProdToEuc4 (v, u))‖ = ‖u‖ := by
            change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2‖ = ‖u‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hs] at h1
          linarith
        · have hu_eq : ‖u‖ = R_mid := le_antisymm (le_trans (not_lt.mp hgt) htR) hu_big
          have hG1 : G.toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, (1 + ε) • u) := by
            change Gfun (euc2ProdToEuc4 (v, u)) = _; dsimp only [Gfun]
            have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hs, hχ1, mul_one, hb_one (by rw [hu_eq])]
            simp [mul_one]
          rw [hG1]
          have h1 := hIter_norm m (euc2ProdToEuc4 (v, (1 + ε) • u))
          have hs : ‖euc4SndCLM (euc2ProdToEuc4 (v, (1 + ε) • u))‖ = (1 + ε) * R_mid := by
            change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (v, (1 + ε) • u))).2‖ = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg h1ε_pos.le, hu_eq]
          rw [hs] at h1
          nlinarith
      · push Not at hu_big
        have hG1 : G.toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, (1 + ε) • u) := by
          change Gfun (euc2ProdToEuc4 (v, u)) = _; dsimp only [Gfun]
          have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hf, hs, hχ1, mul_one, hb_one (by nlinarith [norm_nonneg u])]
          simp [mul_one]
        rw [hG1]
        apply ih v ((1 + ε) • u) t hχ1 ht0 htR
        rw [norm_smul, Real.norm_of_nonneg h1ε_pos.le]
        have hmul := mul_lt_mul_of_pos_left hlt h1ε_pos
        have hEq : (1 + ε) * ((1 + ε)⁻¹ ^ (m + 1) * t) = (1 + ε)⁻¹ ^ m * t := by
          rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1ε_pos.ne', one_mul]
        linarith
  refine ⟨G.iterate4D_v5 n, r_n, hrn_pos, hrn_le, hIter_fst n, hIter_ray n, hIter_supp n,
    hIter_norm n, ?_, ?_⟩
  · intro v u hχ1 hu
    have hpow : (1 + ε) ^ n = R_mid / r_n := by
      dsimp only [r_n]
      rw [eq_div_iff (mul_pos (pow_pos (inv_pos.mpr h1ε_pos) n) hRmid).ne', ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ h1ε_pos.ne', one_pow, one_mul]
    have hle : (1 + ε) ^ n * ‖u‖ ≤ R_mid := by
      rw [hpow, div_mul_eq_mul_div, div_le_iff₀ hrn_pos]; nlinarith
    rw [hIter_lin n v u hχ1 hle, hpow]
  · intro v u t hχ1 ht0 htR hlt
    apply hIter_mono n v u t hχ1 ht0 htR
    have hEq : (t / R_mid) * r_n = (1 + ε)⁻¹ ^ n * t := by
      dsimp only [r_n]; field_simp [hRmid.ne']
    rwa [← hEq]

end RayRadialStretch

/-! ## Section 2: Compactly-Supported Normal-Preserving Graph Shear (`s2b_exists_flat_graph_shear4D`) -/

section FlatGraphShear

/-- **Compactly-Supported Normal-Preserving Coordinate-1 Shear (`s2b_exists_flat_graph_shear4D`)**:
Given a `C^∞` shift `Δ : Euc 2 → ℝ`, a base box `[a₀ - δ, a₀ + δ] × [b₀ - δ, b₀ + δ]`, and
normal radii `0 < R_mid < R_out`, builds a global `SmoothEucDiffeo 4` `Sh` that:
1. Preserves `z 0`, `z 2`, `z 3` (hence `euc4SndCLM z`) **IDENTICALLY** everywhere,
2. Fixes everything outside `Ioo (a₀ - 3δ) (a₀ + 3δ) × Ioo (b₀ - 3δ) (b₀ + 3δ) × ball 0 R_out`,
3. On `[a₀ - δ, a₀ + δ] × [b₀ - δ, b₀ + δ] × closedBall 0 R_mid`, acts as the exact shear
   `z 1 ↦ z 1 + Δ (euc4SndCLM z)`!

Condition: `∃ c_max > 0` depending only on `δ` such that `∀ v, ‖v‖ ≤ R_out → |Δ v| ≤ c_max`. -/
theorem s2b_exists_flat_graph_shear4D
    {a₀ b₀ δ R_mid R_out : ℝ} (hδ : 0 < δ) (hRmid : 0 < R_mid) (hRout : R_mid < R_out) :
    ∃ c_max : ℝ, 0 < c_max ∧
      ∀ {Δ : Euc 2 → ℝ}, ContDiff ℝ ∞ Δ →
        (∀ v : Euc 2, ‖v‖ ≤ R_out → |Δ v| ≤ c_max) →
        ∃ Sh : SmoothEucDiffeo 4,
          (∀ z : Euc4, Sh.toEquiv z 0 = z 0 ∧ euc4SndCLM (Sh.toEquiv z) = euc4SndCLM z) ∧
          (∀ z : Euc4, ¬ (z 0 ∈ Set.Ioo (a₀ - 3 * δ) (a₀ + 3 * δ) ∧
            z 1 ∈ Set.Ioo (b₀ - 3 * δ) (b₀ + 3 * δ) ∧ ‖euc4SndCLM z‖ < R_out) →
            Sh.toEquiv z = z) ∧
          (∀ z : Euc4, z 0 ∈ Set.Icc (a₀ - δ) (a₀ + δ) → z 1 ∈ Set.Icc (b₀ - δ) (b₀ + δ) →
            ‖euc4SndCLM z‖ ≤ R_mid →
            Sh.toEquiv z 1 = z 1 + Δ (euc4SndCLM z)) := by
  classical
  let φ0 : ℝ → ℝ := smoothBoxBump1D (a₀ - 3 * δ) (a₀ + 3 * δ)
  let φ1 : ℝ → ℝ := smoothBoxBump1D (b₀ - 3 * δ) (b₀ + 3 * δ)
  have hφ0_cd : ContDiff ℝ ∞ φ0 := contDiff_smoothBoxBump1D (a₀ - 3 * δ) (a₀ + 3 * δ)
  have hφ1_cd : ContDiff ℝ ∞ φ1 := contDiff_smoothBoxBump1D (b₀ - 3 * δ) (b₀ + 3 * δ)
  have hφ0_b (t : ℝ) : 0 ≤ φ0 t ∧ φ0 t ≤ 1 := smoothBoxBump1D_bounds (a₀ - 3 * δ) (a₀ + 3 * δ) t
  have hφ1_b (t : ℝ) : 0 ≤ φ1 t ∧ φ1 t ≤ 1 := smoothBoxBump1D_bounds (b₀ - 3 * δ) (b₀ + 3 * δ) t
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := b₀ - 3 * δ) (b := b₀ + 3 * δ)).exists_bound_of_continuousOn
    (hφ1_cd.continuous_deriv (by simp)).continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hφ1_deriv (t : ℝ) : |deriv φ1 t| ≤ M := by
    by_cases ht : t ∈ Set.Icc (b₀ - 3 * δ) (b₀ + 3 * δ)
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t ht : |deriv φ1 t| ≤ M₀).trans (le_max_right _ _)
    · have hout : t ∉ Set.Icc (b₀ - 3 * δ) (b₀ + 3 * δ) := ht
      have hev : φ1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hout] with s hs
        exact smoothBoxBump1D_eq_zero_of_not_mem (by linarith) (fun h => hs (Set.Ioo_subset_Icc_self h))
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_nn
  let c_max : ℝ := 1 / (2 * (M + 1))
  refine ⟨c_max, by positivity, fun {Δ} hΔ_cd hΔ_bd => ?_⟩
  have hden : 0 < R_out ^ 2 - R_mid ^ 2 := by nlinarith
  let bv (s : ℝ) : ℝ := Real.smoothTransition ((R_out ^ 2 - s) / (R_out ^ 2 - R_mid ^ 2))
  have hbv_cd : ContDiff ℝ ∞ bv :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hbv_b (s : ℝ) : 0 ≤ bv s ∧ bv s ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hbv_one {s : ℝ} (hs : s ≤ R_mid ^ 2) : bv s = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hden).mpr (by linarith))
  have hbv_zero {s : ℝ} (hs : R_out ^ 2 ≤ s) : bv s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  let cFn (z0 : ℝ) (v : Euc 2) : ℝ := φ0 z0 * bv (‖v‖ ^ 2) * Δ v
  have hcFn_bd (z0 : ℝ) (v : Euc 2) : |cFn z0 v| * M ≤ 1 / 2 := by
    by_cases hv : ‖v‖ ≤ R_out
    · have h1 : |cFn z0 v| ≤ c_max := by
        dsimp only [cFn]
        rw [abs_mul, abs_mul, abs_of_nonneg (hφ0_b z0).1, abs_of_nonneg (hbv_b _).1]
        have h01 : φ0 z0 * bv (‖v‖ ^ 2) ≤ 1 := by
          nlinarith [(hφ0_b z0).1, (hφ0_b z0).2, (hbv_b (‖v‖ ^ 2)).1, (hbv_b (‖v‖ ^ 2)).2]
        calc φ0 z0 * bv (‖v‖ ^ 2) * |Δ v| ≤ 1 * |Δ v| := mul_le_mul_of_nonneg_right h01 (abs_nonneg _)
          _ = |Δ v| := one_mul _
          _ ≤ c_max := hΔ_bd v hv
      calc |cFn z0 v| * M ≤ c_max * M := mul_le_mul_of_nonneg_right h1 hM_nn
        _ ≤ 1 / 2 := by
          dsimp only [c_max]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · push Not at hv
      have hz : bv (‖v‖ ^ 2) = 0 := hbv_zero (by nlinarith [norm_nonneg v])
      simp [cFn, hz]
  let Sfun (z : Euc4) : Euc4 :=
    WithLp.toLp 2 ![z 0, z 1 + cFn (z 0) (euc4SndCLM z) * φ1 (z 1), z 2, z 3]
  have hS_cd : ContDiff ℝ ∞ Sfun := by
    have hp0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have hp3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    have hc_cd : ContDiff ℝ ∞ (fun z : Euc4 => cFn (z 0) (euc4SndCLM z)) :=
      ((hφ0_cd.comp hp0).mul (hbv_cd.comp (s2b_contDiff_norm_sq_euc2.comp euc4SndCLM.contDiff))).mul
        (hΔ_cd.comp euc4SndCLM.contDiff)
    have h1_cd : ContDiff ℝ ∞ (fun z : Euc4 => z 1 + cFn (z 0) (euc4SndCLM z) * φ1 (z 1)) :=
      hp1.add (hc_cd.mul (hφ1_cd.comp hp1))
    apply contDiff_piLp'
    intro i; fin_cases i
    · exact hp0
    · exact h1_cd
    · exact hp2
    · exact hp3
  have h1D_deriv (z0 : ℝ) (v : Euc 2) (t : ℝ) :
      1 / 2 ≤ deriv (fun s : ℝ => s + cFn z0 v * φ1 s) t := by
    have hd : HasDerivAt (fun s : ℝ => s + cFn z0 v * φ1 s) (1 + cFn z0 v * deriv φ1 t) t :=
      (hasDerivAt_id t).add (((hφ1_cd.differentiable (by simp) t).hasDerivAt).const_mul (cFn z0 v))
    rw [hd.deriv]
    have h1 : |cFn z0 v * deriv φ1 t| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hφ1_deriv t) (abs_nonneg _)).trans (hcFn_bd z0 v)
    linarith [(abs_le.mp h1).1]
  have h1D_mono (z0 : ℝ) (v : Euc 2) : StrictMono (fun s : ℝ => s + cFn z0 v * φ1 s) :=
    strictMono_of_deriv_pos fun t => by linarith [h1D_deriv z0 v t]
  have hS_bij : Bijective Sfun := by
    constructor
    · intro z₁ z₂ hEq
      have h0 : z₁ 0 = z₂ 0 := by simpa [Sfun] using congrArg (fun x : Euc4 => x 0) hEq
      have h2 : z₁ 2 = z₂ 2 := by simpa [Sfun] using congrArg (fun x : Euc4 => x 2) hEq
      have h3 : z₁ 3 = z₂ 3 := by simpa [Sfun] using congrArg (fun x : Euc4 => x 3) hEq
      have hv : euc4SndCLM z₁ = euc4SndCLM z₂ := by
        ext i; fin_cases i <;> simpa [euc4SndCLM, euc4ToEuc2Prod] using (by assumption)
      have h1 : z₁ 1 + cFn (z₁ 0) (euc4SndCLM z₁) * φ1 (z₁ 1) =
          z₂ 1 + cFn (z₁ 0) (euc4SndCLM z₁) * φ1 (z₂ 1) := by
        have h := congrArg (fun x : Euc4 => x 1) hEq
        simp only [Sfun, Matrix.cons_val_one] at h
        rwa [← h0, ← hv] at h
      have h1' : z₁ 1 = z₂ 1 := (h1D_mono (z₁ 0) (euc4SndCLM z₁)).injective h1
      ext i; fin_cases i <;> assumption
    · intro w
      let f (s : ℝ) : ℝ := s + cFn (w 0) (euc4SndCLM w) * φ1 s
      have hf_cont : Continuous f := continuous_id.add (continuous_const.mul hφ1_cd.continuous)
      let A : ℝ := min (w 1) (b₀ - 3 * δ) - 1
      let B : ℝ := max (w 1) (b₀ + 3 * δ) + 1
      have hA_eq : f A = A := by
        dsimp only [f, φ1]
        rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith) (fun h => by linarith [min_le_right (w 1) (b₀ - 3 * δ), h.1]),
          mul_zero, add_zero]
      have hB_eq : f B = B := by
        dsimp only [f, φ1]
        rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith) (fun h => by linarith [le_max_right (w 1) (b₀ + 3 * δ), h.2]),
          mul_zero, add_zero]
      have hAB : A ≤ B := by
        have := min_le_left (w 1) (b₀ - 3 * δ); have := le_max_left (w 1) (b₀ + 3 * δ); linarith
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc hAB hf_cont.continuousOn
        (show w 1 ∈ Set.Icc (f A) (f B) from
          ⟨by rw [hA_eq]; linarith [min_le_left (w 1) (b₀ - 3 * δ)],
           by rw [hB_eq]; linarith [le_max_left (w 1) (b₀ + 3 * δ)]⟩)
      refine ⟨WithLp.toLp 2 ![w 0, s, w 2, w 3], ?_⟩
      ext i; fin_cases i
      · simp [Sfun]
      · simpa [Sfun, f, euc4SndCLM, euc4ToEuc2Prod] using hs
      · simp [Sfun]
      · simp [Sfun]
  have hS_fderiv_bij (z : Euc4) : Bijective (fderiv ℝ Sfun z) := by
    have hinj : Injective (fderiv ℝ Sfun z) := by
      rw [injective_iff_map_eq_zero]; intro h hLh
      have hdiff := (hS_cd.differentiable (by simp) z).hasFDerivAt
      have hp (k : Fin 4) (heq : (fun x : Euc4 => Sfun x k) = fun x => x k) : h k = 0 := by
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff).fderiv
        have hcomp : (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ Sfun = EuclideanSpace.proj (𝕜 := ℝ) k := funext fun x => congrFun heq x
        rw [hcomp, (EuclideanSpace.proj (𝕜 := ℝ) k).fderiv] at h1
        have h2 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L h) h1.symm
        simpa [hLh] using h2.symm
      have h0 : h 0 = 0 := hp 0 (funext fun _ => rfl)
      have h2 : h 2 = 0 := hp 2 (funext fun _ => rfl)
      have h3 : h 3 = 0 := hp 3 (funext fun _ => rfl)
      let e1 : Euc4 := WithLp.toLp 2 ![0, 1, 0, 0]
      have hh_eq : h = h 1 • e1 := by ext i; fin_cases i <;> simp [e1, h0, h2, h3]
      let line : ℝ → Euc4 := fun s => z + (s - z 1) • e1
      have hline_at : HasDerivAt line e1 (z 1) := by
        have h := ((hasDerivAt_id (z 1)).sub_const (z 1)).smul_const e1
        simpa [line] using h.const_add z
      have hcomp1 : (fun s : ℝ => (Sfun (line s)) 1) = fun s => s + cFn (z 0) (euc4SndCLM z) * φ1 s := by
        funext s
        have hl0 : line s 0 = z 0 := by simp [line, e1]
        have hl1 : line s 1 = s := by simp [line, e1]
        have hl2 : line s 2 = z 2 := by simp [line, e1]
        have hl3 : line s 3 = z 3 := by simp [line, e1]
        have hlv : euc4SndCLM (line s) = euc4SndCLM z := by
          ext i; fin_cases i <;> simp [euc4SndCLM, euc4ToEuc2Prod, hl2, hl3]
        simp [Sfun, hl0, hl1, hlv]
      have hline_z1 : line (z 1) = z := by simp [line]
      have hd_comp : HasDerivAt (fun s : ℝ => (Sfun (line s)) 1) ((fderiv ℝ Sfun z e1) 1) (z 1) := by
        have hfd1 : HasFDerivAt (fun x : Euc4 => (Sfun x) 1)
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp (fderiv ℝ Sfun z)) (line (z 1)) := by
          rw [hline_z1]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp z hdiff
        exact hfd1.comp_hasDerivAt (z 1) hline_at
      rw [hcomp1] at hd_comp
      have hpos : 1 / 2 ≤ (fderiv ℝ Sfun z e1) 1 := by
        rw [← hd_comp.deriv]; exact h1D_deriv (z 0) (euc4SndCLM z) (z 1)
      have hzero : h 1 * (fderiv ℝ Sfun z e1) 1 = 0 := by
        have := congrArg (fun x : Euc4 => x 1) (show fderiv ℝ Sfun z (h 1 • e1) = 0 from hh_eq ▸ hLh)
        simpa [map_smul] using this
      have h1 : h 1 = 0 := (mul_eq_zero.mp hzero).resolve_right (by linarith)
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eS : Euc4 ≃ Euc4 := Equiv.ofBijective Sfun hS_bij
  have heS_inv_cd : ContDiff ℝ ∞ eS.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := eS.symm y
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Sfun x)
      (LinearMap.ker_eq_bot.mpr (hS_fderiv_bij x).1)
      (LinearMap.range_eq_top.mpr (hS_fderiv_bij x).2)
    have hsf : HasStrictFDerivAt Sfun (eL : Euc4 →L[ℝ] Euc4) x :=
      hS_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph Sfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Sfun x) :=
      hS_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eS.symm =ᶠ[𝓝 (Sfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)] with z hz
      exact eS.injective ((eS.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← eS.apply_symm_apply y]
    exact hloc_cd.congr_of_eventuallyEq hloc_ev
  refine ⟨⟨eS, hS_cd, heS_inv_cd⟩, ?_, ?_, ?_⟩
  · intro z; exact ⟨rfl, by ext i; fin_cases i <;> rfl⟩
  · intro z hz
    have hzero : cFn (z 0) (euc4SndCLM z) * φ1 (z 1) = 0 := by
      by_cases h0 : z 0 ∈ Set.Ioo (a₀ - 3 * δ) (a₀ + 3 * δ)
      · by_cases h1 : z 1 ∈ Set.Ioo (b₀ - 3 * δ) (b₀ + 3 * δ)
        · have hv : R_out ≤ ‖euc4SndCLM z‖ := not_lt.mp fun hlt => hz ⟨h0, h1, hlt⟩
          have hbv0 : bv (‖euc4SndCLM z‖ ^ 2) = 0 := hbv_zero (by nlinarith [norm_nonneg (euc4SndCLM z)])
          simp [cFn, hbv0]
        · dsimp only [φ1]; rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith) h1, mul_zero]
      · have hφ00 : φ0 (z 0) = 0 := smoothBoxBump1D_eq_zero_of_not_mem (by linarith) h0
        simp [cFn, hφ00]
    ext i; fin_cases i
    · rfl
    · change z 1 + cFn (z 0) (euc4SndCLM z) * φ1 (z 1) = z 1; rw [hzero, add_zero]
    · rfl
    · rfl
  · intro z h0 h1 hv
    have hφ0_1 : φ0 (z 0) = 1 :=
      smoothBoxBump1D_eq_one_of_mem (by linarith) (by linarith [h0.1]) (by linarith [h0.2])
    have hφ1_1 : φ1 (z 1) = 1 :=
      smoothBoxBump1D_eq_one_of_mem (by linarith) (by linarith [h1.1]) (by linarith [h1.2])
    have hbv_1 : bv (‖euc4SndCLM z‖ ^ 2) = 1 := hbv_one (by nlinarith [norm_nonneg (euc4SndCLM z)])
    change z 1 + φ0 (z 0) * bv (‖euc4SndCLM z‖ ^ 2) * Δ (euc4SndCLM z) * φ1 (z 1) = _
    rw [hφ0_1, hφ1_1, hbv_1]; ring

end FlatGraphShear

/-! ## Section 3: Unified 3D-Seam Outward-Entry Jacobian Sign Lemma (`s2b_seam_transverse_entry`) -/

section SeamTransverseEntry

/-- **Unified 3D-Seam Transverse Outward-Entry Lemma (`s2b_seam_transverse_entry`)**:
Let `H : Euc4 → Euc4` be `C^∞` on an open neighborhood `U` of `z₀` with `Bijective (fderiv ℝ H z₀)`,
and let `h₁, h₂ : Euc4 → ℝ` be `C^∞` with `h₁ z₀ = 0`, `h₂ (H z₀) = 0`, `fderiv ℝ h₁ z₀ ≠ 0`,
`fderiv ℝ h₂ (H z₀) ≠ 0`, such that near `z₀`:
1. `{z | h₁ z < 0}` maps into `{w | 0 ≤ h₂ w}` (disjoint negative sides!),
2. `{z | h₁ z = 0}` maps into `{w | h₂ w = 0}` (or simply `∀ v, fderiv ℝ h₁ z₀ v = 0 → fderiv ℝ (h₂ ∘ H) z₀ v = 0`).

Then for EVERY outward vector `v_out : Euc4` with `0 < fderiv ℝ h₁ z₀ v_out`:
`fderiv ℝ (h₂ ∘ H) z₀ v_out < 0`, and consequently for all sufficiently small `t > 0`,
`h₂ (H (z₀ + t • v_out)) < 0`! -/
theorem s2b_seam_transverse_entry
    {U : Set Euc4} (hU : IsOpen U) {z₀ : Euc4} (hz₀ : z₀ ∈ U)
    {H : Euc4 → Euc4} (hH_cd : ContDiffOn ℝ ∞ H U)
    (hH_bij : Bijective (fderiv ℝ H z₀))
    {h₁ h₂ : Euc4 → ℝ} (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂)
    (h₁0 : h₁ z₀ = 0) (h₂0 : h₂ (H z₀) = 0)
    (dh₂_ne : fderiv ℝ h₂ (H z₀) ≠ 0)
    (hker : ∀ v : Euc4, fderiv ℝ h₁ z₀ v = 0 → fderiv ℝ (h₂ ∘ H) z₀ v = 0)
    (hside : ∀ᶠ z in 𝓝 z₀, h₁ z < 0 → 0 ≤ h₂ (H z))
    {v_out : Euc4} (hv_pos : 0 < fderiv ℝ h₁ z₀ v_out) :
    fderiv ℝ (h₂ ∘ H) z₀ v_out < 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), h₂ (H (z₀ + t • v_out)) < 0 := by
  have hH_diff : DifferentiableAt ℝ H z₀ := (hH_cd.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp)
  have hh₁_diff : DifferentiableAt ℝ h₁ z₀ := hh₁.differentiable (by simp) z₀
  have hh₂_diff : DifferentiableAt ℝ h₂ (H z₀) := hh₂.differentiable (by simp) (H z₀)
  have hcomp_diff : DifferentiableAt ℝ (h₂ ∘ H) z₀ := hh₂_diff.comp z₀ hH_diff
  -- `fderiv (h₂ ∘ H) z₀` is nonzero because `fderiv h₂ (H z₀) ≠ 0` and `fderiv H z₀` is surjective!
  have hcomp_ne : fderiv ℝ (h₂ ∘ H) z₀ ≠ 0 := by
    intro h0
    apply dh₂_ne
    ext w
    obtain ⟨v, rfl⟩ := hH_bij.2 w
    have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h0
    rw [fderiv_comp z₀ hh₂_diff hH_diff] at this
    simpa using this
  -- Since `ker(dh₁) ⊆ ker(d(h₂ ∘ H))` and `dh₁ v_out > 0`, `d(h₂ ∘ H) v_out ≠ 0`!
  have hd_ne : fderiv ℝ (h₂ ∘ H) z₀ v_out ≠ 0 := by
    intro hv0
    apply hcomp_ne
    ext v
    let c : ℝ := fderiv ℝ h₁ z₀ v / fderiv ℝ h₁ z₀ v_out
    have hker_v : fderiv ℝ h₁ z₀ (v - c • v_out) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, c, div_mul_cancel₀ _ hv_pos.ne', sub_self]
    have h0 := hker (v - c • v_out) hker_v
    simp only [map_sub, map_smul, smul_eq_mul, hv0, mul_zero, sub_zero] at h0
    exact h0
  -- Along `t ↦ z₀ - t • v_out` (`t > 0`), `h₁ < 0` eventually, forcing `h₂ (H (z₀ - t • v_out)) ≥ 0`!
  have hd_neg : fderiv ℝ (h₂ ∘ H) z₀ v_out < 0 := by
    by_contra hge
    have hd_pos : 0 < fderiv ℝ (h₂ ∘ H) z₀ v_out := lt_of_le_of_ne (not_lt.mp hge) hd_ne.symm
    let γ : ℝ → Euc4 := fun t => z₀ + (-t) • v_out
    have hγ_eq : ∀ t, γ t = z₀ - t • v_out := fun t => by simp [γ, sub_eq_add_neg, neg_smul]
    have hγ_at : HasDerivAt γ (-v_out) 0 := by
      have h : HasDerivAt (fun t : ℝ => (-t) • v_out) ((-1 : ℝ) • v_out) 0 :=
        (hasDerivAt_id (0 : ℝ)).neg.smul_const v_out
      simpa [γ] using h.const_add z₀
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hd1 : HasDerivAt (h₁ ∘ γ) (-(fderiv ℝ h₁ z₀ v_out)) 0 := by
      have hf : HasFDerivAt h₁ (fderiv ℝ h₁ z₀) (γ 0) := by rw [hγ0]; exact hh₁_diff.hasFDerivAt
      simpa [map_neg] using hf.comp_hasDerivAt 0 hγ_at
    have hd2 : HasDerivAt ((h₂ ∘ H) ∘ γ) (-(fderiv ℝ (h₂ ∘ H) z₀ v_out)) 0 := by
      have hf : HasFDerivAt (h₂ ∘ H) (fderiv ℝ (h₂ ∘ H) z₀) (γ 0) := by rw [hγ0]; exact hcomp_diff.hasFDerivAt
      simpa [map_neg] using hf.comp_hasDerivAt 0 hγ_at
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), h₁ (γ t) < 0 := by
      have hlim := hd1.tendsto_slope_zero_right
      have hneg_ev := hlim.eventually (Iio_mem_nhds (neg_lt_zero.mpr hv_pos))
      filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht ht0
      simp only [Function.comp_apply, zero_add, hγ0, h₁0, sub_zero, smul_eq_mul] at ht
      have ht_pos : 0 < t := ht0
      nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), h₂ (H (γ t)) < 0 := by
      have hlim := hd2.tendsto_slope_zero_right
      have hneg_ev := hlim.eventually (Iio_mem_nhds (neg_lt_zero.mpr hd_pos))
      filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht ht0
      simp only [Function.comp_apply, zero_add, hγ0, h₂0, sub_zero, smul_eq_mul] at ht
      have ht_pos : 0 < t := ht0
      nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
    have hev_side : ∀ᶠ t in 𝓝[>] (0 : ℝ), h₁ (γ t) < 0 → 0 ≤ h₂ (H (γ t)) :=
      (hγ_at.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (by rwa [hγ0])
    obtain ⟨t, ht1, ht2, hts⟩ := (hev1.and (hev2.and hev_side)).exists
    linarith [hts ht1]
  refine ⟨hd_neg, ?_⟩
  let γp : ℝ → Euc4 := fun t => z₀ + t • v_out
  have hγp_at : HasDerivAt γp v_out 0 := by
    have h : HasDerivAt (fun t : ℝ => t • v_out) ((1 : ℝ) • v_out) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v_out
    simpa [γp] using h.const_add z₀
  have hγp0 : γp 0 = z₀ := by simp [γp]
  have hd2p : HasDerivAt ((h₂ ∘ H) ∘ γp) (fderiv ℝ (h₂ ∘ H) z₀ v_out) 0 := by
    have hf : HasFDerivAt (h₂ ∘ H) (fderiv ℝ (h₂ ∘ H) z₀) (γp 0) := by rw [hγp0]; exact hcomp_diff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγp_at
  have hneg_ev := hd2p.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd_neg)
  filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht ht0
  simp only [Function.comp_apply, zero_add, hγp0, h₂0, sub_zero, smul_eq_mul] at ht
  have ht_pos : 0 < t := ht0
  nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']

end SeamTransverseEntry

/-! ## Section 4: Local Interior Sheet Replacement on `SmoothCap4D` -/

section CapLocalReplace

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Single-Ball Local Diffeomorphism Replacement (`s2b_cap_local_replace_single`)**:
Given `C : SmoothCap4D b`, an interior center `u₀ ∈ OpenD2`, radii `0 < δ₁ < δ₂` with
`closedBall u₀ δ₂ ⊆ OpenD2`, and a `SmoothDiffeo4D M` `Φ` equal to `id` on an open neighborhood
of `C.disc.extMap '' ({z | δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧ ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂} ∩ {‖z.2‖ ≤ 1 + ε})`
(in fact on all `{δ₁ < ‖z.1 - u₀‖ < δ₂}`!), replaces `C` by `Φ ∘ C` strictly inside `ball u₀ δ₂`
while leaving `C` **IDENTICALLY UNCHANGED** outside `ball u₀ δ₁` (including `b.map` and any other sheet!). -/
def s2b_cap_local_replace_single
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (_hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (Φ : SmoothDiffeo4D M)
    (hΦ_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ → ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ →
      Φ (C.disc.extMap z) = C.disc.extMap z)
    (hK_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂})) K)
    (hBdy_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂}))
      (Set.range b.map)) :
    SmoothCap4D b := by
  classical
  let fExt : Euc4 → M := fun z =>
    if (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂ then Φ (C.disc.extMap z) else C.disc.extMap z
  have hfExt_in (z : Euc4) (hz : (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂) :
      fExt z = Φ (C.disc.extMap z) := by simp only [fExt, hz, ↓reduceIte]
  have hfExt_out (z : Euc4) (hz : δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖) :
      fExt z = C.disc.extMap z := by
    dsimp only [fExt]; split_ifs with hb
    · exact hΦ_ann z hz (Metric.mem_ball.mp hb)
    · rfl
  let U_in : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂}
  let U_out : Set Euc4 := {z : Euc4 | δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖}
  have hUin_open : IsOpen U_in := Metric.isOpen_ball.preimage euc4FstCLM.continuous
  have hUout_open : IsOpen U_out := isOpen_lt continuous_const
    ((euc4FstCLM.continuous.sub continuous_const).norm)
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt := by
    intro z
    by_cases hz : z ∈ U_in
    · have hev : fExt =ᶠ[𝓝 z] fun w => Φ (C.disc.extMap w) := by
        filter_upwards [hUin_open.mem_nhds hz] with w hw; exact hfExt_in w hw
      exact (Φ.contMDiff_fwd.comp C.disc.contMDiff_extMap).contMDiffAt.congr_of_eventuallyEq hev
    · have hz_out : z ∈ U_out := lt_of_lt_of_le hδ₁₂ (not_lt.mp fun h => hz h)
      have hev : fExt =ᶠ[𝓝 z] C.disc.extMap := by
        filter_upwards [hUout_open.mem_nhds hz_out] with w hw; exact hfExt_out w hw
      exact C.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev
  let fFram : StandardHandle → M := fun p => fExt (handleToEuc4 p)
  have hfFram_cont : Continuous fFram := hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous
  have hBall_not_bdy (p : attachingRegion) : (p.1.1 : Euc 2) ∉ Metric.ball u₀ δ₂ := by
    intro hb
    have hlt := mem_ball_zero_iff.mp (hBall_open (Metric.ball_subset_closedBall hb))
    rw [mem_sphere_zero_iff_norm.mp p.2] at hlt
    exact lt_irrefl _ hlt
  let hDisc : CInfFramedDisc b :=
    { framing := ⟨fFram, hfFram_cont⟩
      agrees_boundary := fun p => by
        change fExt (handleToEuc4 p.1) = b.map p
        dsimp only [fExt]
        rw [C.disc.extMap_eq p.1, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [hBall_not_bdy p, ↓reduceIte]
        exact C.disc.agrees_boundary p
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        change fExt (handleToEuc4 p) ∈ K at hK
        dsimp only [fExt] at hK
        rw [C.disc.extMap_eq p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hK
        split_ifs at hK with hb
        · exact Set.disjoint_left.mp hK_new ⟨C.disc.framing p, ⟨p, hb, rfl⟩, rfl⟩ hK
        · exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hK
      locally_injective := fun p => by
        obtain ⟨U, hUp, hinj⟩ := C.disc.locally_injective p
        by_cases hb : (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂
        · refine ⟨U ∩ {q : StandardHandle | (q.1 : Euc 2) ∈ Metric.ball u₀ δ₂},
            Filter.inter_mem hUp ((Metric.isOpen_ball.preimage
              (continuous_subtype_val.comp continuous_fst)).mem_nhds hb), fun x hx y hy hEq => ?_⟩
          change fFram x = fFram y at hEq
          have hx' : fFram x = Φ (C.disc.framing x) := by
            change fExt (handleToEuc4 x) = _
            rw [hfExt_in _ (by simpa [handleToEuc4] using hx.2), C.disc.extMap_eq]
          have hy' : fFram y = Φ (C.disc.framing y) := by
            change fExt (handleToEuc4 y) = _
            rw [hfExt_in _ (by simpa [handleToEuc4] using hy.2), C.disc.extMap_eq]
          rw [hx', hy'] at hEq
          exact hinj hx.1 hy.1 (Φ.toHomeomorph.injective hEq)
        · have hout : δ₁ < ‖(p.1 : Euc 2) - u₀‖ := lt_of_lt_of_le hδ₁₂ (not_lt.mp fun h => hb h)
          refine ⟨U ∩ {q : StandardHandle | δ₁ < ‖(q.1 : Euc 2) - u₀‖},
            Filter.inter_mem hUp ((isOpen_lt continuous_const
              ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).mem_nhds hout),
            fun x hx y hy hEq => ?_⟩
          change fFram x = fFram y at hEq
          have hx' : fFram x = C.disc.framing x := by
            change fExt (handleToEuc4 x) = _
            rw [hfExt_out _ (by simpa [handleToEuc4] using hx.2), C.disc.extMap_eq]
          have hy' : fFram y = C.disc.framing y := by
            change fExt (handleToEuc4 y) = _
            rw [hfExt_out _ (by simpa [handleToEuc4] using hy.2), C.disc.extMap_eq]
          rw [hx', hy'] at hEq
          exact hinj hx.1 hy.1 hEq
      extMap := fExt
      contMDiff_extMap := hfExt_cd
      extMap_eq := fun _ => rfl }
  refine
    { disc := hDisc
      bij_fderiv := fun p => by
        dsimp only [hDisc]
        let z := handleToEuc4 p
        by_cases hz : z ∈ U_in
        · have hev : fExt =ᶠ[𝓝 z] fun w => Φ (C.disc.extMap w) := by
            filter_upwards [hUin_open.mem_nhds hz] with w hw; exact hfExt_in w hw
          have hval : fExt z = Φ (C.disc.extMap z) := hev.eq_of_nhds
          have hch : (chartAt Euc4 (fExt z) ∘ fExt) =ᶠ[𝓝 z] (chartAt Euc4 (Φ (C.disc.extMap z)) ∘ (Φ ∘ C.disc.extMap)) := by
            rw [hval]; exact hev.mono fun w hw => by simp [hw]
          change Bijective (fderiv ℝ (chartAt Euc4 (fExt z) ∘ fExt) z)
          rw [hch.fderiv_eq]
          let x₀ := C.disc.extMap z
          let e₁ := chartAt Euc4 x₀
          let e₂ := chartAt Euc4 (Φ x₀)
          have hPhi_diff : DifferentiableAt ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀) := by
            have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀) :=
              ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                (e₂.open_source.mem_nhds (by
                  simp only [Function.comp_apply, e₁.left_inv (mem_chart_source Euc4 x₀)]
                  exact mem_chart_source Euc4 _))).comp _
                (Φ.contMDiff_fwd.contMDiffAt.comp _
                  ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                    (e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source Euc4 x₀)))))
            exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
          have hPhi_bij : Bijective (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀)) := by
            have hg : DifferentiableAt ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀)) := by
              have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀)) :=
                ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                  (e₁.open_source.mem_nhds (by
                    simp only [Function.comp_apply, e₂.left_inv (mem_chart_source Euc4 _),
                      Φ.toHomeomorph.symm_apply_apply]
                    exact mem_chart_source Euc4 x₀))).comp _
                  (Φ.contMDiff_bwd.contMDiffAt.comp _
                    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                      (e₂.open_target.mem_nhds (e₂.map_source (mem_chart_source Euc4 _)))))
              exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
            have hgf : (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm) =ᶠ[𝓝 (e₁ x₀)] id := by
              have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (Φ ⁻¹' e₂.source)) :=
                e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target
                  (e₂.open_source.preimage Φ.toHomeomorph.continuous_toFun)
              have hmem : e₁ x₀ ∈ e₁.target ∩ e₁.symm ⁻¹' (Φ ⁻¹' e₂.source) :=
                ⟨e₁.map_source (mem_chart_source Euc4 x₀), by
                  change Φ (e₁.symm (e₁ x₀)) ∈ e₂.source
                  rw [e₁.left_inv (mem_chart_source Euc4 x₀)]; exact mem_chart_source Euc4 _⟩
              filter_upwards [hopen.mem_nhds hmem] with w hw
              simp only [Function.comp_apply, id_eq]
              rw [e₂.left_inv hw.2, Φ.toHomeomorph.symm_apply_apply, e₁.right_inv hw.1]
            have hfg : (e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) =ᶠ[𝓝 (e₂ (Φ x₀))] id := by
              have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (Φ.toHomeomorph.symm ⁻¹' e₁.source)) :=
                e₂.continuousOn_invFun.isOpen_inter_preimage e₂.open_target
                  (e₁.open_source.preimage Φ.toHomeomorph.continuous_invFun)
              have hmem : e₂ (Φ x₀) ∈ e₂.target ∩ e₂.symm ⁻¹' (Φ.toHomeomorph.symm ⁻¹' e₁.source) :=
                ⟨e₂.map_source (mem_chart_source Euc4 _), by
                  change Φ.toHomeomorph.symm (e₂.symm (e₂ (Φ x₀))) ∈ e₁.source
                  rw [e₂.left_inv (mem_chart_source Euc4 _), Φ.toHomeomorph.symm_apply_apply]; exact mem_chart_source Euc4 x₀⟩
              filter_upwards [hopen.mem_nhds hmem] with w hw
              simp only [Function.comp_apply, id_eq]
              rw [e₁.left_inv hw.2, Φ.toHomeomorph.apply_symm_apply, e₂.right_inv hw.1]
            have h1 : fderiv ℝ ((e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) (e₁ x₀) =
                (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀))).comp
                  (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀)) := by
              have heq : (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀) = e₂ (Φ x₀) := by
                simp only [Function.comp_apply, e₁.left_inv (mem_chart_source Euc4 x₀)]
              have hg' : HasFDerivAt (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm)
                  (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀))) ((e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀)) := by
                rw [heq]; exact hg.hasFDerivAt
              exact (hg'.comp (e₁ x₀) hPhi_diff.hasFDerivAt).fderiv
            rw [hgf.fderiv_eq, fderiv_id] at h1
            have h2 : fderiv ℝ ((e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm)) (e₂ (Φ x₀)) =
                (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀)).comp
                  (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀))) := by
              have heq : (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀)) = e₁ x₀ := by
                simp only [Function.comp_apply, e₂.left_inv (mem_chart_source Euc4 _), Φ.toHomeomorph.symm_apply_apply]
              have hf' : HasFDerivAt (e₂ ∘ Φ ∘ e₁.symm)
                  (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀)) ((e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀))) := by
                rw [heq]; exact hPhi_diff.hasFDerivAt
              exact (hf'.comp (e₂ (Φ x₀)) hg.hasFDerivAt).fderiv
            rw [hfg.fderiv_eq, fderiv_id] at h2
            refine ⟨fun u v h => ?_, fun w => ⟨fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀)) w, ?_⟩⟩
            · have hu : fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀)) (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀) u) = u := by
                simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) h1.symm
              have hv : fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ x₀)) (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀) v) = v := by
                simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) h1.symm
              rw [← hu, ← hv, h]
            · simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) h2.symm
          have hC_diff : DifferentiableAt ℝ (e₁ ∘ C.disc.extMap) z := by
            have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e₁ ∘ C.disc.extMap) z :=
              ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                (e₁.open_source.mem_nhds (mem_chart_source Euc4 x₀))).comp z C.disc.contMDiff_extMap.contMDiffAt
            exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
          have hcomp_ev : (e₂ ∘ (Φ ∘ C.disc.extMap)) =ᶠ[𝓝 z] (e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ C.disc.extMap) := by
            filter_upwards [(e₁.open_source.preimage C.disc.contMDiff_extMap.continuous).mem_nhds
              (mem_chart_source Euc4 x₀)] with w hw
            simp only [Function.comp_apply, e₁.left_inv hw]
          rw [hcomp_ev.fderiv_eq, fderiv_comp z hPhi_diff hC_diff]
          exact hPhi_bij.comp (C.bij_fderiv p)
        · have hz_out : z ∈ U_out := lt_of_lt_of_le hδ₁₂ (not_lt.mp fun h => hz h)
          have hev : fExt =ᶠ[𝓝 z] C.disc.extMap := by
            filter_upwards [hUout_open.mem_nhds hz_out] with w hw; exact hfExt_out w hw
          have hval : fExt z = C.disc.extMap z := hev.eq_of_nhds
          have hch : (chartAt Euc4 (fExt z) ∘ fExt) =ᶠ[𝓝 z] (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) := by
            rw [hval]; exact hev.mono fun w hw => by simp [hw]
          change Bijective (fderiv ℝ (chartAt Euc4 (fExt z) ∘ fExt) z)
          rw [hch.fderiv_eq]; exact C.bij_fderiv p
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        dsimp only [hDisc] at hb
        change fExt (handleToEuc4 p) ∈ Set.range b.map at hb
        dsimp only [fExt] at hb
        rw [C.disc.extMap_eq p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hb
        split_ifs at hb with hpb
        · exact Set.disjoint_left.mp hBdy_new ⟨C.disc.framing p, ⟨p, hpb, rfl⟩, rfl⟩ hb
        · exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ hb }

lemma s2b_cap_local_replace_single_framing_in
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (Φ : SmoothDiffeo4D M)
    (hΦ_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ → ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ →
      Φ (C.disc.extMap z) = C.disc.extMap z)
    (hK_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂})) K)
    (hBdy_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂}))
      (Set.range b.map))
    {p : StandardHandle} (hp : (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂) :
    (s2b_cap_local_replace_single C hδ₁ hδ₁₂ hBall_open Φ hΦ_ann hK_new hBdy_new).disc.framing p =
      Φ (C.disc.framing p) := by
  change (if (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ Metric.ball u₀ δ₂
    then Φ (C.disc.extMap (handleToEuc4 p)) else C.disc.extMap (handleToEuc4 p)) = _
  rw [C.disc.extMap_eq p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [hp, ↓reduceIte]

lemma s2b_cap_local_replace_single_framing_out
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (Φ : SmoothDiffeo4D M)
    (hΦ_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ → ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ →
      Φ (C.disc.extMap z) = C.disc.extMap z)
    (hK_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂})) K)
    (hBdy_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂}))
      (Set.range b.map))
    {p : StandardHandle} (hp : (p.1 : Euc 2) ∉ Metric.ball u₀ δ₂) :
    (s2b_cap_local_replace_single C hδ₁ hδ₁₂ hBall_open Φ hΦ_ann hK_new hBdy_new).disc.framing p =
      C.disc.framing p := by
  change (if (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ Metric.ball u₀ δ₂
    then Φ (C.disc.extMap (handleToEuc4 p)) else C.disc.extMap (handleToEuc4 p)) = _
  rw [C.disc.extMap_eq p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [hp, ↓reduceIte]

lemma s2b_cap_local_replace_single_extMap_out
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (Φ : SmoothDiffeo4D M)
    (hΦ_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ → ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ →
      Φ (C.disc.extMap z) = C.disc.extMap z)
    (hK_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂})) K)
    (hBdy_new : Disjoint (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂}))
      (Set.range b.map))
    {z : Euc4} (hz : (euc4ToEuc2Prod z).1 ∉ Metric.ball u₀ δ₂) :
    (s2b_cap_local_replace_single C hδ₁ hδ₁₂ hBall_open Φ hΦ_ann hK_new hBdy_new).disc.extMap z =
      C.disc.extMap z := by
  change (if (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂ then Φ (C.disc.extMap z) else C.disc.extMap z) = _
  simp only [hz, ↓reduceIte]

end CapLocalReplace

#print axioms Poincare4DModern.Core.s2b_exists_ray_radialStretch4D
#print axioms Poincare4DModern.Core.s2b_exists_flat_graph_shear4D
#print axioms Poincare4DModern.Core.s2b_seam_transverse_entry
#print axioms Poincare4DModern.Core.s2b_cap_local_replace_single

end Poincare4DModern.Core
