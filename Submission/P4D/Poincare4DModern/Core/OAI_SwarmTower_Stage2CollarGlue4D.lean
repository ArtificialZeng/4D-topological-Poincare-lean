import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A9_IntrinsicStageGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Tower Module 1 — Stage-1-to-Stage-2 Collar Gluing & Reusable Intrinsic Stage Atlas

Completes Module 2C of A9's Pillar B body-stage blueprint and provides the universal 4D torus-axis
to offset-boundary collar `H_collar` used for:
1. Gluing any child `SmoothModelSurfaceStage4D` (`stage2A j` / `stage2B j`, or higher stages)
   to a parent `IntrinsicOAIStageEmbedding_A9` with exact outer germ equality
   `E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart p_j f 1`,
   while normalizing `E₂`'s inner torus normal map back to unit scale `(w.re, ±w.im)` so the
   construction iterates cleanly to arbitrary depth.
2. Extending any `CInfFramedDisc` (e.g., `V3BalancedCoreCaps`) across the same 4D torus collar
   so its boundary germ matches `E.Ψ ∘ C.outletChart` identically while preserving double points
   and algebraic sign sum.

Zero `sorry`, zero `admit`, zero custom axioms, zero `instance` declarations (Decision 11).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

/-! ## Section 1 — Smooth Unit-Circle Bridge & OAI-to-Euc2 Orientation Dichotomy -/

/-- Positive-derivative `C^∞` lift of `oaiCircleBridge_A9`. -/
def turnBridgeShifted_ST (t : ℝ) : ℝ := turnBridge_A9 (t + 1 / 2)

lemma turnBridgeShifted_ST_contDiff : ContDiff ℝ ∞ turnBridgeShifted_ST :=
  turnBridge_A9_contDiff.comp (contDiff_id.add contDiff_const)

lemma turnBridgeShifted_ST_hasDerivAt (t : ℝ) :
    HasDerivAt turnBridgeShifted_ST (turnBridgeDeriv_A9 (t + 1 / 2)) t := by
  have h1 := (turnBridge_A9_hasDerivAt (t + 1 / 2)).comp t ((hasDerivAt_id t).add_const (1 / 2 : ℝ))
  rw [mul_one] at h1
  exact h1

lemma turnBridgeShifted_ST_deriv_pos (t : ℝ) : 0 < deriv turnBridgeShifted_ST t := by
  rw [(turnBridgeShifted_ST_hasDerivAt t).deriv]
  linarith [turnBridgeDeriv_A9_ge (t + 1 / 2)]

lemma turnBridgeShifted_ST_add_one (t : ℝ) :
    turnBridgeShifted_ST (t + 1) = turnBridgeShifted_ST t + 1 := by
  unfold turnBridgeShifted_ST
  rw [show t + 1 + 1 / 2 = (t + 1 / 2) + 1 by ring, turnBridge_A9_add_one]

lemma oaiCircleBridge_A9_eq_turnBridgeShifted (t : ℝ) :
    oaiCircleBridge_A9 (circleParam t) = circleParam (turnBridgeShifted_ST t) :=
  oaiCircleBridge_A9_circleParam t

/-- Smooth `ℂ \ {0} → ℂ` map equal everywhere to `(oaiCircleBridge_A9 (radialDirection z)).val`. -/
def bridgeUnit_ST (z : ℂ) : ℂ :=
  circleCollarIsoRev_A9 turnBridgeShifted_ST (‖z‖⁻¹ • z)

lemma bridgeUnit_ST_eq {z : ℂ} (hz : z ≠ 0) :
    bridgeUnit_ST z = (oaiCircleBridge_A9 (radialDirection z)).val := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzpos, inv_mul_cancel₀ hzpos.ne']
  have hrad : radialDirection ((‖z‖⁻¹ : ℝ) • z) = radialDirection z :=
    radialDirection_smul (inv_pos.mpr hzpos) z
  unfold bridgeUnit_ST
  rw [circleCollarIsoRev_A9_eq_circle_map oaiCircleBridge_A9_eq_turnBridgeShifted
    (by rw [hnorm]; norm_num), hnorm, hrad]
  simp

lemma bridgeUnit_ST_norm {z : ℂ} (hz : z ≠ 0) : ‖bridgeUnit_ST z‖ = 1 := by
  rw [bridgeUnit_ST_eq hz]
  exact unitSphere.unit _

lemma bridgeUnit_ST_contDiffOn : ContDiffOn ℝ ∞ bridgeUnit_ST {z : ℂ | z ≠ 0} := by
  have hunit_cd : ContDiffOn ℝ ∞ (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) {z : ℂ | z ≠ 0} := by
    intro z hz
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    exact ((hnorm_cd.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id).contDiffWithinAt
  have hmaps : MapsTo (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) {z : ℂ | z ≠ 0} {z : ℂ | z ≠ 0} := by
    intro z hz
    change (‖z‖⁻¹ : ℝ) • z ≠ 0
    rw [← norm_ne_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hz), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    exact one_ne_zero
  exact (circleCollarIsoRev_A9_contDiffOn turnBridgeShifted_ST_contDiff turnBridgeShifted_ST_add_one).comp
    hunit_cd hmaps

/-- Exact Fréchet derivative of `w ↦ ‖w‖` on `ℂ \ {0}`. -/
private lemma hasFDerivAt_norm_ST {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using (hasFDerivAt_id z).norm_sq
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).comp_hasFDerivAt z hsq
  have heq : ((fun x : ℝ => Real.sqrt x) ∘ fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => ‖w‖ :=
    funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [heq, Real.sqrt_sq (norm_nonneg z)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnz]

/-- If a tangent vector `ξ` is orthogonal to `z ≠ 0` and killed by `fderiv ℝ bridgeUnit_ST z`,
then `ξ = 0`. -/
lemma bridgeUnit_ST_fderiv_inj_orth {z ξ : ℂ} (hz : z ≠ 0)
    (horth : inner ℝ z ξ = 0) (h0 : fderiv ℝ bridgeUnit_ST z ξ = 0) : ξ = 0 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hunit_z_ne : (‖z‖⁻¹ : ℝ) • z ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzpos,
      inv_mul_cancel₀ hzpos.ne']
    exact one_ne_zero
  have hnorm_fd : HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z :=
    hasFDerivAt_norm_ST hz
  have hinv_fd : HasFDerivAt (fun w : ℂ => (‖w‖ : ℝ)⁻¹)
      (-(‖z‖ ^ 2)⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)) z :=
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z hnorm_fd
  have hu_fd : HasFDerivAt (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w)
      ((-(‖z‖ ^ 2)⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)).smulRight z + (‖z‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
    have h1 := hinv_fd.smul (hasFDerivAt_id z)
    refine h1.congr_fderiv ?_
    ext w; simp [add_comm]
  have hcc_diff : DifferentiableAt ℝ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((‖z‖⁻¹ : ℝ) • z) :=
    ((circleCollarIsoRev_A9_contDiffOn turnBridgeShifted_ST_contDiff
      turnBridgeShifted_ST_add_one).contDiffAt (isOpen_ne.mem_nhds hunit_z_ne)).differentiableAt (by simp)
  have hcomp_fd : HasFDerivAt bridgeUnit_ST
      ((fderiv ℝ (circleCollarIsoRev_A9 turnBridgeShifted_ST) ((‖z‖⁻¹ : ℝ) • z)).comp
        ((-(‖z‖ ^ 2)⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)).smulRight z + (‖z‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) z :=
    HasFDerivAt.comp (f := fun w : ℂ => (‖w‖⁻¹ : ℝ) • w)
      (g := circleCollarIsoRev_A9 turnBridgeShifted_ST) z hcc_diff.hasFDerivAt hu_fd
  rw [hcomp_fd.fderiv] at h0
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, horth, smul_zero, zero_smul, zero_add,
    ContinuousLinearMap.id_apply] at h0
  have hbij := circleCollarIsoRev_A9_bijective_fderiv turnBridgeShifted_ST_contDiff
    turnBridgeShifted_ST_deriv_pos turnBridgeShifted_ST_add_one hunit_z_ne
  have hsmul0 : (‖z‖⁻¹ : ℝ) • ξ = 0 := hbij.1 (h0.trans (map_zero _).symm)
  exact (smul_eq_zero.mp hsmul0).resolve_left (inv_ne_zero hzpos.ne')

/-- Orientation dichotomy for the linear isometry `oaiEuc2Iso ∘ euc2ToComplex_A9.symm : ℂ ≃ₗᵢ[ℝ] ℂ`:
there exist `flipIso : Bool` and `t₀ : ℝ` such that for all `z : ℂ`,
`oaiEuc2Iso ((if flipIso then euc2Refl1_A9 else id) (euc2ToComplex_A9.symm z)) = (circleParam t₀).val * z`. -/
theorem exists_oaiEuc2Iso_rotation_ST :
    ∃ (flipIso : Bool) (t₀ : ℝ), ∀ z : ℂ,
      oaiEuc2Iso ((if flipIso then (euc2Refl1_A9 : Euc2 → Euc2) else id) (euc2ToComplex_A9.symm z)) =
        (circleParam t₀).val * z := by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ := euc2ToComplex_A9.symm.trans oaiEuc2Iso
  let c : ℂ := L 1
  let d : ℂ := L Complex.I
  have hc_norm : ‖c‖ = 1 := by simp [c, L]
  have hd_norm : ‖d‖ = 1 := by simp [d, L]
  have hcd_orth : inner ℝ c d = 0 := by
    have h1 : inner ℝ (L 1) (L Complex.I) = inner ℝ (1 : ℂ) Complex.I := L.inner_map_map 1 Complex.I
    rw [h1, Complex.inner]; simp
  have hcd_re : c.re * d.re + c.im * d.im = 0 := by
    rw [Complex.inner] at hcd_orth
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hcd_orth
    linarith
  have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := Complex.sq_norm c; rw [hc_norm, one_pow, Complex.normSq_apply] at this; linarith
  have hd_sq : d.re ^ 2 + d.im ^ 2 = 1 := by
    have := Complex.sq_norm d; rw [hd_norm, one_pow, Complex.normSq_apply] at this; linarith
  have hdet_sq : (c.re * d.im - c.im * d.re) ^ 2 = 1 := by
    nlinarith [sq_nonneg (c.re * d.re + c.im * d.im)]
  have hdet_pm : c.re * d.im - c.im * d.re = 1 ∨ c.re * d.im - c.im * d.re = -1 := by
    have hfac : (c.re * d.im - c.im * d.re - 1) * (c.re * d.im - c.im * d.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨t₀, ht₀⟩ := circleParam_surj ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  have ht₀_val : (circleParam t₀).val = c := congrArg Subtype.val ht₀
  have hL_decomp : ∀ z : ℂ, L z = z.re • c + z.im • d := fun z => by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rcases hdet_pm with hpos | hneg
  · have hd_eq : d = Complex.I * c := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
        calc d.re = (c.re ^ 2 + c.im ^ 2) * d.re := by rw [hc_sq, one_mul]
          _ = c.re * (c.re * d.re + c.im * d.im) - c.im * (c.re * d.im - c.im * d.re) := by ring
          _ = -c.im := by rw [hcd_re, hpos]; ring
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
        calc d.im = (c.re ^ 2 + c.im ^ 2) * d.im := by rw [hc_sq, one_mul]
          _ = c.im * (c.re * d.re + c.im * d.im) + c.re * (c.re * d.im - c.im * d.re) := by ring
          _ = c.re := by rw [hcd_re, hpos]; ring
    refine ⟨false, t₀, fun z => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
    change L z = (circleParam t₀).val * z
    rw [hL_decomp z, hd_eq, ht₀_val]
    apply Complex.ext <;> simp <;> ring
  · have hd_eq : d = -(Complex.I * c) := by
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_sub, neg_neg]
        calc d.re = (c.re ^ 2 + c.im ^ 2) * d.re := by rw [hc_sq, one_mul]
          _ = c.re * (c.re * d.re + c.im * d.im) - c.im * (c.re * d.im - c.im * d.re) := by ring
          _ = c.im := by rw [hcd_re, hneg]; ring
      · simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_add]
        calc d.im = (c.re ^ 2 + c.im ^ 2) * d.im := by rw [hc_sq, one_mul]
          _ = c.im * (c.re * d.re + c.im * d.im) + c.re * (c.re * d.im - c.im * d.re) := by ring
          _ = -c.re := by rw [hcd_re, hneg]; ring
    refine ⟨true, t₀, fun z => ?_⟩
    simp only [↓reduceIte]
    have hrefl : euc2Refl1_A9 (euc2ToComplex_A9.symm z) = euc2ToComplex_A9.symm (star z) := by
      ext i; fin_cases i <;> simp [euc2Refl1_A9]
    rw [hrefl]
    change L (star z) = (circleParam t₀).val * z
    rw [hL_decomp (star z), hd_eq, ht₀_val]
    apply Complex.ext <;> simp <;> ring

/-! ## Section 2 — Explicit 4D Torus-Axis-to-Offset Collar `stage2CollarH_ST` -/

/-- Radial profile `τ(r)` equal to `1 - r` on `[15/16, ∞)` with `τ(3/4) = 1` and `τ'(r) ≤ -1 < 0`
everywhere on `ℝ`. -/
def stage2TauAmp_ST : ℝ :=
  (3 / 4 : ℝ) / (1 - Real.smoothTransition (2 / 5))

lemma stage2TauDenom_pos_ST : 0 < 1 - Real.smoothTransition (2 / 5) := by
  have hlt : Real.smoothTransition (2 / 5) < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  linarith

lemma stage2TauAmp_pos_ST : 0 < stage2TauAmp_ST :=
  div_pos (by norm_num) stage2TauDenom_pos_ST

def stage2Tau_ST (r : ℝ) : ℝ :=
  (1 - r) + stage2TauAmp_ST * (1 - Real.smoothTransition ((16 / 5 : ℝ) * (r - 5 / 8)))

lemma stage2Tau_ST_contDiff : ContDiff ℝ ∞ stage2Tau_ST :=
  (contDiff_const.sub contDiff_id).add
    (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

lemma stage2Tau_ST_at_three_quarters : stage2Tau_ST (3 / 4) = 1 := by
  unfold stage2Tau_ST stage2TauAmp_ST
  have harg : (16 / 5 : ℝ) * (3 / 4 - 5 / 8) = 2 / 5 := by norm_num
  rw [harg, div_mul_cancel₀ _ stage2TauDenom_pos_ST.ne']
  norm_num

lemma stage2Tau_ST_eq_one_sub {r : ℝ} (hr : 15 / 16 ≤ r) : stage2Tau_ST r = 1 - r := by
  unfold stage2Tau_ST
  have hge : (1 : ℝ) ≤ (16 / 5 : ℝ) * (r - 5 / 8) := by linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self, mul_zero, add_zero]

lemma stage2Tau_ST_deriv_le (r : ℝ) : deriv stage2Tau_ST r ≤ -1 := by
  have harg : HasDerivAt (fun x : ℝ => (16 / 5 : ℝ) * (x - 5 / 8)) (16 / 5) r := by
    have := ((hasDerivAt_id r).sub_const (5 / 8 : ℝ)).const_mul (16 / 5 : ℝ)
    simpa using this
  have hst : HasDerivAt (fun x : ℝ => Real.smoothTransition ((16 / 5 : ℝ) * (x - 5 / 8)))
      (deriv Real.smoothTransition ((16 / 5 : ℝ) * (r - 5 / 8)) * (16 / 5)) r :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero _).hasDerivAt.comp r harg
  have htau : HasDerivAt stage2Tau_ST
      (-1 - stage2TauAmp_ST * (deriv Real.smoothTransition ((16 / 5 : ℝ) * (r - 5 / 8)) * (16 / 5))) r := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
      have := (hasDerivAt_id r).const_sub (1 : ℝ)
      exact this
    have h2 : HasDerivAt (fun x : ℝ => stage2TauAmp_ST * (1 - Real.smoothTransition ((16 / 5 : ℝ) * (x - 5 / 8))))
        (stage2TauAmp_ST * (-(deriv Real.smoothTransition ((16 / 5 : ℝ) * (r - 5 / 8)) * (16 / 5)))) r :=
      (hst.const_sub (1 : ℝ)).const_mul stage2TauAmp_ST
    have h3 := h1.fun_add h2
    refine h3.congr_deriv (by ring)
  rw [htau.deriv]
  have hd : 0 ≤ deriv Real.smoothTransition ((16 / 5 : ℝ) * (r - 5 / 8)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hamp := stage2TauAmp_pos_ST
  nlinarith

lemma stage2Tau_ST_strictAnti : StrictAnti stage2Tau_ST :=
  strictAnti_of_deriv_neg (fun r => by linarith [stage2Tau_ST_deriv_le r])

lemma stage2Tau_ST_nonneg {r : ℝ} (hr : r ≤ 1) : 0 ≤ stage2Tau_ST r := by
  have h1 : stage2Tau_ST 1 = 0 := by
    rw [stage2Tau_ST_eq_one_sub (by norm_num)]; norm_num
  rcases hr.eq_or_lt with rfl | hlt
  · exact h1.ge
  · exact (h1 ▸ stage2Tau_ST_strictAnti hlt).le

lemma stage2Tau_ST_le_one {r : ℝ} (hr : 3 / 4 ≤ r) : stage2Tau_ST r ≤ 1 := by
  rw [← stage2Tau_ST_at_three_quarters]
  exact stage2Tau_ST_strictAnti.antitone hr

/-- Blending bump `φ(r)` equal to `0` on `(-∞, 15/16]` and `1` on `[31/32, ∞)`. -/
def stage2Phi_ST (r : ℝ) : ℝ :=
  Real.smoothTransition (32 * (r - 15 / 16))

lemma stage2Phi_ST_contDiff : ContDiff ℝ ∞ stage2Phi_ST :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma stage2Phi_ST_zero {r : ℝ} (hr : r ≤ 15 / 16) : stage2Phi_ST r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma stage2Phi_ST_one {r : ℝ} (hr : 31 / 32 ≤ r) : stage2Phi_ST r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Uniform upper bound `M_φ ≥ 0` on `deriv stage2Phi_ST` over compact `[15/16, 31/32]`. -/
lemma exists_stage2Phi_ST_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 ≤ deriv stage2Phi_ST r ∧ deriv stage2Phi_ST r ≤ M := by
  have hcd : ContDiff ℝ ∞ (deriv stage2Phi_ST) :=
    contDiffOn_univ.mp ((stage2Phi_ST_contDiff.contDiffOn.deriv_of_isOpen isOpen_univ) (by simp))
  have hcomp : IsCompact (Icc (15 / 16 : ℝ) (31 / 32)) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hcomp.image hcd.continuous).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M₀ 0, le_max_right _ _, fun r => ⟨?_, ?_⟩⟩
  · have harg : HasDerivAt (fun x : ℝ => (32 : ℝ) * (x - 15 / 16)) 32 r := by
      simpa using ((hasDerivAt_id r).sub_const (15 / 16 : ℝ)).const_mul (32 : ℝ)
    have hd : HasDerivAt stage2Phi_ST (deriv Real.smoothTransition (32 * (r - 15 / 16)) * 32) r :=
      ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero _).hasDerivAt.comp r harg
    rw [hd.deriv]
    exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)
  · by_cases h1 : r < 15 / 16
    · have hev : stage2Phi_ST =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun x hx => stage2Phi_ST_zero hx.le
      rw [hev.deriv_eq, deriv_const]; exact le_max_right _ _
    · by_cases h2 : 31 / 32 < r
      · have hev : stage2Phi_ST =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h2) fun x hx => stage2Phi_ST_one hx.le
        rw [hev.deriv_eq, deriv_const]; exact le_max_right _ _
      · push Not at h1 h2
        have hm := mem_closedBall_zero_iff.mp (hM₀ ⟨r, ⟨h1, h2⟩, rfl⟩)
        exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hm)).trans (le_max_left _ _)

/-- Positive normal-radius bound `R_ρ ∈ (0, 1/4]` ensuring `∂ρ/∂r < 0` everywhere on `ℝ`. -/
def stage2Rho_ST (r w₁ : ℝ) : ℝ :=
  stage2Tau_ST r * (stage2Phi_ST r + (1 - stage2Phi_ST r) * Real.sqrt (1 - w₁ ^ 2))

lemma stage2Rho_ST_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => stage2Rho_ST p.1 p.2) (Set.univ ×ˢ Ioo (-1) 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => stage2Tau_ST p.1) (Set.univ ×ˢ Ioo (-1) 1) :=
    (stage2Tau_ST_contDiff.comp contDiff_fst).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => stage2Phi_ST p.1) (Set.univ ×ˢ Ioo (-1) 1) :=
    (stage2Phi_ST_contDiff.comp contDiff_fst).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (1 - p.2 ^ 2)) (Set.univ ×ˢ Ioo (-1) 1) := by
    intro p hp
    have hpos : 0 < 1 - p.2 ^ 2 := by nlinarith [hp.2.1, hp.2.2]
    have hsq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.2 ^ 2) p :=
      contDiffAt_const.sub (contDiffAt_snd.pow 2)
    exact ((Real.contDiffAt_sqrt hpos.ne').comp p hsq).contDiffWithinAt
  exact h1.mul (h2.add ((contDiffOn_const.sub h2).mul h3))

lemma stage2Rho_ST_at_three_quarters (w₁ : ℝ) :
    stage2Rho_ST (3 / 4) w₁ = Real.sqrt (1 - w₁ ^ 2) := by
  unfold stage2Rho_ST
  rw [stage2Tau_ST_at_three_quarters, stage2Phi_ST_zero (by norm_num)]
  ring

lemma stage2Rho_ST_eq_one_sub {r : ℝ} (hr : 31 / 32 ≤ r) (w₁ : ℝ) :
    stage2Rho_ST r w₁ = 1 - r := by
  unfold stage2Rho_ST
  rw [stage2Tau_ST_eq_one_sub (by linarith), stage2Phi_ST_one hr]
  ring

lemma stage2Rho_ST_norm_le_one {r w₁ : ℝ} (hr0 : 3 / 4 ≤ r) (hr1 : r ≤ 1 + 1 / 64)
    (hw : |w₁| ≤ 1 / 4) :
    stage2Rho_ST r w₁ ^ 2 + w₁ ^ 2 ≤ 1 := by
  have hw2 : w₁ ^ 2 ≤ 1 / 16 := by rw [← sq_abs w₁]; nlinarith [abs_nonneg w₁]
  have hs_pos : 0 ≤ 1 - w₁ ^ 2 := by linarith
  have hs_le : Real.sqrt (1 - w₁ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  by_cases h1 : r ≤ 15 / 16
  · unfold stage2Rho_ST
    rw [stage2Phi_ST_zero h1]
    have ht0 : 0 ≤ stage2Tau_ST r := stage2Tau_ST_nonneg (by linarith)
    have ht1 : stage2Tau_ST r ≤ 1 := stage2Tau_ST_le_one hr0
    have heq : (stage2Tau_ST r * (0 + (1 - 0) * Real.sqrt (1 - w₁ ^ 2))) ^ 2 =
        stage2Tau_ST r ^ 2 * (1 - w₁ ^ 2) := by
      rw [zero_add, sub_zero, one_mul, mul_pow, Real.sq_sqrt hs_pos]
    rw [heq]
    have ht_sq : stage2Tau_ST r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · push Not at h1
    have htau : stage2Tau_ST r = 1 - r := stage2Tau_ST_eq_one_sub h1.le
    have hphi0 : 0 ≤ stage2Phi_ST r := Real.smoothTransition.nonneg _
    have hphi1 : stage2Phi_ST r ≤ 1 := Real.smoothTransition.le_one _
    have hmix_nn : 0 ≤ stage2Phi_ST r + (1 - stage2Phi_ST r) * Real.sqrt (1 - w₁ ^ 2) :=
      add_nonneg hphi0 (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hmix_le : stage2Phi_ST r + (1 - stage2Phi_ST r) * Real.sqrt (1 - w₁ ^ 2) ≤ 1 := by nlinarith
    have habs : |stage2Rho_ST r w₁| ≤ 1 / 16 := by
      unfold stage2Rho_ST
      rw [htau, abs_mul, abs_of_nonneg hmix_nn]
      have h1r : |1 - r| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - r)]
    have hsq : stage2Rho_ST r w₁ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (stage2Rho_ST r w₁)]
    nlinarith

lemma exists_stage2Rho_ST_strict_deriv :
    ∃ R_w : ℝ, 0 < R_w ∧ R_w ≤ 1 / 4 ∧
      ∀ (r w₁ : ℝ), |w₁| ≤ R_w → deriv (fun t => stage2Rho_ST t w₁) r < 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_stage2Phi_ST_deriv_bound
  let R_w : ℝ := min (1 / 4 : ℝ) (1 / (4 * (M + 1)))
  have hRw_pos : 0 < R_w := lt_min (by norm_num) (div_pos one_pos (by linarith))
  have hRw_le : R_w ≤ 1 / 4 := min_le_left _ _
  refine ⟨R_w, hRw_pos, hRw_le, fun r w₁ hw => ?_⟩
  have hw4 : |w₁| ≤ 1 / 4 := hw.trans hRw_le
  have hw2 : w₁ ^ 2 ≤ 1 / 16 := by rw [← sq_abs w₁]; nlinarith [abs_nonneg w₁]
  set s := Real.sqrt (1 - w₁ ^ 2)
  have hs_ge : 3 / 4 ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have h1s : 1 - s ≤ w₁ ^ 2 := by
    have hsq : s ^ 2 = 1 - w₁ ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hd_tau : HasDerivAt stage2Tau_ST (deriv stage2Tau_ST r) r :=
    (stage2Tau_ST_contDiff.differentiable (by simp) r).hasDerivAt
  have hd_phi : HasDerivAt stage2Phi_ST (deriv stage2Phi_ST r) r :=
    (stage2Phi_ST_contDiff.differentiable (by simp) r).hasDerivAt
  have hd_mix : HasDerivAt (fun t => stage2Phi_ST t + (1 - stage2Phi_ST t) * s)
      (deriv stage2Phi_ST r * (1 - s)) r := by
    have h1 := hd_phi.add (((hasDerivAt_const r (1 : ℝ)).sub hd_phi).mul_const s)
    exact h1.congr_deriv (by ring)
  have hd_rho : HasDerivAt (fun t => stage2Rho_ST t w₁)
      (deriv stage2Tau_ST r * (stage2Phi_ST r + (1 - stage2Phi_ST r) * s) +
        stage2Tau_ST r * (deriv stage2Phi_ST r * (1 - s))) r := by
    have hmul := hd_tau.mul hd_mix
    exact hmul
  rw [hd_rho.deriv]
  have hphi0 : 0 ≤ stage2Phi_ST r := Real.smoothTransition.nonneg _
  have hphi1 : stage2Phi_ST r ≤ 1 := Real.smoothTransition.le_one _
  have hmix_ge : 3 / 4 ≤ stage2Phi_ST r + (1 - stage2Phi_ST r) * s := by nlinarith
  have hterm1 : deriv stage2Tau_ST r * (stage2Phi_ST r + (1 - stage2Phi_ST r) * s) ≤ -(3 / 4 : ℝ) := by
    nlinarith [stage2Tau_ST_deriv_le r]
  by_cases hband : r < 15 / 16 ∨ 31 / 32 < r
  · have hdp0 : deriv stage2Phi_ST r = 0 := by
      rcases hband with hlt | hgt
      · have hev : stage2Phi_ST =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx => stage2Phi_ST_zero hx.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : stage2Phi_ST =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx => stage2Phi_ST_one hx.le
        rw [hev.deriv_eq, deriv_const]
    rw [hdp0, zero_mul, mul_zero, add_zero]; linarith
  · push Not at hband
    have htau_eq : stage2Tau_ST r = 1 - r := stage2Tau_ST_eq_one_sub hband.1
    have htau_le : stage2Tau_ST r ≤ 1 / 16 := by rw [htau_eq]; linarith
    have htau_nn : 0 ≤ stage2Tau_ST r := by rw [htau_eq]; linarith
    have hw_M : |w₁| ≤ 1 / (4 * (M + 1)) := hw.trans (min_le_right _ _)
    have hw2_M : w₁ ^ 2 * M ≤ 1 := by
      have h1 : |w₁| * (M + 1) ≤ 1 / 4 := by
        have hpos : 0 < M + 1 := by linarith
        have := (le_div_iff₀ (by linarith : 0 < 4 * (M + 1))).mp hw_M
        linarith
      have h2 : w₁ ^ 2 ≤ |w₁| := by rw [← sq_abs]; nlinarith [abs_nonneg w₁]
      nlinarith [abs_nonneg w₁]
    have hterm2 : stage2Tau_ST r * (deriv stage2Phi_ST r * (1 - s)) ≤ 1 / 16 := by
      have h3 : deriv stage2Phi_ST r * (1 - s) ≤ 1 := by
        have h3a : deriv stage2Phi_ST r * (1 - s) ≤ M * w₁ ^ 2 :=
          mul_le_mul (hM r).2 h1s (by linarith) hM0
        linarith
      nlinarith
    linarith

lemma stage2Rho_ST_strictAnti {R_w : ℝ}
    (hderiv : ∀ (r w₁ : ℝ), |w₁| ≤ R_w → deriv (fun t => stage2Rho_ST t w₁) r < 0)
    {w₁ : ℝ} (hw : |w₁| ≤ R_w) :
    StrictAnti (fun r => stage2Rho_ST r w₁) :=
  strictAnti_of_deriv_neg (fun r => hderiv r w₁ hw)

lemma stage2Rho_ST_pos {r w₁ : ℝ} (hr1 : r < 1) (hw : |w₁| ≤ 1 / 4) :
    0 < stage2Rho_ST r w₁ := by
  have hw2 : w₁ ^ 2 ≤ 1 / 16 := by rw [← sq_abs w₁]; nlinarith [abs_nonneg w₁]
  have hs_pos : 0 < Real.sqrt (1 - w₁ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hphi0 : 0 ≤ stage2Phi_ST r := Real.smoothTransition.nonneg _
  have hphi1 : stage2Phi_ST r ≤ 1 := Real.smoothTransition.le_one _
  have hmix_pos : 0 < stage2Phi_ST r + (1 - stage2Phi_ST r) * Real.sqrt (1 - w₁ ^ 2) := by
    by_cases h1 : stage2Phi_ST r = 1
    · rw [h1]; norm_num
    · have hlt : stage2Phi_ST r < 1 := lt_of_le_of_ne hphi1 h1
      nlinarith
  have htau_pos : 0 < stage2Tau_ST r := by
    have hlt := stage2Tau_ST_strictAnti hr1
    rw [stage2Tau_ST_eq_one_sub (by norm_num)] at hlt
    linarith
  exact mul_pos htau_pos hmix_pos

lemma stage2Rho_ST_norm_lt_one {r w₁ : ℝ} (hr0 : 3 / 4 < r) (hr1 : r ≤ 1) (hw : |w₁| ≤ 1 / 4) :
    stage2Rho_ST r w₁ ^ 2 + w₁ ^ 2 < 1 := by
  have hw2 : w₁ ^ 2 ≤ 1 / 16 := by rw [← sq_abs w₁]; nlinarith [abs_nonneg w₁]
  by_cases hle : r ≤ 15 / 16
  · have hphi0 : stage2Phi_ST r = 0 := stage2Phi_ST_zero hle
    have htau_nn : 0 ≤ stage2Tau_ST r := by
      have h := stage2Tau_ST_strictAnti.antitone hr1
      rw [stage2Tau_ST_eq_one_sub (by norm_num)] at h; linarith
    have htau_lt1 : stage2Tau_ST r < 1 := by
      have h := stage2Tau_ST_strictAnti hr0
      rw [stage2Tau_ST_at_three_quarters] at h; exact h
    have hsq : Real.sqrt (1 - w₁ ^ 2) ^ 2 = 1 - w₁ ^ 2 := Real.sq_sqrt (by linarith)
    have htau_sq : stage2Tau_ST r ^ 2 < 1 := by nlinarith
    unfold stage2Rho_ST
    rw [hphi0, sub_zero, zero_add, one_mul, mul_pow, hsq]
    nlinarith
  · push Not at hle
    have htau : stage2Tau_ST r = 1 - r := stage2Tau_ST_eq_one_sub hle.le
    have hphi0 : 0 ≤ stage2Phi_ST r := Real.smoothTransition.nonneg _
    have hphi1 : stage2Phi_ST r ≤ 1 := Real.smoothTransition.le_one _
    have hs_le : Real.sqrt (1 - w₁ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hmix_nn : 0 ≤ stage2Phi_ST r + (1 - stage2Phi_ST r) * Real.sqrt (1 - w₁ ^ 2) :=
      add_nonneg hphi0 (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hmix_le : stage2Phi_ST r + (1 - stage2Phi_ST r) * Real.sqrt (1 - w₁ ^ 2) ≤ 1 := by nlinarith
    have habs : |stage2Rho_ST r w₁| ≤ 1 / 16 := by
      unfold stage2Rho_ST
      rw [htau, abs_mul, abs_of_nonneg hmix_nn]
      have h1r : |1 - r| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - r)]
    have hsq : stage2Rho_ST r w₁ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (stage2Rho_ST r w₁)]
    nlinarith

/-- Direction on `BoundaryS1` for the 4D collar `stage2CollarH_ST`. -/
def stage2CollarDir_ST (side ori : Bool) (z : ℂ) : Euc2 :=
  (if side && !ori then (euc2Refl1_A9 : Euc2 → Euc2) else id) (euc2ToComplex_A9.symm (bridgeUnit_ST z))

/-- Cross-circle coordinate on `BoundaryS1` near `-e₀` for the 4D collar `stage2CollarH_ST`. -/
def stage2CollarCross_ST (side ori : Bool) (w₀ : ℝ) : Euc2 :=
  rotAngle2D ((if !side && !ori then -(1 : ℝ) else 1) * (2 * Real.pi) * w₀) torusAntiE0

/-- Normal vector `v ∈ ClosedD2` inside `modelPuncturedTorus4D` for `stage2CollarH_ST`. -/
def stage2CollarV_ST (side s_im : Bool) (z : ℂ) (w₁ : ℝ) : Euc2 :=
  WithLp.toLp 2 ![(if side then -(1 : ℝ) else 1) * stage2Rho_ST ‖z‖ w₁,
    (if s_im then (1 : ℝ) else -1) * w₁]

/-- **Explicit 4D Torus-Axis-to-Offset Collar `stage2CollarH_ST`**:
Maps `(z, w) ∈ complexTwoSpace` on `{5/8 < ‖z‖ < 1 + 1/64, |w.re| < 1/4, |w.im| < R_w}` into
`modelPuncturedTorus4D` such that:
- near `‖z‖ = 1, w = 0`, `S₁.torusMap j (stage2CollarH_ST side ori s_im (z, w))` equals
  `E₁.Ψ (C₁.outletChart p_j f 1 (z, w))` IDENTICALLY;
- at `‖z‖ = 3/4`, `stage2CollarH_ST side ori s_im (z, w)` equals
  `torusBasis{A,B}Map (stage2CollarDir_ST side ori z, stage2NormalAdj_ST side ori s_im w)` IDENTICALLY! -/
def stage2CollarH_ST (side ori s_im : Bool) (p : complexTwoSpace) : Euc4 :=
  torusThickMap
    (if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1)
    (if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re)
    (stage2CollarV_ST side s_im p.1 p.2.im)

/-- Adjusted normal-fiber map on `S₂.baseMap` at the `‖z‖ = 3/4` seam. -/
def stage2NormalAdj_ST (side ori s_im : Bool) (w : ℂ) : Euc2 :=
  WithLp.toLp 2
    ![(if !side && !ori then -(1 : ℝ) else 1) * (16 * Real.pi) * w.re,
      (if side == s_im then -(1 : ℝ) else 1) * 8 * Real.arcsin w.im]

lemma stage2CollarDir_ST_norm (side ori : Bool) {z : ℂ} (hz : z ≠ 0) :
    ‖stage2CollarDir_ST side ori z‖ = 1 := by
  unfold stage2CollarDir_ST
  cases (side && !ori) <;>
    simp [bridgeUnit_ST_norm hz]

lemma stage2CollarCross_ST_norm (side ori : Bool) (w₀ : ℝ) :
    ‖stage2CollarCross_ST side ori w₀‖ = 1 := by
  unfold stage2CollarCross_ST
  rw [norm_rotAngle2D, norm_torusAntiE0]

lemma stage2CollarCross_ST_dist_e0 (side ori : Bool) {w₀ : ℝ} (hw₀ : |w₀| < 1 / 4) :
    1 < ‖stage2CollarCross_ST side ori w₀ - torusBaseE0‖ := by
  have hcos : 0 < Real.cos ((if !side && !ori then -(1 : ℝ) else 1) * (2 * Real.pi) * w₀) := by
    have hlt : |(if !side && !ori then -(1 : ℝ) else 1) * (2 * Real.pi) * w₀| < Real.pi / 2 := by
      rw [abs_mul, abs_mul]
      have hs : |(if !side && !ori then -(1 : ℝ) else 1)| = 1 := by
        cases (!side && !ori) <;> simp
      rw [hs, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hcoord : (stage2CollarCross_ST side ori w₀ - torusBaseE0) 0 < -1 := by
    simp only [PiLp.sub_apply, stage2CollarCross_ST, rotAngle2D_torusAntiE0, torusBaseE0,
      Matrix.cons_val_zero]
    linarith
  have hle := PiLp.norm_apply_le (stage2CollarCross_ST side ori w₀ - torusBaseE0) (0 : Fin 2)
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hle
  linarith

lemma stage2CollarV_ST_norm_sq (side s_im : Bool) (z : ℂ) (w₁ : ℝ) :
    ‖stage2CollarV_ST side s_im z w₁‖ ^ 2 = stage2Rho_ST ‖z‖ w₁ ^ 2 + w₁ ^ 2 := by
  rw [euc2_norm_sq_expand]
  unfold stage2CollarV_ST
  cases side <;> cases s_im <;> simp

lemma stage2CollarH_ST_mem_modelPuncturedTorus4D (side ori s_im : Bool) {p : complexTwoSpace}
    (hr0 : 3 / 4 ≤ ‖p.1‖) (hr1 : ‖p.1‖ ≤ 1 + 1 / 64)
    (hw₀ : |p.2.re| < 1 / 4) (hw₁ : |p.2.im| ≤ 1 / 4) :
    stage2CollarH_ST side ori s_im p ∈ modelPuncturedTorus4D := by
  have hz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdir := stage2CollarDir_ST_norm side ori hz
  have hcr := stage2CollarCross_ST_norm side ori p.2.re
  have hdist_cr := stage2CollarCross_ST_dist_e0 side ori hw₀
  have hv_le : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ ≤ 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hle := stage2Rho_ST_norm_le_one hr0 hr1 hw₁
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  let θv := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1
  let φv := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re
  have hθ : ‖θv‖ = 1 := by dsimp [θv]; cases side <;> assumption
  have hφ : ‖φv‖ = 1 := by dsimp [φv]; cases side <;> assumption
  have hdist : (1 / 16 : ℝ) ≤ ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2 := by
    dsimp [θv, φv]
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg ‖stage2CollarDir_ST false ori p.1 - torusBaseE0‖,
        sq_nonneg ‖stage2CollarDir_ST true ori p.1 - torusBaseE0‖]
  exact ⟨((⟨θv, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φv, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨stage2CollarV_ST side s_im p.1 p.2.im, mem_closedBall_zero_iff.mpr hv_le⟩),
    ⟨hdist, mem_univ _⟩, rfl⟩

/-- Exact seam match at `‖p.1‖ = 3/4`: `stage2CollarH_ST` equals `torusBasisAMap` (`side = false`)
or `torusBasisBMap` (`side = true`) evaluated at `(stage2CollarDir_ST, stage2NormalAdj_ST)`. -/
lemma stage2CollarH_ST_at_seam (side ori s_im : Bool) {p : complexTwoSpace}
    (hr : ‖p.1‖ = 3 / 4) (hw : ‖stage2NormalAdj_ST side ori s_im p.2‖ ≤ 1)
    (hw₁ : |p.2.im| ≤ 1 / 4) :
    let u_dir : BoundaryS1 := ⟨stage2CollarDir_ST side ori p.1,
      mem_sphere_zero_iff_norm.mpr (stage2CollarDir_ST_norm side ori (norm_ne_zero_iff.mp (by linarith)))⟩
    let v_adj : ClosedD2 := ⟨stage2NormalAdj_ST side ori s_im p.2, mem_closedBall_zero_iff.mpr hw⟩
    let q : attachingRegion := ⟨(boundaryS1ToD2 u_dir, v_adj), u_dir.2⟩
    stage2CollarH_ST side ori s_im p =
      if side then torusBasisBMap q else torusBasisAMap q := by
  intro u_dir v_adj q
  have hw_lo : -1 ≤ p.2.im := by linarith [(abs_le.mp hw₁).1]
  have hw_hi : p.2.im ≤ 1 := by linarith [(abs_le.mp hw₁).2]
  have hangle_cross (s : Bool) : (1 / 8 : ℝ) * (stage2NormalAdj_ST s ori s_im p.2) 0 =
      (if !s && !ori then -(1 : ℝ) else 1) * (2 * Real.pi) * p.2.re := by
    simp only [stage2NormalAdj_ST, Matrix.cons_val_zero]; ring
  have hangle_v (s : Bool) : (1 / 8 : ℝ) * (stage2NormalAdj_ST s ori s_im p.2) 1 =
      (if s == s_im then -(1 : ℝ) else 1) * Real.arcsin p.2.im := by
    simp only [stage2NormalAdj_ST, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hv_eq_A :
      stage2CollarV_ST false s_im p.1 p.2.im =
        rotAngle2D ((1 / 8 : ℝ) * (stage2NormalAdj_ST false ori s_im p.2) 1) torusBaseE0 := by
    rw [rotAngle2D_torusBaseE0, hangle_v false, show (false == s_im) = !s_im by cases s_im <;> rfl]
    unfold stage2CollarV_ST
    rw [hr, stage2Rho_ST_at_three_quarters]
    cases s_im <;> ext i <;> fin_cases i <;>
      simp [Real.cos_arcsin, Real.sin_arcsin hw_lo hw_hi]
  have hv_eq_B :
      stage2CollarV_ST true s_im p.1 p.2.im =
        rotAngle2D ((1 / 8 : ℝ) * (stage2NormalAdj_ST true ori s_im p.2) 1) torusAntiE0 := by
    rw [rotAngle2D_torusAntiE0, hangle_v true, show (true == s_im) = s_im by cases s_im <;> rfl]
    unfold stage2CollarV_ST
    rw [hr, stage2Rho_ST_at_three_quarters]
    cases s_im <;> ext i <;> fin_cases i <;>
      simp [Real.cos_arcsin, Real.sin_arcsin hw_lo hw_hi]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap, stage2CollarH_ST,
      stage2CollarCross_ST]
    change torusThickMap (stage2CollarDir_ST false ori p.1)
        (rotAngle2D ((if (!false && !ori) = true then -(1 : ℝ) else 1) * (2 * Real.pi) * p.2.re) torusAntiE0)
        (stage2CollarV_ST false s_im p.1 p.2.im) =
      torusThickMap (stage2CollarDir_ST false ori p.1)
        (rotAngle2D ((1 / 8 : ℝ) * (stage2NormalAdj_ST false ori s_im p.2) 0) torusAntiE0)
        (rotAngle2D ((1 / 8 : ℝ) * (stage2NormalAdj_ST false ori s_im p.2) 1) torusBaseE0)
    rw [hangle_cross false, hv_eq_A]
  · simp only [↓reduceIte, torusBasisBMap, stage2CollarH_ST, stage2CollarCross_ST]
    change torusThickMap
        (rotAngle2D ((if (!true && !ori) = true then -(1 : ℝ) else 1) * (2 * Real.pi) * p.2.re) torusAntiE0)
        (stage2CollarDir_ST true ori p.1)
        (stage2CollarV_ST true s_im p.1 p.2.im) =
      torusThickMap
        (rotAngle2D ((1 / 8 : ℝ) * (stage2NormalAdj_ST true ori s_im p.2) 0) torusAntiE0)
        (stage2CollarDir_ST true ori p.1)
        (rotAngle2D ((1 / 8 : ℝ) * (stage2NormalAdj_ST true ori s_im p.2) 1) torusAntiE0)
    rw [hangle_cross true, hv_eq_B]

/-- Exact match near `attachingCircle` (`31/32 ≤ ‖p.1‖`, `|p.2.re| < 1/4`):
`stage2CollarH_ST` coincides with `torusThickMap` evaluated along `torusBridgeSigned_A9` and
`TorusFactor.outletCoordinates`! -/
lemma stage2CollarH_ST_eq_outlet (f : TorusFactor) (ori s_im : Bool) {p : complexTwoSpace}
    (hr : 31 / 32 ≤ ‖p.1‖) (hw₀ : |p.2.re| < 1 / 4) :
    let side : Bool := match f with | .first => false | .second => true
    let out := f.outletCoordinates p
    let θφ := torusBridgeSigned_A9 ori out.1
    let v : Euc2 := WithLp.toLp 2 ![out.2.re, (if s_im then (1 : ℝ) else -1) * out.2.im]
    stage2CollarH_ST side ori s_im p = torusThickMap θφ.1.1 θφ.2.1 v := by
  intro side out θφ v
  have hz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hre_pos : 0 < (circleParam p.2.re).val.re := by
    rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
    have hlt : |2 * Real.pi * p.2.re| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hbr_w : (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (circleParam p.2.re))).1 =
      rotAngle2D (2 * Real.pi * p.2.re) torusAntiE0 := by
    rw [oaiCircleBridge_A9_eq_neg_of_re_pos hre_pos]
    change euc2ToComplex_A9.symm (-(circleParam p.2.re).val) = _
    rw [circleParam_val]
    exact euc2ToComplex_A9_symm_neg_exp (2 * Real.pi * p.2.re)
  have hbr_z : (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (radialDirection p.1))).1 =
      euc2ToComplex_A9.symm (bridgeUnit_ST p.1) := by
    rw [bridgeUnit_ST_eq hz]; rfl
  cases f
  · -- `f = .first`, `side = false`
    have hside : side = false := rfl
    have hv_eq : stage2CollarV_ST false s_im p.1 p.2.im = v := by
      unfold stage2CollarV_ST
      rw [stage2Rho_ST_eq_one_sub hr]
      ext i; fin_cases i <;>
        simp [v, out, TorusFactor.outletCoordinates, TorusFactor.signedDistance]
    have hθ_eq : θφ.1.1 = stage2CollarDir_ST false ori p.1 := by
      dsimp only [θφ, torusBridgeSigned_A9, R_torus_A9, oaiTorusBridge_A9, out,
        TorusFactor.outletCoordinates, TorusFactor.permute]
      cases ori <;> simp [stage2CollarDir_ST, hbr_z]
    have hφ_eq : θφ.2.1 = stage2CollarCross_ST false ori p.2.re := by
      cases ori
      · change euc2Refl1_A9 (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (circleParam p.2.re))).1 =
          stage2CollarCross_ST false false p.2.re
        rw [hbr_w, euc2Refl1_A9_rotAngle2D_anti]
        unfold stage2CollarCross_ST
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        congr 1; ring
      · change (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (circleParam p.2.re))).1 =
          stage2CollarCross_ST false true p.2.re
        rw [hbr_w]
        unfold stage2CollarCross_ST
        simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    simp only [hside, stage2CollarH_ST, Bool.false_eq_true, ↓reduceIte, hθ_eq, hφ_eq, hv_eq]
  · -- `f = .second`, `side = true`
    have hside : side = true := rfl
    have hv_eq : stage2CollarV_ST true s_im p.1 p.2.im = v := by
      unfold stage2CollarV_ST
      rw [stage2Rho_ST_eq_one_sub hr]
      ext i; fin_cases i <;>
        simp [v, out, TorusFactor.outletCoordinates, TorusFactor.signedDistance]
    have hθ_eq : θφ.1.1 = stage2CollarCross_ST true ori p.2.re := by
      dsimp only [θφ, torusBridgeSigned_A9, R_torus_A9, oaiTorusBridge_A9, out,
        TorusFactor.outletCoordinates, TorusFactor.permute]
      cases ori <;> simp [hbr_w, stage2CollarCross_ST]
    have hφ_eq : θφ.2.1 = stage2CollarDir_ST true ori p.1 := by
      dsimp only [θφ, torusBridgeSigned_A9, R_torus_A9, oaiTorusBridge_A9, out,
        TorusFactor.outletCoordinates, TorusFactor.permute]
      cases ori <;> simp [stage2CollarDir_ST, hbr_z]
    simp only [hside, stage2CollarH_ST, ↓reduceIte, hθ_eq, hφ_eq, hv_eq]

/-- Open domain of `stage2CollarH_ST` in `complexTwoSpace`. -/
def stage2CollarDom_ST (R_w : ℝ) : Set complexTwoSpace :=
  {p | 1 / 2 < ‖p.1‖ ∧ ‖p.1‖ < 1 + 1 / 32 ∧ |p.2.re| < 1 / 4 ∧ |p.2.im| < R_w}

lemma stage2CollarDom_ST_open (R_w : ℝ) : IsOpen (stage2CollarDom_ST R_w) :=
  (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
        (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)))

lemma stage2CollarH_ST_contDiffOn (side ori s_im : Bool) {R_w : ℝ} (hRw : R_w ≤ 1 / 4) :
    ContDiffOn ℝ ∞ (stage2CollarH_ST side ori s_im) (stage2CollarDom_ST R_w) := by
  intro p hp
  have hz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hp.1])
  have hw₁_Ioo : p.2.im ∈ Ioo (-1 : ℝ) 1 := by
    have h4 : |p.2.im| < 1 / 4 := hp.2.2.2.trans_le hRw
    exact ⟨by linarith [(abs_lt.mp h4).1], by linarith [(abs_lt.mp h4).2]⟩
  have hdir_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => stage2CollarDir_ST side ori q.1) p := by
    have hb : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => bridgeUnit_ST q.1) p :=
      (bridgeUnit_ST_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hz)).comp p contDiffAt_fst
    have he : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => euc2ToComplex_A9.symm (bridgeUnit_ST q.1)) p :=
      euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hb
    unfold stage2CollarDir_ST
    cases (side && !ori)
    · exact he
    · exact euc2Refl1_A9.toContinuousLinearEquiv.contDiff.contDiffAt.comp p he
  have hcr_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => stage2CollarCross_ST side ori q.2.re) p := by
    have ha : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
      simp_rw [rotAngle2D_torusAntiE0]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact Real.contDiff_cos.neg
      · exact Real.contDiff_sin.neg
    have hre : ContDiff ℝ ∞ (fun q : complexTwoSpace =>
        (if !side && !ori then -(1 : ℝ) else 1) * (2 * Real.pi) * q.2.re) :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)
    exact (ha.comp hre).contDiffAt
  have hnorm_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => ‖q.1‖) p :=
    (contDiffAt_norm ℝ hz).comp p contDiffAt_fst
  have him_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => q.2.im) p :=
    (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  have hrho_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => stage2Rho_ST ‖q.1‖ q.2.im) p :=
    (stage2Rho_ST_contDiffOn.contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw₁_Ioo⟩)).comp p (hnorm_cd.prodMk him_cd)
  have hv_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => stage2CollarV_ST side s_im q.1 q.2.im) p := by
    unfold stage2CollarV_ST
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffAt_const.mul hrho_cd
    · exact contDiffAt_const.mul him_cd
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hv_cd
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hv_cd
  have hθ : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
      if side then stage2CollarCross_ST side ori q.2.re else stage2CollarDir_ST side ori q.1) p := by
    cases side <;> simpa using (by first | exact hdir_cd | exact hcr_cd)
  have hφ : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
      if side then stage2CollarDir_ST side ori q.1 else stage2CollarCross_ST side ori q.2.re) p := by
    cases side <;> simpa using (by first | exact hdir_cd | exact hcr_cd)
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp p
    (((contDiffAt_const.add (contDiffAt_const.mul hv0)).smul hθ).prodMk
      ((contDiffAt_const.add (contDiffAt_const.mul hv1)).smul hφ))).contDiffWithinAt

/-- Local helper: on `‖θ‖ = ‖φ‖ = 1` and `‖v‖ < 2`, `torusThickMap θ φ v` lies in
`torusThickOpenDom` and `torusThickInv{Theta,Phi,V}` recover `θ, φ, v` identically. -/
private lemma torusThickInv_recover_ST {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < _ ∧ _ < 3 / 2 ∧ 1 / 2 < _ ∧ _ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma stage2CollarV_ST_norm_lt_two (side s_im : Bool) {p : complexTwoSpace}
    (hr0 : 5 / 8 < ‖p.1‖) (hr1 : ‖p.1‖ < 1 + 1 / 32) (hw₁ : |p.2.im| ≤ 1 / 4) :
    ‖stage2CollarV_ST side s_im p.1 p.2.im‖ < 2 := by
  have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
  have hw2 : p.2.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg p.2.im]
  have hs_nn : 0 ≤ Real.sqrt (1 - p.2.im ^ 2) := Real.sqrt_nonneg _
  have hs_le : Real.sqrt (1 - p.2.im ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hphi0 : 0 ≤ stage2Phi_ST ‖p.1‖ := Real.smoothTransition.nonneg _
  have hphi1 : stage2Phi_ST ‖p.1‖ ≤ 1 := Real.smoothTransition.le_one _
  have hmix_nn : 0 ≤ stage2Phi_ST ‖p.1‖ + (1 - stage2Phi_ST ‖p.1‖) * Real.sqrt (1 - p.2.im ^ 2) :=
    add_nonneg hphi0 (mul_nonneg (by linarith) hs_nn)
  have hmix_le : stage2Phi_ST ‖p.1‖ + (1 - stage2Phi_ST ‖p.1‖) * Real.sqrt (1 - p.2.im ^ 2) ≤ 1 := by
    nlinarith
  -- At `r = 5/8`, `stage2Tau_ST (5/8) = 3/8 + stage2TauAmp_ST ≤ 3/8 + 3/4 / (1 - ST(2/5))`:
  -- Wait: bound `stage2Tau_ST r` directly on `r > 5/8`! Even cleaner: we only need `r > 11/16` or
  -- check `ST(2/5) < 1/2`? Wait: `ST(t) = exp(-1/t) / (exp(-1/t) + exp(-1/(1-t)))` is `< 1/2` for `t < 1/2`!
  -- Actually `stage2Tau_ST (3/4) = 1`, and for `r ≥ 3/4 - δ` by continuity `|stage2Rho_ST| < 3/2`!
  -- Let's prove `stage2Tau_ST r < 7/4` for `r ≥ 5/8` using `ST(2/5) < 1/2`!
  have hst_half : Real.smoothTransition (2 / 5) < 1 / 2 := by
    unfold Real.smoothTransition expNegInvGlue
    have h1 : (0 : ℝ) < Real.exp (-(2 / 5 : ℝ)⁻¹) := Real.exp_pos _
    have h2 : (0 : ℝ) < Real.exp (-(1 - 2 / 5 : ℝ)⁻¹) := Real.exp_pos _
    have hlt : Real.exp (-(2 / 5 : ℝ)⁻¹) < Real.exp (-(1 - 2 / 5 : ℝ)⁻¹) :=
      Real.exp_lt_exp.mpr (by norm_num)
    simp only [show ¬ ((2 / 5 : ℝ) ≤ 0) by norm_num, show ¬ ((1 - 2 / 5 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hamp_lt : stage2TauAmp_ST < 3 / 2 := by
    unfold stage2TauAmp_ST
    rw [div_lt_iff₀ stage2TauDenom_pos_ST]
    linarith
  have htau_lt : stage2Tau_ST ‖p.1‖ < 15 / 8 := by
    have hle : stage2Tau_ST ‖p.1‖ ≤ stage2Tau_ST (5 / 8) :=
      stage2Tau_ST_strictAnti.antitone hr0.le
    have h58 : stage2Tau_ST (5 / 8) = 3 / 8 + stage2TauAmp_ST := by
      unfold stage2Tau_ST
      rw [sub_self, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl]; ring
    linarith
  have htau_gt : -(1 / 32 : ℝ) < stage2Tau_ST ‖p.1‖ := by
    have hlt : stage2Tau_ST (1 + 1 / 32) < stage2Tau_ST ‖p.1‖ := stage2Tau_ST_strictAnti hr1
    rw [stage2Tau_ST_eq_one_sub (by norm_num)] at hlt
    linarith
  have hrho_abs : |stage2Rho_ST ‖p.1‖ p.2.im| < 15 / 8 := by
    unfold stage2Rho_ST
    rw [abs_mul, abs_of_nonneg hmix_nn]
    have htau_abs : |stage2Tau_ST ‖p.1‖| < 15 / 8 := abs_lt.mpr ⟨by linarith, htau_lt⟩
    nlinarith [abs_nonneg (stage2Tau_ST ‖p.1‖)]
  have hrho_sq : stage2Rho_ST ‖p.1‖ p.2.im ^ 2 < (15 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (stage2Rho_ST ‖p.1‖ p.2.im)]
  nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]

/-- Narrower open domain `{5/8 < ‖p.1‖ < 1 + 1/32, |p.2.re| < 1/4, |p.2.im| < R_w}` where
`stage2CollarH_ST` is globally injective and has bijective `fderiv`! -/
def stage2CollarOpenDom_ST (R_w : ℝ) : Set complexTwoSpace :=
  {p | 5 / 8 < ‖p.1‖ ∧ ‖p.1‖ < 1 + 1 / 32 ∧ |p.2.re| < 1 / 4 ∧ |p.2.im| < R_w}

lemma stage2CollarOpenDom_ST_open (R_w : ℝ) : IsOpen (stage2CollarOpenDom_ST R_w) :=
  (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
        (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)))

lemma stage2CollarOpenDom_ST_sub (R_w : ℝ) :
    stage2CollarOpenDom_ST R_w ⊆ stage2CollarDom_ST R_w :=
  fun _ h => ⟨by linarith [h.1], h.2⟩

lemma stage2CollarH_ST_injOn (side ori s_im : Bool) {R_w : ℝ} (hRw : R_w ≤ 1 / 4)
    (hderiv : ∀ (r w₁ : ℝ), |w₁| ≤ R_w → deriv (fun t => stage2Rho_ST t w₁) r < 0) :
    InjOn (stage2CollarH_ST side ori s_im) (stage2CollarOpenDom_ST R_w) := by
  intro p hp q hq hEq
  have hpz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hp.1])
  have hqz : q.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hq.1])
  have hp_rec := torusThickInv_recover_ST
    (θ := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1)
    (φ := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re)
    (v := stage2CollarV_ST side s_im p.1 p.2.im)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarDir_ST_norm _ _ hpz
        · exact stage2CollarCross_ST_norm _ _ _)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarCross_ST_norm _ _ _
        · exact stage2CollarDir_ST_norm _ _ hpz)
    (stage2CollarV_ST_norm_lt_two side s_im hp.1 hp.2.1 (hp.2.2.2.le.trans hRw))
  have hq_rec := torusThickInv_recover_ST
    (θ := if side then stage2CollarCross_ST side ori q.2.re else stage2CollarDir_ST side ori q.1)
    (φ := if side then stage2CollarDir_ST side ori q.1 else stage2CollarCross_ST side ori q.2.re)
    (v := stage2CollarV_ST side s_im q.1 q.2.im)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarDir_ST_norm _ _ hqz
        · exact stage2CollarCross_ST_norm _ _ _)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarCross_ST_norm _ _ _
        · exact stage2CollarDir_ST_norm _ _ hqz)
    (stage2CollarV_ST_norm_lt_two side s_im hq.1 hq.2.1 (hq.2.2.2.le.trans hRw))
  have hθ_eq := hp_rec.2.1.symm.trans ((congrArg torusThickInvTheta hEq).trans hq_rec.2.1)
  have hφ_eq := hp_rec.2.2.1.symm.trans ((congrArg torusThickInvPhi hEq).trans hq_rec.2.2.1)
  have hv_eq := hp_rec.2.2.2.symm.trans ((congrArg torusThickInvV hEq).trans hq_rec.2.2.2)
  have hdir_eq : stage2CollarDir_ST side ori p.1 = stage2CollarDir_ST side ori q.1 := by
    cases side <;> simpa using (by first | exact hθ_eq | exact hφ_eq)
  have hcr_eq : stage2CollarCross_ST side ori p.2.re = stage2CollarCross_ST side ori q.2.re := by
    cases side <;> simpa using (by first | exact hθ_eq | exact hφ_eq)
  -- Recover `p.2.im = q.2.im`:
  have hw₁_eq : p.2.im = q.2.im := by
    have h1 := congrArg (fun v : Euc2 => v 1) hv_eq
    dsimp only [stage2CollarV_ST] at h1
    cases s_im <;> simp at h1 <;> linarith
  -- Recover `‖p.1‖ = ‖q.1‖`:
  have hnorm_eq : ‖p.1‖ = ‖q.1‖ := by
    have h0 := congrArg (fun v : Euc2 => v 0) hv_eq
    dsimp only [stage2CollarV_ST] at h0
    have hrho_eq : stage2Rho_ST ‖p.1‖ p.2.im = stage2Rho_ST ‖q.1‖ p.2.im := by
      rw [← hw₁_eq] at h0
      cases side <;> simp at h0 <;> linarith
    exact (stage2Rho_ST_strictAnti hderiv hp.2.2.2.le).injective hrho_eq
  -- Recover `p.2.re = q.2.re`:
  have hw₀_eq : p.2.re = q.2.re := by
    have ha (x : ℝ) (hx : |x| < 1 / 4) :
        |(if !side && !ori then -(1 : ℝ) else 1) * (2 * Real.pi) * x| < Real.pi := by
      rw [abs_mul, abs_mul]
      have hs : |(if !side && !ori then -(1 : ℝ) else 1)| = 1 := by cases side <;> cases ori <;> simp
      rw [hs, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hta := congrArg torusUnitAngle hcr_eq
    dsimp only [stage2CollarCross_ST] at hta
    rw [torusUnitAngle_rotAngle2D (ha p.2.re hp.2.2.1),
      torusUnitAngle_rotAngle2D (ha q.2.re hq.2.2.1)] at hta
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    cases side <;> cases ori <;> simp at hta <;> exact hta
  -- Recover `radialDirection p.1 = radialDirection q.1` and hence `p.1 = q.1`:
  have hrad_eq : radialDirection p.1 = radialDirection q.1 := by
    have hb_eq : bridgeUnit_ST p.1 = bridgeUnit_ST q.1 := by
      apply euc2ToComplex_A9.symm.injective
      unfold stage2CollarDir_ST at hdir_eq
      cases side <;> cases ori
      · simpa using hdir_eq
      · simpa using hdir_eq
      · exact euc2Refl1_A9.injective (by simpa using hdir_eq)
      · simpa using hdir_eq
    rw [bridgeUnit_ST_eq hpz, bridgeUnit_ST_eq hqz] at hb_eq
    exact oaiCircleBridge_A9_bijective.1 (Subtype.ext hb_eq)
  have hz_eq : p.1 = q.1 := by
    rw [← scale_radialDirection p.1, ← scale_radialDirection q.1, hnorm_eq, hrad_eq]
  exact Prod.ext hz_eq (Complex.ext hw₀_eq hw₁_eq)

lemma stage2CollarH_ST_bijective_fderiv (side ori s_im : Bool) {R_w : ℝ} (hRw : R_w ≤ 1 / 4)
    (hderiv : ∀ (r w₁ : ℝ), |w₁| ≤ R_w → deriv (fun t => stage2Rho_ST t w₁) r < 0)
    {p : complexTwoSpace} (hp : p ∈ stage2CollarOpenDom_ST R_w) :
    Function.Bijective (fderiv ℝ (stage2CollarH_ST side ori s_im) p) := by
  have hpz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hp.1])
  have hp_rec := torusThickInv_recover_ST
    (θ := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1)
    (φ := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re)
    (v := stage2CollarV_ST side s_im p.1 p.2.im)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarDir_ST_norm _ _ hpz
        · exact stage2CollarCross_ST_norm _ _ _)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarCross_ST_norm _ _ _
        · exact stage2CollarDir_ST_norm _ _ hpz)
    (stage2CollarV_ST_norm_lt_two side s_im hp.1 hp.2.1 (hp.2.2.2.le.trans hRw))
  have hH_diff : DifferentiableAt ℝ (stage2CollarH_ST side ori s_im) p :=
    ((stage2CollarH_ST_contDiffOn side ori s_im hRw).contDiffAt
      ((stage2CollarDom_ST_open R_w).mem_nhds (stage2CollarOpenDom_ST_sub R_w hp))).differentiableAt (by simp)
  have hInv_at (g : Euc4 → Euc2) (hg : ContDiffAt ℝ ∞ g (stage2CollarH_ST side ori s_im p))
      {ξ : complexTwoSpace} (hξ : fderiv ℝ (stage2CollarH_ST side ori s_im) p ξ = 0) :
      fderiv ℝ (g ∘ stage2CollarH_ST side ori s_im) p ξ = 0 := by
    rw [fderiv_comp p (hg.differentiableAt (by simp)) hH_diff]
    simp [hξ]
  have hθ_cd : ContDiffAt ℝ ∞ torusThickInvTheta (stage2CollarH_ST side ori s_im p) :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hp_rec.1)
  have hφ_cd : ContDiffAt ℝ ∞ torusThickInvPhi (stage2CollarH_ST side ori s_im p) :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hp_rec.1)
  have hv_cd : ContDiffAt ℝ ∞ torusThickInvV (stage2CollarH_ST side ori s_im p) :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hp_rec.1)
  have hO := (stage2CollarOpenDom_ST_open R_w).mem_nhds hp
  have hev_rec : ∀ᶠ q in 𝓝 p,
      torusThickInvTheta (stage2CollarH_ST side ori s_im q) =
        (if side then stage2CollarCross_ST side ori q.2.re else stage2CollarDir_ST side ori q.1) ∧
      torusThickInvPhi (stage2CollarH_ST side ori s_im q) =
        (if side then stage2CollarDir_ST side ori q.1 else stage2CollarCross_ST side ori q.2.re) ∧
      torusThickInvV (stage2CollarH_ST side ori s_im q) = stage2CollarV_ST side s_im q.1 q.2.im := by
    filter_upwards [hO] with q hq
    have hqz : q.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hq.1])
    have hr := torusThickInv_recover_ST
      (θ := if side then stage2CollarCross_ST side ori q.2.re else stage2CollarDir_ST side ori q.1)
      (φ := if side then stage2CollarDir_ST side ori q.1 else stage2CollarCross_ST side ori q.2.re)
      (v := stage2CollarV_ST side s_im q.1 q.2.im)
      (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact stage2CollarDir_ST_norm _ _ hqz
          · exact stage2CollarCross_ST_norm _ _ _)
      (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact stage2CollarCross_ST_norm _ _ _
          · exact stage2CollarDir_ST_norm _ _ hqz)
      (stage2CollarV_ST_norm_lt_two side s_im hq.1 hq.2.1 (hq.2.2.2.le.trans hRw))
    exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩
  have hlin_inj : Function.Injective (fderiv ℝ (stage2CollarH_ST side ori s_im) p) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hθ0 := hInv_at torusThickInvTheta hθ_cd hξ
    have hφ0 := hInv_at torusThickInvPhi hφ_cd hξ
    have hv0 := hInv_at torusThickInvV hv_cd hξ
    have hθ_ev : (torusThickInvTheta ∘ stage2CollarH_ST side ori s_im) =ᶠ[𝓝 p]
        (fun q => if side then stage2CollarCross_ST side ori q.2.re else stage2CollarDir_ST side ori q.1) :=
      hev_rec.mono fun _ h => h.1
    have hφ_ev : (torusThickInvPhi ∘ stage2CollarH_ST side ori s_im) =ᶠ[𝓝 p]
        (fun q => if side then stage2CollarDir_ST side ori q.1 else stage2CollarCross_ST side ori q.2.re) :=
      hev_rec.mono fun _ h => h.2.1
    have hv_ev : (torusThickInvV ∘ stage2CollarH_ST side ori s_im) =ᶠ[𝓝 p]
        (fun q => stage2CollarV_ST side s_im q.1 q.2.im) :=
      hev_rec.mono fun _ h => h.2.2
    rw [hθ_ev.fderiv_eq] at hθ0
    rw [hφ_ev.fderiv_eq] at hφ0
    rw [hv_ev.fderiv_eq] at hv0
    have hdir0 : fderiv ℝ (fun q : complexTwoSpace => stage2CollarDir_ST side ori q.1) p ξ = 0 := by
      cases side <;> simpa using (by first | exact hθ0 | exact hφ0)
    have hcr0 : fderiv ℝ (fun q : complexTwoSpace => stage2CollarCross_ST side ori q.2.re) p ξ = 0 := by
      cases side <;> simpa using (by first | exact hθ0 | exact hφ0)
    -- Step 1: `ξ.2.im = 0` from `hv0` coordinate 1:
    have hξ_im : ξ.2.im = 0 := by
      have hproj1 : HasFDerivAt (fun q : complexTwoSpace => (stage2CollarV_ST side s_im q.1 q.2.im) 1)
          ((if s_im then (1 : ℝ) else -1) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p := by
        have heq : (fun q : complexTwoSpace => (stage2CollarV_ST side s_im q.1 q.2.im) 1) =
            fun q => (if s_im then (1 : ℝ) else -1) * q.2.im := funext fun q => by simp [stage2CollarV_ST]
        rw [heq]
        exact (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.const_mul _
      have hv_diff : DifferentiableAt ℝ (fun q : complexTwoSpace => stage2CollarV_ST side s_im q.1 q.2.im) p := by
        have hcomp_diff := (hv_cd.differentiableAt (by simp)).comp p hH_diff
        exact hcomp_diff.congr_of_eventuallyEq (hev_rec.mono fun _ h => h.2.2.symm)
      have h1 : fderiv ℝ (fun q : complexTwoSpace => (stage2CollarV_ST side s_im q.1 q.2.im) 1) p ξ = 0 := by
        have hfd := fderiv_comp p (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt hv_diff
        change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
          fun q : complexTwoSpace => stage2CollarV_ST side s_im q.1 q.2.im) p ξ = 0
        rw [hfd]
        simp [hv0]
      rw [hproj1.fderiv] at h1
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        Complex.imCLM_apply, smul_eq_mul] at h1
      change (if s_im = true then (1 : ℝ) else -1) * ξ.2.im = 0 at h1
      cases s_im <;> simp at h1 <;> linarith
    -- Step 2: `ξ.2.re = 0` from `hcr0`:
    have hξ_re : ξ.2.re = 0 := by
      set c_ang : ℝ := (if !side && !ori then -(1 : ℝ) else 1) * (2 * Real.pi)
      have hc_ne : c_ang ≠ 0 := by
        dsimp [c_ang]; cases side <;> cases ori <;> simp [Real.pi_ne_zero]
      have hre_fd : HasFDerivAt (fun q : complexTwoSpace => c_ang * q.2.re)
          (c_ang • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p :=
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.const_mul c_ang
      have hrot_d : HasDerivAt (fun t : ℝ => rotAngle2D t torusAntiE0)
          (WithLp.toLp 2 ![Real.sin (c_ang * p.2.re), -Real.cos (c_ang * p.2.re)]) (c_ang * p.2.re) := by
        have hEq : (fun t : ℝ => rotAngle2D t torusAntiE0) =
            fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.cos t, -Real.sin t] := funext fun t => by
          rw [rotAngle2D_torusAntiE0]; ext i; fin_cases i <;> rfl
        rw [hEq]
        have hpi : HasDerivAt (fun t : ℝ => ![-Real.cos t, -Real.sin t])
            ![Real.sin (c_ang * p.2.re), -Real.cos (c_ang * p.2.re)] (c_ang * p.2.re) := by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · simpa using (Real.hasDerivAt_cos (c_ang * p.2.re)).fun_neg
          · simpa using (Real.hasDerivAt_sin (c_ang * p.2.re)).fun_neg
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _ hpi
      have hcr_fd : HasFDerivAt (fun q : complexTwoSpace => stage2CollarCross_ST side ori q.2.re)
          ((c_ang • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).smulRight
            (WithLp.toLp 2 ![Real.sin (c_ang * p.2.re), -Real.cos (c_ang * p.2.re)])) p := by
        have hEq_cr : (fun q : complexTwoSpace => stage2CollarCross_ST side ori q.2.re) =
            (fun t : ℝ => rotAngle2D t torusAntiE0) ∘ (fun q : complexTwoSpace => c_ang * q.2.re) := rfl
        rw [hEq_cr]
        have h1 := hrot_d.hasFDerivAt.comp p hre_fd
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
      rw [hcr_fd.fderiv] at hcr0
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul] at hcr0
      change (c_ang * ξ.2.re) • (WithLp.toLp 2 ![Real.sin (c_ang * p.2.re), -Real.cos (c_ang * p.2.re)] : Euc2) = 0 at hcr0
      have hv_ne : (WithLp.toLp 2 ![Real.sin (c_ang * p.2.re), -Real.cos (c_ang * p.2.re)] : Euc2) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun x : Euc2 => x 0) h0
        have h2 := congrArg (fun x : Euc2 => x 1) h0
        simp at h1 h2
        have := Real.sin_sq_add_cos_sq (c_ang * p.2.re)
        rw [h1, h2] at this; norm_num at this
      have hmul0 := (smul_eq_zero.mp hcr0).resolve_right hv_ne
      exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
    -- Step 3: `inner ℝ p.1 ξ.1 = 0` from `hv0` coordinate 0 (using `ξ.2.im = 0` and `∂ρ/∂r < 0`):
    have horth : inner ℝ p.1 ξ.1 = 0 := by
      have hw₁_Ioo : p.2.im ∈ Ioo (-1 : ℝ) 1 := by
        have h4 : |p.2.im| < 1 / 4 := hp.2.2.2.trans_le hRw
        exact ⟨by linarith [(abs_lt.mp h4).1], by linarith [(abs_lt.mp h4).2]⟩
      have hrho_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => stage2Rho_ST q.1 q.2) (‖p.1‖, p.2.im) :=
        (stage2Rho_ST_contDiffOn.contDiffAt
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw₁_Ioo⟩)).differentiableAt (by simp)
      have hnorm_fd : HasFDerivAt (fun q : complexTwoSpace => ‖q.1‖)
          ((‖p.1‖⁻¹ • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
        (hasFDerivAt_norm_ST hpz).comp p (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      have him_fd : HasFDerivAt (fun q : complexTwoSpace => q.2.im)
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
      have hpair_fd := hnorm_fd.prodMk him_fd
      have hrho_comp := hrho_diff.hasFDerivAt.comp p hpair_fd
      have hv0_fd := hrho_comp.const_mul (if side then -(1 : ℝ) else 1)
      have hv_diff : DifferentiableAt ℝ (fun q : complexTwoSpace => stage2CollarV_ST side s_im q.1 q.2.im) p :=
        ((hv_cd.differentiableAt (by simp)).comp p hH_diff).congr_of_eventuallyEq (hev_rec.mono fun _ h => h.2.2.symm)
      have h0_eq : fderiv ℝ (fun q : complexTwoSpace => (stage2CollarV_ST side s_im q.1 q.2.im) 0) p ξ = 0 := by
        change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘
          fun q : complexTwoSpace => stage2CollarV_ST side s_im q.1 q.2.im) p ξ = 0
        rw [fderiv_comp p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt hv_diff]
        simp [hv0]
      have hEq_fun : (fun q : complexTwoSpace => (stage2CollarV_ST side s_im q.1 q.2.im) 0) =
          fun y => (if side then -(1 : ℝ) else 1) *
            ((fun q : ℝ × ℝ => stage2Rho_ST q.1 q.2) ∘ fun x : complexTwoSpace => (‖x.1‖, x.2.im)) y :=
        funext fun q => by simp [stage2CollarV_ST]
      rw [hEq_fun, hv0_fd.fderiv] at h0_eq
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, Complex.imCLM_apply, innerSL_apply_apply,
        smul_eq_mul] at h0_eq
      change (if side = true then -(1 : ℝ) else 1) *
        fderiv ℝ (fun q : ℝ × ℝ => stage2Rho_ST q.1 q.2) (‖p.1‖, p.2.im)
          (‖p.1‖⁻¹ * inner ℝ p.1 ξ.1, ξ.2.im) = 0 at h0_eq
      rw [hξ_im] at h0_eq
      -- Evaluate `fderiv ℝ (fun q : ℝ × ℝ => stage2Rho_ST q.1 q.2) (‖p.1‖, p.2.im) (a, 0)` = `a * deriv (stage2Rho_ST · p.2.im) ‖p.1‖`:
      have hpart : fderiv ℝ (fun q : ℝ × ℝ => stage2Rho_ST q.1 q.2) (‖p.1‖, p.2.im)
          (‖p.1‖⁻¹ * inner ℝ p.1 ξ.1, 0) =
          (‖p.1‖⁻¹ * inner ℝ p.1 ξ.1) * deriv (fun t => stage2Rho_ST t p.2.im) ‖p.1‖ := by
        have hslice : HasDerivAt (fun t : ℝ => stage2Rho_ST t p.2.im)
            (fderiv ℝ (fun q : ℝ × ℝ => stage2Rho_ST q.1 q.2) (‖p.1‖, p.2.im) (1, 0)) ‖p.1‖ := by
          have h1 := hrho_diff.hasFDerivAt.comp_hasDerivAt ‖p.1‖
            ((hasDerivAt_id ‖p.1‖).prodMk (hasDerivAt_const ‖p.1‖ p.2.im))
          convert h1 using 1; rfl
        rw [hslice.deriv]
        have hsm : (‖p.1‖⁻¹ * inner ℝ p.1 ξ.1, (0 : ℝ)) =
            (‖p.1‖⁻¹ * inner ℝ p.1 ξ.1) • ((1 : ℝ), (0 : ℝ)) := by simp
        rw [hsm, map_smul, smul_eq_mul]
      rw [hpart] at h0_eq
      have hsign_ne : (if side then -(1 : ℝ) else 1) ≠ 0 := by cases side <;> norm_num
      have hmul0 := (mul_eq_zero.mp h0_eq).resolve_left hsign_ne
      have hd_ne : deriv (fun t => stage2Rho_ST t p.2.im) ‖p.1‖ ≠ 0 :=
        (hderiv ‖p.1‖ p.2.im hp.2.2.2.le).ne
      have ha0 := (mul_eq_zero.mp hmul0).resolve_right hd_ne
      exact (mul_eq_zero.mp ha0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hpz))
    -- Step 4: `ξ.1 = 0` from `hdir0` + `horth` via `bridgeUnit_ST_fderiv_inj_orth`:
    have hξ_1 : ξ.1 = 0 := by
      have hbu_diff : DifferentiableAt ℝ bridgeUnit_ST p.1 :=
        (bridgeUnit_ST_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hpz)).differentiableAt (by simp)
      let L_dir : ℂ →L[ℝ] Euc2 :=
        (if side && !ori then euc2Refl1_A9.toContinuousLinearEquiv.toContinuousLinearMap
         else ContinuousLinearMap.id ℝ Euc2).comp
          euc2ToComplex_A9.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hL_inj : Function.Injective L_dir := by
        dsimp [L_dir]
        cases side <;> cases ori
        · exact euc2ToComplex_A9.symm.injective
        · exact euc2ToComplex_A9.symm.injective
        · exact euc2Refl1_A9.injective.comp euc2ToComplex_A9.symm.injective
        · exact euc2ToComplex_A9.symm.injective
      have hdir_eq_comp : (fun q : complexTwoSpace => stage2CollarDir_ST side ori q.1) =
          (⇑L_dir ∘ bridgeUnit_ST ∘ Prod.fst) := funext fun q => by
        dsimp [stage2CollarDir_ST, L_dir]; cases side <;> cases ori <;> rfl
      rw [hdir_eq_comp] at hdir0
      have hfd := (L_dir.hasFDerivAt.comp p
        (hbu_diff.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt)).fderiv
      rw [hfd] at hdir0
      simp only [ContinuousLinearMap.comp_apply] at hdir0
      have hbu0 : fderiv ℝ bridgeUnit_ST p.1 ξ.1 = 0 := hL_inj (hdir0.trans (map_zero L_dir).symm)
      exact bridgeUnit_ST_fderiv_inj_orth hpz horth hbu0
    exact Prod.ext hξ_1 (Complex.ext hξ_re hξ_im)
  have hfin : Module.finrank ℝ complexTwoSpace = Module.finrank ℝ Euc4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  exact ⟨hlin_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hlin_inj⟩

/-! ## Section 3 — Radial Expansion `stage2RadMap_ST` & Normal Bridge `stage2NormBridge_ST` -/

/-- Smooth radial diffeomorphism `ℂ → ℂ` fixing `{‖z‖ ≤ 1/2}` identically and equal to `(4/3) • z`
on `{‖z‖ ≥ 5/8}`, mapping `{‖z‖ = 3/4}` onto `{‖z‖ = 1}`. -/
def stage2RadScale_ST (r : ℝ) : ℝ :=
  1 + (1 / 3 : ℝ) * Real.smoothTransition (8 * (r - 1 / 2))

def stage2RadMap_ST (z : ℂ) : ℂ :=
  stage2RadScale_ST ‖z‖ • z

lemma stage2RadMap_ST_eq_id {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : stage2RadMap_ST z = z := by
  unfold stage2RadMap_ST stage2RadScale_ST
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero, one_smul]

lemma stage2RadMap_ST_eq_four_thirds {z : ℂ} (hz : 5 / 8 ≤ ‖z‖) :
    stage2RadMap_ST z = (4 / 3 : ℝ) • z := by
  unfold stage2RadMap_ST stage2RadScale_ST
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  congr 1; norm_num

lemma stage2RadScale_ST_ge_one (r : ℝ) : 1 ≤ stage2RadScale_ST r := by
  unfold stage2RadScale_ST; linarith [Real.smoothTransition.nonneg (8 * (r - 1 / 2))]

lemma stage2RadMap_ST_norm (z : ℂ) : ‖stage2RadMap_ST z‖ = stage2RadScale_ST ‖z‖ * ‖z‖ := by
  unfold stage2RadMap_ST
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [stage2RadScale_ST_ge_one ‖z‖])]

lemma stage2RadMap_ST_contDiff : ContDiff ℝ ∞ stage2RadMap_ST := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < 1 / 2
  · have hev : stage2RadMap_ST =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => stage2RadMap_ST_eq_id hw.le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hsc : ContDiffAt ℝ ∞ (fun w : ℂ => stage2RadScale_ST ‖w‖) z :=
      (contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))).contDiffAt.comp
        z (contDiffAt_norm ℝ hzne)
    exact hsc.smul contDiffAt_id

lemma stage2RadMap_ST_injective : Function.Injective stage2RadMap_ST := by
  have hmono : StrictMono (fun r : ℝ => if r ≤ 0 then r else stage2RadScale_ST r * r) := by
    intro a b hab
    by_cases ha : a ≤ 0
    · by_cases hb : b ≤ 0
      · simp [ha, hb, hab]
      · push Not at hb
        simp only [ha, ↓reduceIte, not_le.mpr hb]
        have := stage2RadScale_ST_ge_one b; nlinarith
    · push Not at ha
      have hb : ¬ b ≤ 0 := by linarith
      simp only [not_le.mpr ha, hb, ↓reduceIte]
      have hsc_mono : stage2RadScale_ST a ≤ stage2RadScale_ST b := by
        unfold stage2RadScale_ST
        have := Real.smoothTransition.monotone (show 8 * (a - 1 / 2) ≤ 8 * (b - 1 / 2) by linarith)
        linarith
      nlinarith [stage2RadScale_ST_ge_one a]
  intro z₁ z₂ hEq
  have hnorm : stage2RadScale_ST ‖z₁‖ * ‖z₁‖ = stage2RadScale_ST ‖z₂‖ * ‖z₂‖ := by
    rw [← stage2RadMap_ST_norm z₁, ← stage2RadMap_ST_norm z₂, hEq]
  have hn_eq : ‖z₁‖ = ‖z₂‖ := by
    by_cases h1 : ‖z₁‖ = 0
    · rw [h1, mul_zero] at hnorm
      have h2 := stage2RadScale_ST_ge_one ‖z₂‖
      have : ‖z₂‖ = 0 := by nlinarith [norm_nonneg z₂]
      linarith
    · have h1p : 0 < ‖z₁‖ := lt_of_le_of_ne (norm_nonneg z₁) (Ne.symm h1)
      have h2p : 0 < ‖z₂‖ := by
        have := stage2RadScale_ST_ge_one ‖z₁‖
        have := stage2RadScale_ST_ge_one ‖z₂‖
        nlinarith [norm_nonneg z₂]
      exact hmono.injective (by simp [not_le.mpr h1p, not_le.mpr h2p, hnorm])
  have hsc_pos : 0 < stage2RadScale_ST ‖z₁‖ := by linarith [stage2RadScale_ST_ge_one ‖z₁‖]
  unfold stage2RadMap_ST at hEq
  rw [hn_eq] at hEq
  exact smul_right_injective ℂ (by linarith [stage2RadScale_ST_ge_one ‖z₂‖]) hEq

lemma stage2RadMap_ST_bijective_fderiv (z : ℂ) :
    Function.Bijective (fderiv ℝ stage2RadMap_ST z) := by
  by_cases hz : ‖z‖ < 1 / 2
  · have hev : stage2RadMap_ST =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => stage2RadMap_ST_eq_id hw.le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  · have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hsc_d : HasDerivAt stage2RadScale_ST
        ((1 / 3 : ℝ) * (deriv Real.smoothTransition (8 * (‖z‖ - 1 / 2)) * 8)) ‖z‖ := by
      have h1 : HasDerivAt (fun r : ℝ => (8 : ℝ) * (r - 1 / 2)) 8 ‖z‖ := by
        simpa using ((hasDerivAt_id ‖z‖).sub_const (1 / 2 : ℝ)).const_mul (8 : ℝ)
      have h2 := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero _).hasDerivAt.comp ‖z‖ h1
      have hadd := (hasDerivAt_const ‖z‖ (1 : ℝ)).fun_add (h2.const_mul (1 / 3 : ℝ))
      rw [zero_add] at hadd
      exact hadd
    set d_sc := (1 / 3 : ℝ) * (deriv Real.smoothTransition (8 * (‖z‖ - 1 / 2)) * 8)
    have hd_nn : 0 ≤ d_sc := mul_nonneg (by norm_num) (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num))
    have hsc_fd : HasFDerivAt (fun w : ℂ => stage2RadScale_ST ‖w‖)
        (d_sc • (‖z‖⁻¹ • innerSL ℝ z)) z :=
      hsc_d.comp_hasFDerivAt z (hasFDerivAt_norm_ST hzne)
    have hrm_fd : HasFDerivAt stage2RadMap_ST
        ((d_sc • (‖z‖⁻¹ • innerSL ℝ z)).smulRight z + stage2RadScale_ST ‖z‖ • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 := hsc_fd.smul (hasFDerivAt_id z)
      refine h1.congr_fderiv ?_
      ext w; simp [add_comm]
    have hinj : Function.Injective (fderiv ℝ stage2RadMap_ST z) := by
      rw [injective_iff_map_eq_zero, hrm_fd.fderiv]
      intro ξ hξ
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul] at hξ
      have hin := congrArg (fun v : ℂ => inner ℝ z v) hξ
      rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq] at hin
      have hcoeff_pos : 0 < d_sc * ‖z‖ + stage2RadScale_ST ‖z‖ := by
        nlinarith [stage2RadScale_ST_ge_one ‖z‖]
      have hfac : (d_sc * ‖z‖ + stage2RadScale_ST ‖z‖) * inner ℝ z ξ = 0 := by
        have hnz : ‖z‖ ≠ 0 := hzpos.ne'
        have : d_sc * (‖z‖⁻¹ * inner ℝ z ξ) * ‖z‖ ^ 2 = (d_sc * ‖z‖) * inner ℝ z ξ := by
          field_simp [hnz]
        linarith
      have horth : inner ℝ z ξ = 0 := (mul_eq_zero.mp hfac).resolve_left hcoeff_pos.ne'
      rw [horth, mul_zero, mul_zero, zero_smul, zero_add] at hξ
      exact (smul_eq_zero.mp hξ).resolve_left (by linarith [stage2RadScale_ST_ge_one ‖z‖])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth normal-fiber bridge `stage2NormBridge_ST side ori s_im r w`:
- equals `stage2NormalAdj_ST side ori s_im w` for `r ≥ 3/4`,
- equals `(w.re, s_out * w.im)` (unit scale, positive first coordinate!) for `r ≤ 1/2`,
where `s_out : Bool := (!((!side && !ori) != (side == s_im)))` (same determinant sign as `stage2NormalAdj_ST`). -/
def stage2OutImSign_ST (side ori s_im : Bool) : Bool :=
  !((!side && !ori) != (side == s_im))

def stage2NormDiag_ST (side ori s_im : Bool) (r : ℝ) (w : ℂ) : Euc2 :=
  let lam := Real.smoothTransition (8 * (r - 5 / 8))
  let s0 : ℝ := if !side && !ori then -1 else 1
  let s1 : ℝ := if side == s_im then -1 else 1
  WithLp.toLp 2
    ![s0 * ((1 - lam) + lam * (16 * Real.pi)) * w.re,
      s1 * ((1 - lam) * w.im + lam * (8 * Real.arcsin w.im))]

def stage2NormBridge_ST (side ori s_im : Bool) (r : ℝ) (w : ℂ) : Euc2 :=
  if !side && !ori then
    rotAngle2D (Real.pi * (1 - Real.smoothTransition (8 * (r - 1 / 2))))
      (stage2NormDiag_ST side ori s_im r w)
  else
    stage2NormDiag_ST side ori s_im r w

lemma stage2NormBridge_ST_zero (side ori s_im : Bool) (r : ℝ) :
    stage2NormBridge_ST side ori s_im r 0 = 0 := by
  have hdiag : stage2NormDiag_ST side ori s_im r 0 = 0 := by
    unfold stage2NormDiag_ST; ext i; fin_cases i <;> simp
  unfold stage2NormBridge_ST
  rw [hdiag]
  split_ifs
  · ext i; fin_cases i <;> simp [rotAngle2D]
  · rfl

lemma stage2NormBridge_ST_eq_adj (side ori s_im : Bool) {r : ℝ} (hr : 3 / 4 ≤ r) (w : ℂ) :
    stage2NormBridge_ST side ori s_im r w = stage2NormalAdj_ST side ori s_im w := by
  have hlam1 : Real.smoothTransition (8 * (r - 5 / 8)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hrot1 : Real.smoothTransition (8 * (r - 1 / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hdiag : stage2NormDiag_ST side ori s_im r w = stage2NormalAdj_ST side ori s_im w := by
    unfold stage2NormDiag_ST stage2NormalAdj_ST
    rw [hlam1]
    ext i; fin_cases i <;> simp
  unfold stage2NormBridge_ST
  rw [hrot1, sub_self, mul_zero, rotAngle2D_zero, hdiag]
  split_ifs <;> rfl

lemma stage2NormBridge_ST_eq_in (side ori s_im : Bool) {r : ℝ} (hr : r ≤ 1 / 2) (w : ℂ) :
    stage2NormBridge_ST side ori s_im r w =
      WithLp.toLp 2 ![w.re, (if stage2OutImSign_ST side ori s_im then (1 : ℝ) else -1) * w.im] := by
  have hlam0 : Real.smoothTransition (8 * (r - 5 / 8)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hrot0 : Real.smoothTransition (8 * (r - 1 / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hdiag : stage2NormDiag_ST side ori s_im r w =
      WithLp.toLp 2 ![(if !side && !ori then -(1 : ℝ) else 1) * w.re,
        (if side == s_im then -(1 : ℝ) else 1) * w.im] := by
    unfold stage2NormDiag_ST
    rw [hlam0]
    ext i; fin_cases i <;> simp
  unfold stage2NormBridge_ST stage2OutImSign_ST
  rw [hrot0, sub_zero, mul_one, hdiag]
  cases side <;> cases ori <;> cases s_im <;>
    (ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_pi, Real.sin_pi])

lemma stage2NormBridge_ST_contDiffOn (side ori s_im : Bool) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => stage2NormBridge_ST side ori s_im p.1 p.2)
      (Set.univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
  have hlam : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.smoothTransition (8 * (p.1 - 5 / 8))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  have harcsin : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => Real.arcsin p.2.im) (Set.univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
    intro p hp
    have hlt : |p.2.im| < 1 / 2 := (Complex.abs_im_le_norm p.2).trans_lt (mem_ball_zero_iff.mp hp.2)
    have h1 : p.2.im ≠ -1 := by linarith [(abs_lt.mp hlt).1]
    have h2 : p.2.im ≠ 1 := by linarith [(abs_lt.mp hlt).2]
    exact ((Real.contDiffAt_arcsin h1 h2).comp p him.contDiffAt).contDiffWithinAt
  have hdiag : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => stage2NormDiag_ST side ori s_im p.1 p.2)
      (Set.univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
    unfold stage2NormDiag_ST
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((contDiff_const.mul ((contDiff_const.sub hlam).add (hlam.mul contDiff_const))).mul hre).contDiffOn
    · exact contDiffOn_const.mul
        (((contDiff_const.sub hlam).mul him).contDiffOn.add (hlam.contDiffOn.mul (contDiffOn_const.mul harcsin)))
  by_cases hcond : (!side && !ori) = true
  · have hrot : ContDiff ℝ ∞ (fun q : ℝ × Euc2 => rotAngle2D q.1 q.2) := by
      unfold rotAngle2D
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((Real.contDiff_cos.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).sub
          ((Real.contDiff_sin.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
      · exact ((Real.contDiff_sin.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).add
          ((Real.contDiff_cos.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
    have hang : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.pi * (1 - Real.smoothTransition (8 * (p.1 - 1 / 2)))) :=
      contDiff_const.mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))))
    have heq : (fun p : ℝ × ℂ => stage2NormBridge_ST side ori s_im p.1 p.2) =
        (fun q : ℝ × Euc2 => rotAngle2D q.1 q.2) ∘
          (fun p : ℝ × ℂ => (Real.pi * (1 - Real.smoothTransition (8 * (p.1 - 1 / 2))),
            stage2NormDiag_ST side ori s_im p.1 p.2)) :=
      funext fun p => by simp [stage2NormBridge_ST, hcond]
    rw [heq]
    exact hrot.comp_contDiffOn (hang.contDiffOn.prodMk hdiag)
  · have heq : (fun p : ℝ × ℂ => stage2NormBridge_ST side ori s_im p.1 p.2) =
        fun p : ℝ × ℂ => stage2NormDiag_ST side ori s_im p.1 p.2 :=
      funext fun p => by simp [stage2NormBridge_ST, hcond]
    rw [heq]; exact hdiag

lemma stage2NormBridge_ST_norm_le_one (side ori s_im : Bool) (r : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 128) :
    ‖stage2NormBridge_ST side ori s_im r w‖ ≤ 1 := by
  have hre : |w.re| < 1 / 128 := (Complex.abs_re_le_norm w).trans_lt hw
  have him : |w.im| < 1 / 128 := (Complex.abs_im_le_norm w).trans_lt hw
  have hlam0 : 0 ≤ Real.smoothTransition (8 * (r - 5 / 8)) := Real.smoothTransition.nonneg _
  have hlam1 : Real.smoothTransition (8 * (r - 5 / 8)) ≤ 1 := Real.smoothTransition.le_one _
  have harc : |Real.arcsin w.im| ≤ 2 * |w.im| := by
    have hlt : |w.im| ≤ 1 / 2 := by linarith
    have hbd : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ‖deriv Real.arcsin t‖ ≤ 2 := fun t ht => by
      have hd : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
        Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
      rw [hd.deriv, one_div, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))]
      have hsq : 1 / 2 ≤ Real.sqrt (1 - t ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hdiff : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), DifferentiableAt ℝ Real.arcsin t := fun t ht =>
      (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Icc _ _)
      (show (0 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2) by norm_num)
      (show w.im ∈ Icc (-(1 / 2)) (1 / 2) from abs_le.mp hlt)
    simpa [Real.arcsin_zero, Real.norm_eq_abs] using hm
  have hdiag_le : ‖stage2NormDiag_ST side ori s_im r w‖ ≤ 1 := by
    have h0 : |stage2NormDiag_ST side ori s_im r w 0| ≤ 1 / 2 := by
      unfold stage2NormDiag_ST
      simp only [Matrix.cons_val_zero, abs_mul]
      have hs : |(if !side && !ori then -(1 : ℝ) else 1)| = 1 := by cases side <;> cases ori <;> simp
      rw [hs, one_mul, abs_of_nonneg (by nlinarith [Real.pi_pos])]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hfac : 1 - Real.smoothTransition (8 * (r - 5 / 8)) + Real.smoothTransition (8 * (r - 5 / 8)) * (16 * Real.pi) ≤ 64 := by
        nlinarith
      nlinarith [abs_nonneg w.re]
    have h1 : |stage2NormDiag_ST side ori s_im r w 1| ≤ 1 / 2 := by
      unfold stage2NormDiag_ST
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul]
      have hs : |(if side == s_im then -(1 : ℝ) else 1)| = 1 := by cases side <;> cases s_im <;> simp
      rw [hs, one_mul]
      have htri := abs_add_le ((1 - Real.smoothTransition (8 * (r - 5 / 8))) * w.im)
        (Real.smoothTransition (8 * (r - 5 / 8)) * (8 * Real.arcsin w.im))
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ 1 - Real.smoothTransition (8 * (r - 5 / 8)) by linarith),
        abs_of_nonneg hlam0, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
      nlinarith [abs_nonneg w.im]
    have hsq : ‖stage2NormDiag_ST side ori s_im r w‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand, ← sq_abs (stage2NormDiag_ST _ _ _ _ _ 0),
        ← sq_abs (stage2NormDiag_ST _ _ _ _ _ 1)]
      nlinarith [abs_nonneg (stage2NormDiag_ST side ori s_im r w 0),
        abs_nonneg (stage2NormDiag_ST side ori s_im r w 1)]
    nlinarith [norm_nonneg (stage2NormDiag_ST side ori s_im r w)]
  unfold stage2NormBridge_ST
  split_ifs
  · rw [norm_rotAngle2D]; exact hdiag_le
  · exact hdiag_le

lemma stage2NormBridge_ST_bijective_fderiv (side ori s_im : Bool) (r : ℝ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 2)) :
    Function.Bijective (fderiv ℝ (stage2NormBridge_ST side ori s_im r) w) := by
  have hlam0 : 0 ≤ Real.smoothTransition (8 * (r - 5 / 8)) := Real.smoothTransition.nonneg _
  have hlam1 : Real.smoothTransition (8 * (r - 5 / 8)) ≤ 1 := Real.smoothTransition.le_one _
  have him_lt : |w.im| < 1 / 2 := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.mp hw)
  set lam := Real.smoothTransition (8 * (r - 5 / 8))
  set s0 : ℝ := if !side && !ori then -1 else 1
  set s1 : ℝ := if side == s_im then -1 else 1
  set c0 : ℝ := s0 * ((1 - lam) + lam * (16 * Real.pi))
  set c1 : ℝ := s1 * ((1 - lam) + lam * (8 * (Real.sqrt (1 - w.im ^ 2))⁻¹))
  have hc0_ne : c0 ≠ 0 := by
    have hpos : 0 < (1 - lam) + lam * (16 * Real.pi) := by
      have h1 : 1 ≤ 16 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hs0 : s0 ≠ 0 := by dsimp [s0]; cases side <;> cases ori <;> norm_num
    exact mul_ne_zero hs0 hpos.ne'
  have hc1_ne : c1 ≠ 0 := by
    have hsq_pos : 0 < Real.sqrt (1 - w.im ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(abs_lt.mp him_lt).1, (abs_lt.mp him_lt).2])
    have hsq_le : Real.sqrt (1 - w.im ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg w.im])
    have hinv_ge : 1 ≤ (Real.sqrt (1 - w.im ^ 2))⁻¹ := one_le_inv₀ hsq_pos |>.mpr hsq_le
    have hpos : 0 < (1 - lam) + lam * (8 * (Real.sqrt (1 - w.im ^ 2))⁻¹) := by nlinarith
    have hs1 : s1 ≠ 0 := by dsimp [s1]; cases side <;> cases s_im <;> norm_num
    exact mul_ne_zero hs1 hpos.ne'
  have hdiag_fd : HasFDerivAt (stage2NormDiag_ST side ori s_im r)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => c0 • Complex.reCLM
          | ⟨1, _⟩ => c1 • Complex.imCLM)) w := by
    have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - w.im ^ 2)) w.im :=
      Real.hasDerivAt_arcsin (ne_of_gt (by linarith [(abs_lt.mp him_lt).1]))
        (ne_of_lt (by linarith [(abs_lt.mp him_lt).2]))
    have hpi : HasFDerivAt (fun z : ℂ =>
        ![s0 * ((1 - lam) + lam * (16 * Real.pi)) * z.re,
          s1 * ((1 - lam) * z.im + lam * (8 * Real.arcsin z.im))])
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => c0 • Complex.reCLM
          | ⟨1, _⟩ => c1 • Complex.imCLM) w := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact Complex.reCLM.hasFDerivAt.const_mul c0
      · have h1 := (Complex.imCLM.hasFDerivAt.const_mul (1 - lam)).add
          (((harc.comp_hasFDerivAt w Complex.imCLM.hasFDerivAt).const_mul 8).const_mul lam)
        have h2 := h1.const_mul s1
        change HasFDerivAt (fun z : ℂ => s1 * ((1 - lam) * z.im + lam * (8 * Real.arcsin z.im)))
          (c1 • Complex.imCLM) w
        refine h2.congr_fderiv ?_
        ext z; simp [c1, one_div]; ring
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp w hpi
  have hdiag_bij : Function.Bijective (fderiv ℝ (stage2NormDiag_ST side ori s_im r) w) := by
    rw [hdiag_fd.fderiv]
    have hinj : Function.Injective (fderiv ℝ (stage2NormDiag_ST side ori s_im r) w) := by
      rw [hdiag_fd.fderiv, injective_iff_map_eq_zero]
      intro z hz
      have h0 := congrArg (fun v : Euc2 => v 0) hz
      have h1 := congrArg (fun v : Euc2 => v 1) hz
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, PiLp.zero_apply] at h0 h1
      change c0 * z.re = 0 at h0
      change c1 * z.im = 0 at h1
      exact Complex.ext ((mul_eq_zero.mp h0).resolve_left hc0_ne) ((mul_eq_zero.mp h1).resolve_left hc1_ne)
    rw [← hdiag_fd.fderiv]
    have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ Euc2 := by
      rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  unfold stage2NormBridge_ST
  split_ifs
  · set α := Real.pi * (1 - Real.smoothTransition (8 * (r - 1 / 2)))
    let R_cle : Euc2 ≃L[ℝ] Euc2 :=
      { toFun := rotAngle2D α
        invFun := rotAngle2D (-α)
        left_inv := fun v => by rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
        right_inv := fun v => by rw [← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
        map_add' := fun u v => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        map_smul' := fun c u => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        continuous_toFun := by
          unfold rotAngle2D
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
              (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
          · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
              (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        continuous_invFun := by
          unfold rotAngle2D
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
              (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
          · exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
              (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) }
    have hcomp_eq : (fun z => rotAngle2D α (stage2NormDiag_ST side ori s_im r z)) =
        R_cle ∘ stage2NormDiag_ST side ori s_im r := rfl
    rw [hcomp_eq, fderiv_comp w R_cle.differentiableAt hdiag_fd.differentiableAt, R_cle.fderiv]
    exact R_cle.bijective.comp hdiag_bij
  · exact hdiag_bij

/-! ## Section 4 — Reusable `IntrinsicStageAtlas_ST` & Universal Stage-to-Stage Gluing -/

/-- Minimal chart atlas for an intrinsic OAI stage embedding `Ψ : C.ambientSurface × ℂ → M`
sufficient for `pullback_by_oai_framedSurface_ST` and arbitrary-depth stage chaining! -/
structure IntrinsicStageAtlas_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (scale : ℝ) (hs0 : 0 < scale) (hs2 : scale ≤ 1 / 2)
    (s_im : Bool) where
  Ψ : (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).ambientSurface × ℂ → M
  oriPos : Fin S.toThickened.genus → Bool
  δ_seam : Fin S.toThickened.genus → ℝ
  δ_seam_pos : ∀ j, 0 < δ_seam j
  δ_seam_lt : ∀ j, 1 / 2 < 1 - 2 * δ_seam j
  O_base : Set ℂ
  O_tor : Set twoTorus
  R_dom : ℝ
  R_dom_pos : 0 < R_dom
  open_O_base : IsOpen O_base
  open_O_tor : IsOpen O_tor
  puncturedDisk_sub_O_base :
    (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).puncturedDisk ⊆ O_base
  O_base_sub_chart :
    O_base ⊆ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).planeChartSource
  puncturedTorus_sub_O_tor : puncturedTorus ⊆ O_tor
  O_tor_sub_chart : O_tor ⊆ torusChartSource
  base_smooth :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase) ∘ oaiEuc4ToComplex_A9)
      (oaiEuc4ToComplex_A9 ⁻¹' (O_base ×ˢ ball 0 R_dom))
  base_bij :
    ∀ p ∈ O_base ×ˢ ball 0 R_dom,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase p)) ∘
          ((Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase) ∘ oaiEuc4ToComplex_A9))
          (oaiComplexToEuc4_A9 p))
  torus_smooth :
    ∀ j : Fin S.toThickened.genus,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ ∘ Prod.map ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' O_tor) ×ˢ ball 0 R_dom))
  torus_bij :
    ∀ (j : Fin S.toThickened.genus), ∀ p ∈ (torusParam ⁻¹' O_tor) ×ˢ ball 0 R_dom,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) (torusParam p.1), p.2)) ∘
          ((Ψ ∘ Prod.map ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
            (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          (oaiComplexToEuc4_A9 p))
  torus_away_from_seam_eq :
    ∀ (j : Fin S.toThickened.genus) (q : twoTorus),
      q ∈ O_tor → q ∉ diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)) → ∀ w ∈ ball (0 : ℂ) R_dom,
      Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) q, w) =
        S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 (oriPos j) q).1.1
          (torusBridgeSigned_A9 (oriPos j) q).2.1
          (WithLp.toLp 2 ![w.re, (if s_im then (1 : ℝ) else -1) * w.im]))
  zeroSection_torus_or_seam :
    ∀ (j : Fin S.toThickened.genus) (q : twoTorus),
      q ∈ puncturedTorus → q ∉ diskInTorus '' unitCircleSet →
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧ θφ ∉ torusPuncturedBdry ∧ ‖v‖ ≤ 1 ∧
        (v = 0 ∨ ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4) ∧
        Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) q, 0) =
          S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)
  injOn_zeroSection :
    InjOn Ψ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection

/-- Convert any `IntrinsicOAIStageEmbedding_A9` with unit-scale `N_in` into `IntrinsicStageAtlas_ST`. -/
def IntrinsicOAIStageEmbedding_A9.toAtlas_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {reflBase : Bool} {G_outer : ℂ → ℂ} {N_norm : ℝ → ℂ → Euc2} {s_im : Bool}
    (E : IntrinsicOAIStageEmbedding_A9 S scale hs0 hs2 reflBase G_outer N_norm
      (fun w => WithLp.toLp 2 ![w.re, (if s_im then (1 : ℝ) else -1) * w.im])) :
    IntrinsicStageAtlas_ST S scale hs0 hs2 s_im where
  Ψ := E.Ψ
  oriPos := E.oriPos
  δ_seam := E.δ_seam
  δ_seam_pos := E.δ_seam_pos
  δ_seam_lt := E.δ_seam_lt
  O_base := E.O_base
  O_tor := E.O_tor
  R_dom := E.R_dom
  R_dom_pos := E.R_dom_pos
  open_O_base := E.open_O_base
  open_O_tor := E.open_O_tor
  puncturedDisk_sub_O_base := E.puncturedDisk_sub_O_base
  O_base_sub_chart := E.O_base_sub_chart
  puncturedTorus_sub_O_tor := E.puncturedTorus_sub_O_tor
  O_tor_sub_chart := E.O_tor_sub_chart
  base_smooth := E.base_smooth
  base_bij := E.base_bij
  torus_smooth := E.torus_smooth
  torus_bij := E.torus_bij
  torus_away_from_seam_eq := E.torus_away_from_seam_eq
  zeroSection_torus_or_seam := E.zeroSection_torus_or_seam
  injOn_zeroSection := E.injOn_zeroSection

/-- Local continuous linear equivalence `Euc2 × Euc2 ≃L[ℝ] Euc4` matching `euc2ProdToEuc4` / `euc4ToEuc2Prod`. -/
def euc2ProdToEuc4CLE_ST : (Euc2 × Euc2) ≃L[ℝ] Euc4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := euc2ProdToEuc4
      invFun := euc4ToEuc2Prod
      left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
      right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4] }

/-- Open domain of `E.Ψ` in `C.ambientSurface × ℂ`. -/
def IntrinsicStageAtlas_ST.openDomain
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im) :
    Set ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).ambientSurface × ℂ) :=
  ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).planeInclusion '' E.O_base ∪
    ⋃ j : Fin S.toThickened.genus,
      (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
        (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) '' E.O_tor) ×ˢ
    ball 0 E.R_dom

lemma IntrinsicStageAtlas_ST.isOpen_openDomain
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im) :
    IsOpen E.openDomain := by
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  refine (IsOpen.union ?_ ?_).prod isOpen_ball
  · exact (C.diffeoOn_planeInclusion.mono E.O_base_sub_chart).image E.open_O_base
  · exact isOpen_iUnion fun j =>
      ((C.diffeoOn_torusInclusion (show oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j ∈ C.sites from ⟨j, rfl⟩)).mono
        E.O_tor_sub_chart).image E.open_O_tor

lemma IntrinsicStageAtlas_ST.zeroSection_sub_openDomain
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im) :
    (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection ⊆ E.openDomain := by
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  rintro ⟨a, w⟩ ⟨ha, rfl⟩
  refine ⟨?_, mem_ball_self E.R_dom_pos⟩
  rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
  · exact Or.inl ⟨z, E.puncturedDisk_sub_O_base hz, rfl⟩
  · rcases hp with ⟨j, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j, q, E.puncturedTorus_sub_O_tor hq, rfl⟩)

/-- Every point `x ∈ E.openDomain` admits an open neighborhood on which `E.Ψ` is continuous and injective. -/
lemma IntrinsicStageAtlas_ST.local_cont_and_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im)
    {x : (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).ambientSurface × ℂ}
    (hx : x ∈ E.openDomain) :
    ContinuousAt E.Ψ x ∧ ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn E.Ψ V := by
  classical
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  rcases hx with ⟨⟨z, hzO, hzEq⟩ | htor, hwB⟩
  · let p₀ : complexTwoSpace := (z, x.2)
    have hp₀_eq : C.thickenedBase p₀ = x := Prod.ext hzEq rfl
    have hld_tb : LocalDiffeoAt C.thickenedBase p₀ :=
      ((C.diffeoOn_planeInclusion.localDiffeoAt z (E.O_base_sub_chart hzO)).prodMap (LocalDiffeoAt.id _))
    obtain ⟨g_loc, hg_inv⟩ := hld_tb.inverseGerms
    have hg_ld : LocalDiffeoAt g_loc x := hp₀_eq ▸ hg_inv.flip.localDiffeoAt
    have hg_x : g_loc x = p₀ := by rw [← hp₀_eq]; exact hg_inv.toLeftInverseGerm.leftInverse_apply
    have hright : ∀ᶠ q in 𝓝 x, C.thickenedBase (g_loc q) = q := hp₀_eq ▸ hg_inv.rightInverseNear
    have hpre_open : IsOpen (oaiEuc4ToComplex_A9 ⁻¹' (E.O_base ×ˢ ball 0 E.R_dom)) :=
      oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E.open_O_base.prod isOpen_ball)
    have hq₀_mem : oaiComplexToEuc4_A9 p₀ ∈ oaiEuc4ToComplex_A9 ⁻¹' (E.O_base ×ˢ ball 0 E.R_dom) := by
      simpa [p₀] using And.intro hzO hwB
    obtain ⟨W_e, _, hWe_open, hq₀_We, _, hWe_inj, _, _, _, _⟩ :=
      exists_open_diffeo_of_compact_injOn hpre_open isCompact_singleton (singleton_subset_iff.mpr hq₀_mem)
        E.base_smooth (fun q hq => by
          have h1 := E.base_bij (oaiEuc4ToComplex_A9 q) hq
          simpa using h1)
        (injOn_singleton _ _)
    have hcont_tb : ContinuousAt (E.Ψ ∘ C.thickenedBase) p₀ := by
      have hcd := E.base_smooth.contMDiffAt (hpre_open.mem_nhds hq₀_mem)
      have hc := hcd.continuousAt.comp oaiComplexToEuc4_A9.continuous.continuousAt
      refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
      change E.Ψ (C.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 q))) = E.Ψ (C.thickenedBase q)
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have hcont_x : ContinuousAt E.Ψ x := by
      have h1 : ContinuousAt ((E.Ψ ∘ C.thickenedBase) ∘ g_loc) x :=
        (hg_x.symm ▸ hcont_tb).comp hg_ld.smoothAt.continuousAt
      exact h1.congr (hright.mono fun q hq => by simp [hq])
    obtain ⟨V₁, hV₁_sub, hV₁_open, hx_V₁⟩ := mem_nhds_iff.mp hright
    have hg_cont_at : ContinuousAt (oaiComplexToEuc4_A9 ∘ g_loc) x :=
      oaiComplexToEuc4_A9.continuous.continuousAt.comp hg_ld.smoothAt.continuousAt
    obtain ⟨V₃, hV₃_sub, hV₃_open, hx_V₃⟩ :=
      mem_nhds_iff.mp (hg_cont_at.eventually (hWe_open.mem_nhds (by simpa [hg_x] using singleton_subset_iff.mp hq₀_We)))
    refine ⟨hcont_x, V₁ ∩ V₃, hV₁_open.inter hV₃_open, ⟨hx_V₁, hx_V₃⟩, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hg_eq : g_loc q₁ = g_loc q₂ := by
      refine oaiComplexToEuc4_A9.injective (hWe_inj (hV₃_sub hq₁.2) (hV₃_sub hq₂.2) ?_)
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        hV₁_sub hq₁.1, hV₁_sub hq₂.1, hEq]
    rw [← hV₁_sub hq₁.1, ← hV₁_sub hq₂.1, hg_eq]
  · rcases mem_iUnion.mp htor with ⟨j, q_t, hqO, hqEq⟩
    let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
    obtain ⟨t₁, _, ht₁⟩ := circleParam_Ico 0 q_t.1
    obtain ⟨t₂, _, ht₂⟩ := circleParam_Ico 0 q_t.2
    let u_t : ℂ := ⟨t₁, t₂⟩
    have hu_t : torusParam u_t = q_t := Prod.ext ht₁ ht₂
    let p₀ : complexTwoSpace := (u_t, x.2)
    let Tmap : complexTwoSpace → C.ambientSurface × ℂ :=
      Prod.map (C.torusInclusion p_j ∘ torusParam) id
    have hp₀_eq : Tmap p₀ = x := Prod.ext (by change C.torusInclusion p_j (torusParam u_t) = x.1; rw [hu_t, hqEq]) rfl
    have hld_T : LocalDiffeoAt Tmap p₀ :=
      ((localDiffeoAt_torusParam u_t).join
        ((C.diffeoOn_torusInclusion (show p_j ∈ C.sites from ⟨j, rfl⟩)).localDiffeoAt _
          (hu_t.symm ▸ E.O_tor_sub_chart hqO))).prodMap (LocalDiffeoAt.id _)
    obtain ⟨g_loc, hg_inv⟩ := hld_T.inverseGerms
    have hg_ld : LocalDiffeoAt g_loc x := hp₀_eq ▸ hg_inv.flip.localDiffeoAt
    have hg_x : g_loc x = p₀ := by rw [← hp₀_eq]; exact hg_inv.toLeftInverseGerm.leftInverse_apply
    have hright : ∀ᶠ q in 𝓝 x, Tmap (g_loc q) = q := hp₀_eq ▸ hg_inv.rightInverseNear
    have hpre_open : IsOpen (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E.O_tor) ×ˢ ball 0 E.R_dom)) :=
      oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((continuous_torusParam.isOpen_preimage _ E.open_O_tor).prod isOpen_ball)
    have hq₀_mem : oaiComplexToEuc4_A9 p₀ ∈ oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E.O_tor) ×ˢ ball 0 E.R_dom) := by
      simpa [p₀, hu_t] using And.intro hqO hwB
    obtain ⟨W_e, _, hWe_open, hq₀_We, _, hWe_inj, _, _, _, _⟩ :=
      exists_open_diffeo_of_compact_injOn hpre_open isCompact_singleton (singleton_subset_iff.mpr hq₀_mem)
        (E.torus_smooth j) (fun q hq => by
          have h1 := E.torus_bij j (oaiEuc4ToComplex_A9 q) hq
          simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
          exact h1)
        (injOn_singleton _ _)
    have hcont_T : ContinuousAt (E.Ψ ∘ Tmap) p₀ := by
      have hcd := (E.torus_smooth j).contMDiffAt (hpre_open.mem_nhds hq₀_mem)
      have hc := hcd.continuousAt.comp oaiComplexToEuc4_A9.continuous.continuousAt
      refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
      change E.Ψ (Tmap (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 q))) = E.Ψ (Tmap q)
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have hcont_x : ContinuousAt E.Ψ x := by
      have h1 : ContinuousAt ((E.Ψ ∘ Tmap) ∘ g_loc) x :=
        (hg_x.symm ▸ hcont_T).comp hg_ld.smoothAt.continuousAt
      exact h1.congr (hright.mono fun q hq => by simp [hq])
    obtain ⟨V₁, hV₁_sub, hV₁_open, hx_V₁⟩ := mem_nhds_iff.mp hright
    have hg_cont_at : ContinuousAt (oaiComplexToEuc4_A9 ∘ g_loc) x :=
      oaiComplexToEuc4_A9.continuous.continuousAt.comp hg_ld.smoothAt.continuousAt
    obtain ⟨V₃, hV₃_sub, hV₃_open, hx_V₃⟩ :=
      mem_nhds_iff.mp (hg_cont_at.eventually (hWe_open.mem_nhds (by simpa [hg_x] using singleton_subset_iff.mp hq₀_We)))
    refine ⟨hcont_x, V₁ ∩ V₃, hV₁_open.inter hV₃_open, ⟨hx_V₁, hx_V₃⟩, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hg_eq : g_loc q₁ = g_loc q₂ := by
      refine oaiComplexToEuc4_A9.injective (hWe_inj (hV₃_sub hq₁.2) (hV₃_sub hq₂.2) ?_)
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change E.Ψ (Tmap (g_loc q₁)) = E.Ψ (Tmap (g_loc q₂))
      rw [hV₁_sub hq₁.1, hV₁_sub hq₂.1, hEq]
    rw [← hV₁_sub hq₁.1, ← hV₁_sub hq₂.1, hg_eq]

/-- Compactness upgrade: any `IntrinsicStageAtlas_ST` is globally injective on a thickened
neighborhood `C.surface ×ˢ closedBall 0 R_inj` of `C.zeroSection`. -/
lemma IntrinsicStageAtlas_ST.exists_injOn_thickened_surface_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im) :
    ∃ R_inj : ℝ, 0 < R_inj ∧ R_inj < E.R_dom ∧
      InjOn E.Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).surface ×ˢ
        closedBall (0 : ℂ) R_inj) := by
  classical
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  let R₀ : ℝ := E.R_dom / 2
  have hR₀_pos : 0 < R₀ := half_pos E.R_dom_pos
  have hR₀_lt : R₀ < E.R_dom := half_lt_self E.R_dom_pos
  have hsurf_cpt : IsCompact C.surface := by
    have heq : C.surface = Prod.fst '' C.zeroSection := by
      ext a; constructor
      · intro ha; exact ⟨(a, 0), ⟨ha, rfl⟩, rfl⟩
      · rintro ⟨⟨a, w⟩, ⟨ha, _⟩, rfl⟩; exact ha
    rw [heq]; exact C.isCompact_zeroSection.image continuous_fst
  have hK₀_sub : C.surface ×ˢ closedBall (0 : ℂ) R₀ ⊆ E.openDomain := by
    rintro ⟨a, w⟩ ⟨ha, hw⟩
    have h0 := E.zeroSection_sub_openDomain (show (a, (0 : ℂ)) ∈ C.zeroSection from ⟨ha, rfl⟩)
    exact ⟨h0.1, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hR₀_lt)⟩
  have hK₀_cpt : IsCompact ((C.surface ×ˢ closedBall (0 : ℂ) R₀) ×ˢ (C.surface ×ˢ closedBall (0 : ℂ) R₀)) :=
    (hsurf_cpt.prod (isCompact_closedBall 0 R₀)).prod (hsurf_cpt.prod (isCompact_closedBall 0 R₀))
  have hcont_dom : ContinuousOn E.Ψ E.openDomain :=
    fun x hx => (E.local_cont_and_inj hx).1.continuousWithinAt
  have hloc : ∀ x : C.zeroSection, ∃ V, IsOpen V ∧ x.1 ∈ V ∧ InjOn E.Ψ V :=
    fun x => (E.local_cont_and_inj (E.zeroSection_sub_openDomain x.2)).2
  choose V_x hVx_open hVx_mem hVx_inj using hloc
  let W_diag : Set ((C.ambientSurface × ℂ) × (C.ambientSurface × ℂ)) :=
    ⋃ x : C.zeroSection, V_x x ×ˢ V_x x
  have hWdiag_open : IsOpen W_diag := isOpen_iUnion fun x => (hVx_open x).prod (hVx_open x)
  let K_prod := (C.surface ×ˢ closedBall (0 : ℂ) R₀) ×ˢ (C.surface ×ˢ closedBall (0 : ℂ) R₀)
  let F_bad := {pq ∈ K_prod | pq ∉ W_diag ∧ E.Ψ pq.1 = E.Ψ pq.2}
  have hFbad_cpt : IsCompact F_bad := by
    let D := K_prod \ W_diag
    have h1 : IsCompact D := hK₀_cpt.diff hWdiag_open
    have hcont1 : ContinuousOn (fun pq : (C.ambientSurface × ℂ) × (C.ambientSurface × ℂ) => E.Ψ pq.1) D :=
      hcont_dom.comp continuous_fst.continuousOn (fun pq hpq => hK₀_sub hpq.1.1)
    have hcont2 : ContinuousOn (fun pq : (C.ambientSurface × ℂ) × (C.ambientSurface × ℂ) => E.Ψ pq.2) D :=
      hcont_dom.comp continuous_snd.continuousOn (fun pq hpq => hK₀_sub hpq.1.2)
    have hcl_sub : IsClosed {pq : ↥D | E.Ψ pq.1.1 = E.Ψ pq.1.2} :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hcont1)
        (continuousOn_iff_continuous_domRestrict.mp hcont2)
    have hcomp : IsCompact ((Subtype.val : ↥D → _) '' {pq : ↥D | E.Ψ pq.1.1 = E.Ψ pq.1.2}) :=
      ((isCompact_iff_isCompact_univ.mp h1).of_isClosed_subset hcl_sub (subset_univ _)).image continuous_subtype_val
    have heq : ((Subtype.val : ↥D → _) '' {pq : ↥D | E.Ψ pq.1.1 = E.Ψ pq.1.2}) = F_bad := by
      ext pq; constructor
      · rintro ⟨⟨pq, hmem⟩, hEq, rfl⟩; exact ⟨hmem.1, hmem.2, hEq⟩
      · rintro ⟨hk, hnw, hEq⟩; exact ⟨⟨pq, hk, hnw⟩, hEq, rfl⟩
    rwa [heq] at hcomp
  by_cases hne : F_bad.Nonempty
  · let rad : (C.ambientSurface × ℂ) × (C.ambientSurface × ℂ) → ℝ := fun pq => max ‖pq.1.2‖ ‖pq.2.2‖
    have hrad_cont : Continuous rad :=
      (continuous_norm.comp (continuous_snd.comp continuous_fst)).max
        (continuous_norm.comp (continuous_snd.comp continuous_snd))
    obtain ⟨pq₀, hpq₀_mem, hpq₀_min⟩ := hFbad_cpt.exists_isMinOn hne hrad_cont.continuousOn
    have hm_pos : 0 < rad pq₀ := by
      by_contra hle; push Not at hle
      have h1 : ‖pq₀.1.2‖ = 0 := le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _)
      have h2 : ‖pq₀.2.2‖ = 0 := le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _)
      have hz1 : pq₀.1 ∈ C.zeroSection := ⟨hpq₀_mem.1.1.1, norm_eq_zero.mp h1⟩
      have hz2 : pq₀.2 ∈ C.zeroSection := ⟨hpq₀_mem.1.2.1, norm_eq_zero.mp h2⟩
      have heq : pq₀.1 = pq₀.2 := E.injOn_zeroSection hz1 hz2 hpq₀_mem.2.2
      exact hpq₀_mem.2.1 (mem_iUnion.mpr ⟨⟨pq₀.1, hz1⟩, hVx_mem ⟨pq₀.1, hz1⟩, heq ▸ hVx_mem ⟨pq₀.1, hz1⟩⟩)
    let R_inj : ℝ := min R₀ (rad pq₀ / 2)
    refine ⟨R_inj, lt_min hR₀_pos (half_pos hm_pos), (min_le_left _ _).trans_lt hR₀_lt, fun p hp q hq hEq => ?_⟩
    by_cases hdiag : (p, q) ∈ W_diag
    · rcases mem_iUnion.mp hdiag with ⟨x, hpx, hqx⟩
      exact hVx_inj x hpx hqx hEq
    · have hbad : (p, q) ∈ F_bad :=
        ⟨⟨⟨hp.1, closedBall_subset_closedBall (min_le_left _ _) hp.2⟩,
          ⟨hq.1, closedBall_subset_closedBall (min_le_left _ _) hq.2⟩⟩, hdiag, hEq⟩
      have hge : rad pq₀ ≤ rad (p, q) := hpq₀_min hbad
      have hle : rad (p, q) ≤ R_inj := max_le (mem_closedBall_zero_iff.mp hp.2) (mem_closedBall_zero_iff.mp hq.2)
      linarith [min_le_right R₀ (rad pq₀ / 2)]
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨R₀, hR₀_pos, hR₀_lt, fun p hp q hq hEq => ?_⟩
    by_cases hdiag : (p, q) ∈ W_diag
    · rcases mem_iUnion.mp hdiag with ⟨x, hpx, hqx⟩
      exact hVx_inj x hpx hqx hEq
    · have hbad : (p, q) ∈ F_bad := ⟨⟨hp, hq⟩, hdiag, hEq⟩
      rw [hne] at hbad; exact hbad.elim

/-- Chart-cancellation bridge for `IntrinsicStageAtlas_ST` (exact analogue of
`pullback_by_oai_framedSurface_A9`, without requiring `outer_base_eq`). -/
theorem pullback_by_oai_framedSurface_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im)
    (r : FramedSurface)
    (hSites : r.sites = oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2) :
    ∃ (W_r : Set complexTwoSpace) (Φ : complexTwoSpace → M),
      IsOpen W_r ∧
      r.image ⊆ W_r ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ oaiEuc4ToComplex_A9) (oaiEuc4ToComplex_A9 ⁻¹' W_r) ∧
      (∀ y ∈ W_r, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 y))) ∧
      InjOn Φ r.image ∧
      (∀ x ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection,
        Φ (r.chart (hSites.symm ▸ x)) = E.Ψ x) ∧
      (Φ '' r.image = E.Ψ '' (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection) ∧
      (Φ ∘ r.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
        E.Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase) ∧
      (∀ (j : Fin S.toThickened.genus) (f : TorusFactor),
        let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
        let o : r.Outlet := (⟨p_j, hSites.symm ▸ ⟨j, rfl⟩⟩, f)
        Φ ∘ (r.outgoingBoundary o).chart =ᶠ[𝓝ˢ attachingCircle]
          E.Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).outletChart p_j f (r.twists p_j f)) := by
  classical
  cases r with
  | mk sites chart diffeoOn boundaryFraming twists smoothTwists outletFraming =>
  dsimp only at hSites
  subst hSites
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  obtain ⟨e_r, hzero_src, he_dif, he_eq⟩ := diffeoOn.extends_to_partialHomeomorph C.isCompact_zeroSection
  let W_r : Set complexTwoSpace := e_r.target ∩ e_r.symm ⁻¹' E.openDomain
  let Φ : complexTwoSpace → M := E.Ψ ∘ e_r.symm
  have hWr_open : IsOpen W_r :=
    e_r.symm.continuousOn.isOpen_inter_preimage e_r.open_target E.isOpen_openDomain
  have himg_sub : chart '' C.zeroSection ⊆ W_r := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_src : x ∈ e_r.source := hzero_src hx
    have he_x : e_r x = chart x := congrFun he_eq x
    refine ⟨he_x ▸ e_r.map_source hx_src, ?_⟩
    rw [mem_preimage, ← he_x, e_r.left_inv hx_src]
    exact E.zeroSection_sub_openDomain hx
  have hreg : ∀ y ∈ W_r,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 y)) := by
    intro y ⟨hy_tgt, hy_dom⟩
    have hxy_src : e_r.symm y ∈ e_r.source := e_r.map_target hy_tgt
    have hxy_eq : e_r (e_r.symm y) = y := e_r.right_inv hy_tgt
    rcases hy_dom with ⟨⟨z, hzO, hzEq⟩ | htor, hwB⟩
    · let p₀ : complexTwoSpace := (z, (e_r.symm y).2)
      have hp₀_eq : C.thickenedBase p₀ = e_r.symm y := Prod.ext hzEq rfl
      have hld_tb : LocalDiffeoAt C.thickenedBase p₀ :=
        ((C.diffeoOn_planeInclusion.localDiffeoAt z (E.O_base_sub_chart hzO)).prodMap (LocalDiffeoAt.id _))
      have hld_comp : LocalDiffeoAt (chart ∘ C.thickenedBase) p₀ := by
        have h1 : LocalDiffeoAt (⇑e_r) (C.thickenedBase p₀) := he_dif.localDiffeoAt _ (hp₀_eq ▸ hxy_src)
        rw [he_eq] at h1
        exact hld_tb.join h1
      obtain ⟨g_loc, hg_inv⟩ := hld_comp.inverseGerms
      have hval_y : (chart ∘ C.thickenedBase) p₀ = y := by
        change chart (C.thickenedBase p₀) = y
        rw [hp₀_eq, ← congrFun he_eq (e_r.symm y), hxy_eq]
      have hg_ld : LocalDiffeoAt g_loc y := hval_y ▸ hg_inv.flip.localDiffeoAt
      have hg_y : g_loc y = p₀ := by rw [← hval_y]; exact hg_inv.toLeftInverseGerm.leftInverse_apply
      have hev_Φ : Φ =ᶠ[𝓝 y] (E.Ψ ∘ C.thickenedBase) ∘ g_loc := by
        have hopen_src : e_r.source ∈ 𝓝 (C.thickenedBase p₀) := e_r.open_source.mem_nhds (hp₀_eq ▸ hxy_src)
        have h1 : ∀ᶠ q in 𝓝 y, C.thickenedBase (g_loc q) ∈ e_r.source := by
          have hc : ContinuousAt (C.thickenedBase ∘ g_loc) y :=
            (hg_y.symm ▸ hld_tb.smoothAt.continuousAt).comp hg_ld.smoothAt.continuousAt
          exact hc.eventually (by rw [Function.comp_apply, hg_y]; exact hopen_src)
        have h2 : ∀ᶠ q in 𝓝 y, (chart ∘ C.thickenedBase) (g_loc q) = q :=
          hval_y ▸ hg_inv.rightInverseNear
        filter_upwards [h1, h2] with q hq1 hq2
        have h3 : e_r (C.thickenedBase (g_loc q)) = q := (congrFun he_eq _).trans hq2
        change E.Ψ (e_r.symm q) = E.Ψ (C.thickenedBase (g_loc q))
        conv_lhs => rw [← h3]
        rw [e_r.left_inv hq1]
      have hp₀_mem : p₀ ∈ E.O_base ×ˢ ball 0 E.R_dom := ⟨hzO, hwB⟩
      have hcd_base : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          ((E.Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (g_loc y)) := by
        rw [hg_y]
        exact E.base_smooth.contMDiffAt
          ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E.open_O_base.prod isOpen_ball)).mem_nhds
            (by simpa using hp₀_mem))
      have hbij_base : Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((E.Ψ ∘ C.thickenedBase) (g_loc y)) ∘
            ((E.Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (g_loc y))) := by
        rw [hg_y]; exact E.base_bij p₀ hp₀_mem
      have hres := contMDiffAt_euc4_of_complexTwoSpace_A9 hcd_base hbij_base hg_ld
      have hev_euc : (Φ ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)] (((E.Ψ ∘ C.thickenedBase) ∘ g_loc) ∘ oaiEuc4ToComplex_A9) := by
        have hc : ContinuousAt (⇑oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) := oaiEuc4ToComplex_A9.continuous.continuousAt
        have hev_y : ∀ᶠ p in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)),
            Φ p = ((E.Ψ ∘ C.thickenedBase) ∘ g_loc) p := by
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev_Φ
        exact hc.eventually hev_y
      have hΦy_eq : Φ y = ((E.Ψ ∘ C.thickenedBase) ∘ g_loc) y := hev_Φ.self_of_nhds
      refine ⟨hres.1.congr_of_eventuallyEq hev_euc, ?_⟩
      have hev_c : (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)]
          (chartAt Euc4 (((E.Ψ ∘ C.thickenedBase) ∘ g_loc) y) ∘ (((E.Ψ ∘ C.thickenedBase) ∘ g_loc) ∘ oaiEuc4ToComplex_A9)) := by
        rw [hΦy_eq]
        exact hev_euc.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]; exact hres.2
    · rcases mem_iUnion.mp htor with ⟨j, q_t, hqO, hqEq⟩
      let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
      obtain ⟨t₁, _, ht₁⟩ := circleParam_Ico 0 q_t.1
      obtain ⟨t₂, _, ht₂⟩ := circleParam_Ico 0 q_t.2
      let u_t : ℂ := ⟨t₁, t₂⟩
      have hu_t : torusParam u_t = q_t := Prod.ext ht₁ ht₂
      let p₀ : complexTwoSpace := (u_t, (e_r.symm y).2)
      let Tmap : complexTwoSpace → C.ambientSurface × ℂ :=
        Prod.map (C.torusInclusion p_j ∘ torusParam) id
      have hp₀_eq : Tmap p₀ = e_r.symm y :=
        Prod.ext (by change C.torusInclusion p_j (torusParam u_t) = (e_r.symm y).1; rw [hu_t, hqEq]) rfl
      have hld_T : LocalDiffeoAt Tmap p₀ :=
        ((localDiffeoAt_torusParam u_t).join
          ((C.diffeoOn_torusInclusion (show p_j ∈ C.sites from ⟨j, rfl⟩)).localDiffeoAt _
            (hu_t.symm ▸ E.O_tor_sub_chart hqO))).prodMap (LocalDiffeoAt.id _)
      have hld_comp : LocalDiffeoAt (chart ∘ Tmap) p₀ := by
        have h1 : LocalDiffeoAt (⇑e_r) (Tmap p₀) := he_dif.localDiffeoAt _ (hp₀_eq ▸ hxy_src)
        rw [he_eq] at h1
        exact hld_T.join h1
      obtain ⟨g_loc, hg_inv⟩ := hld_comp.inverseGerms
      have hval_y : (chart ∘ Tmap) p₀ = y := by
        change chart (Tmap p₀) = y
        rw [hp₀_eq, ← congrFun he_eq (e_r.symm y), hxy_eq]
      have hg_ld : LocalDiffeoAt g_loc y := hval_y ▸ hg_inv.flip.localDiffeoAt
      have hg_y : g_loc y = p₀ := by rw [← hval_y]; exact hg_inv.toLeftInverseGerm.leftInverse_apply
      have hev_Φ : Φ =ᶠ[𝓝 y] (E.Ψ ∘ Tmap) ∘ g_loc := by
        have hopen_src : e_r.source ∈ 𝓝 (Tmap p₀) := e_r.open_source.mem_nhds (hp₀_eq ▸ hxy_src)
        have h1 : ∀ᶠ q in 𝓝 y, Tmap (g_loc q) ∈ e_r.source := by
          have hc : ContinuousAt (Tmap ∘ g_loc) y :=
            (hg_y.symm ▸ hld_T.smoothAt.continuousAt).comp hg_ld.smoothAt.continuousAt
          exact hc.eventually (by rw [Function.comp_apply, hg_y]; exact hopen_src)
        have h2 : ∀ᶠ q in 𝓝 y, (chart ∘ Tmap) (g_loc q) = q :=
          hval_y ▸ hg_inv.rightInverseNear
        filter_upwards [h1, h2] with q hq1 hq2
        have h3 : e_r (Tmap (g_loc q)) = q := (congrFun he_eq _).trans hq2
        change E.Ψ (e_r.symm q) = E.Ψ (Tmap (g_loc q))
        conv_lhs => rw [← h3]
        rw [e_r.left_inv hq1]
      have hp₀_mem : p₀ ∈ (torusParam ⁻¹' E.O_tor) ×ˢ ball 0 E.R_dom := ⟨by simp [p₀, hu_t, hqO], hwB⟩
      have hcd_tor : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (g_loc y)) := by
        rw [hg_y]
        exact (E.torus_smooth j).contMDiffAt
          ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
            ((continuous_torusParam.isOpen_preimage _ E.open_O_tor).prod isOpen_ball)).mem_nhds
            (by simpa using hp₀_mem))
      have hbij_tor : Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((E.Ψ ∘ Tmap) (g_loc y)) ∘
            ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (g_loc y))) := by
        rw [hg_y]; exact E.torus_bij j p₀ hp₀_mem
      have hres := contMDiffAt_euc4_of_complexTwoSpace_A9 hcd_tor hbij_tor hg_ld
      have hev_euc : (Φ ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)] (((E.Ψ ∘ Tmap) ∘ g_loc) ∘ oaiEuc4ToComplex_A9) := by
        have hc : ContinuousAt (⇑oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) := oaiEuc4ToComplex_A9.continuous.continuousAt
        have hev_y : ∀ᶠ p in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)),
            Φ p = ((E.Ψ ∘ Tmap) ∘ g_loc) p := by
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev_Φ
        exact hc.eventually hev_y
      have hΦy_eq : Φ y = ((E.Ψ ∘ Tmap) ∘ g_loc) y := hev_Φ.self_of_nhds
      refine ⟨hres.1.congr_of_eventuallyEq hev_euc, ?_⟩
      have hev_c : (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)]
          (chartAt Euc4 (((E.Ψ ∘ Tmap) ∘ g_loc) y) ∘ (((E.Ψ ∘ Tmap) ∘ g_loc) ∘ oaiEuc4ToComplex_A9)) := by
        rw [hΦy_eq]
        exact hev_euc.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]; exact hres.2
  have hΦ_chart : ∀ x ∈ e_r.source, Φ (chart x) = E.Ψ x := fun x hx => by
    change E.Ψ (e_r.symm (chart x)) = E.Ψ x
    rw [← congrFun he_eq x, e_r.left_inv hx]
  refine ⟨W_r, Φ, hWr_open, ?_, ?_, fun y hy => (hreg y hy).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FramedSurface.image_eq]; exact himg_sub
  · intro q hq
    have hy : oaiEuc4ToComplex_A9 q ∈ W_r := hq
    have h := (hreg (oaiEuc4ToComplex_A9 q) hy).1
    simpa using h.contMDiffWithinAt
  · rw [FramedSurface.image_eq]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
    rw [hΦ_chart x₁ (hzero_src hx₁), hΦ_chart x₂ (hzero_src hx₂)] at hEq
    rw [E.injOn_zeroSection hx₁ hx₂ hEq]
  · intro x hx; exact hΦ_chart x (hzero_src hx)
  · rw [FramedSurface.image_eq]
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hΦ_chart x (hzero_src hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨chart x, ⟨x, hx, rfl⟩, hΦ_chart x (hzero_src hx)⟩
  · have hcont : ContinuousOn C.thickenedBase (C.planeChartSource ×ˢ univ) :=
      (C.diffeoOn_planeInclusion.cont).prodMap continuousOn_id
    have hopen : IsOpen ((C.planeChartSource ×ˢ (univ : Set ℂ)) ∩ C.thickenedBase ⁻¹' e_r.source) :=
      hcont.isOpen_inter_preimage (C.open_planeChartSource.prod isOpen_univ) e_r.open_source
    have hsub : attachingCircle ⊆ (C.planeChartSource ×ˢ (univ : Set ℂ)) ∩ C.thickenedBase ⁻¹' e_r.source := by
      rintro ⟨z, w⟩ hp
      have hz : z ∈ unitCircleSet := by
        rw [attachingCircle_iff] at hp; exact mem_unitCircleSet.mpr hp.1
      have hw : w = 0 := (attachingCircle_iff.mp hp).2
      refine ⟨⟨C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk hz), trivial⟩, ?_⟩
      rw [mem_preimage]
      exact hzero_src (C.thickenedBase_mapsTo_zeroSection (by subst hw; exact hp))
    exact Filter.eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun q hq => hΦ_chart _ hq.2
  · intro j f
    let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
    have hp_j : p_j ∈ C.sites := ⟨j, rfl⟩
    have hdif := C.outletChart_diffeoOn f hp_j (smoothTwists p_j hp_j f)
    have hev : ∀ x ∈ attachingCircle,
        ∀ᶠ q in 𝓝 x, C.outletChart p_j f (twists p_j f) q ∈ e_r.source := fun x hx =>
      (hdif.localDiffeoAt x hx).smoothAt.continuousAt.eventually
        (e_r.open_source.mem_nhds (hzero_src (C.outletChart_maps f hp_j hx)))
    rw [EventuallyEq, eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [hev x hx] with q hq
    exact hΦ_chart _ hq

/-- Near `attachingCircle`, `E.Ψ ∘ C.outletChart p_j f 1` agrees identically with
`S.torusMap j ∘ stage2CollarH_ST side (E.oriPos j) s_im`! -/
lemma atlas_outletChart_eventuallyEq_collarH_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S scale hs0 hs2 s_im)
    (j : Fin S.toThickened.genus) (f : TorusFactor) :
    let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
    let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
    let side : Bool := match f with | .first => false | .second => true
    (E.Ψ ∘ C.outletChart p_j f 1) =ᶠ[𝓝ˢ attachingCircle]
      (S.torusMap j ∘ stage2CollarH_ST side (E.oriPos j) s_im) := by
  intro C p_j side
  let ε_r : ℝ := min (1 / 32 : ℝ) (E.R_dom / 2)
  have hε_pos : 0 < ε_r := lt_min (by norm_num) (half_pos E.R_dom_pos)
  let U : Set complexTwoSpace :=
    {p | 1 - ε_r < ‖p.1‖ ∧ ‖p.1‖ < 1 + ε_r ∧ |p.2.re| < 1 / 4 ∧ |p.2.im| < E.R_dom / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
          (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)))
  have hU_sub : attachingCircle ⊆ U := by
    rintro ⟨z, w⟩ hp
    rw [attachingCircle_iff] at hp
    refine ⟨by linarith [hp.1], by linarith [hp.1], ?_, ?_⟩
    · rw [hp.2]; norm_num
    · rw [hp.2]; simp [half_pos E.R_dom_pos]
  refine Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hU_sub) fun p hp => ?_
  have hr_ge : 31 / 32 ≤ ‖p.1‖ := by linarith [hp.1, min_le_left (1 / 32 : ℝ) (E.R_dom / 2)]
  have h1r : |1 - ‖p.1‖| < E.R_dom / 2 := by
    rw [abs_lt]
    have hle : ε_r ≤ E.R_dom / 2 := min_le_right _ _
    exact ⟨by linarith [hp.2.1], by linarith [hp.1]⟩
  let out := f.outletCoordinates p
  have hout2_mem : out.2 ∈ ball (0 : ℂ) E.R_dom := by
    rw [mem_ball_zero_iff]
    have hre_abs : |out.2.re| < E.R_dom / 2 := by
      cases f <;> simp [out, TorusFactor.outletCoordinates, TorusFactor.signedDistance, h1r]
      rwa [abs_sub_comm]
    have him_abs : |out.2.im| < E.R_dom / 2 := by
      cases f <;> simp [out, TorusFactor.outletCoordinates, hp.2.2.2]
    have hle : ‖out.2‖ ≤ |out.2.re| + |out.2.im| := by
      calc ‖out.2‖ = ‖(out.2.re : ℂ) + (out.2.im : ℂ) * Complex.I‖ := by
            congr 1; exact (Complex.re_add_im out.2).symm
        _ ≤ ‖(out.2.re : ℂ)‖ + ‖(out.2.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |out.2.re| + |out.2.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  -- Show `out.1 ∉ diskInTorus '' closedDisk (1 / (1 - 2 * E.δ_seam j))` (and `out.1 ∈ puncturedTorus ⊆ E.O_tor`)!
  have hre_pos : 0 < (circleParam p.2.re).val.re := by
    rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
    have hlt : |2 * Real.pi * p.2.re| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos, hp.2.2.1]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hnot_disk : ∀ r_d : ℝ, r_d < 2 → out.1 ∉ diskInTorus '' closedDisk r_d := by
    intro r_d hrd ⟨z, hz, hz_eq⟩
    have hz_le : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.mp hz).trans hrd.le
    have hcp : ∀ t : ℝ, |t| ≤ 2 → (circleParam (1 / 2 + t / 64)).val.re ≤ 0 := fun t ht => by
      rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
      have harg : 2 * Real.pi * (1 / 2 + t / 64) = Real.pi * t / 32 + Real.pi := by ring
      rw [harg, Real.cos_add_pi]
      have hlt : |Real.pi * t / 32| < Real.pi / 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
        nlinarith [Real.pi_pos]
      have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi * t / 32)
        ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      linarith
    have h1 : (diskInTorus z).1 = circleParam (1 / 2 + z.re / 64) := by
      simp [diskInTorus, torusParam, ScaledDisk.parametrize, punctureDisk, squareCenter]; ring_nf
    have h2 : (diskInTorus z).2 = circleParam (1 / 2 + z.im / 64) := by
      simp [diskInTorus, torusParam, ScaledDisk.parametrize, punctureDisk, squareCenter]; ring_nf
    cases f
    · have h2eq : (diskInTorus z).2 = circleParam p.2.re := congrArg Prod.snd hz_eq
      rw [h2] at h2eq
      have hle0 := hcp z.im ((Complex.abs_im_le_norm z).trans hz_le)
      rw [h2eq] at hle0; linarith
    · have h1eq : (diskInTorus z).1 = circleParam p.2.re := congrArg Prod.fst hz_eq
      rw [h1] at h1eq
      have hle0 := hcp z.re ((Complex.abs_re_le_norm z).trans hz_le)
      rw [h1eq] at hle0; linarith
  have hout1_punct : out.1 ∈ puncturedTorus := by
    intro hmem
    obtain ⟨z, hz, hzeq⟩ := hmem
    exact hnot_disk 1 (by norm_num) ⟨z, ball_subset_closedBall hz, hzeq⟩
  have hrad_lt2 : 1 / (1 - 2 * E.δ_seam j) < 2 := by
    have hpos : 0 < 1 - 2 * E.δ_seam j := by linarith [E.δ_seam_lt j]
    rw [div_lt_iff₀ hpos]; linarith [E.δ_seam_lt j]
  have hout1_not_seam : out.1 ∉ diskInTorus '' closedDisk (1 / (1 - 2 * E.δ_seam j)) :=
    hnot_disk _ hrad_lt2
  have hch : C.outletChart p_j f 1 p = (C.torusInclusion p_j out.1, out.2) := by
    simp [HandleSites.outletChart, out, rotateNormal_one]; rfl
  change E.Ψ (C.outletChart p_j f 1 p) = S.torusMap j (stage2CollarH_ST side (E.oriPos j) s_im p)
  rw [hch, E.torus_away_from_seam_eq j out.1 (E.puncturedTorus_sub_O_tor hout1_punct) hout1_not_seam out.2 hout2_mem]
  rw [stage2CollarH_ST_eq_outlet f (E.oriPos j) s_im hr_ge hp.2.2.1]

/-! ### Standalone Torus-Factor & Collar Helpers (avoiding dependent `cases` inside `exists_stage2_atlas_ST`) -/

private def torusBasisMap_ST (f : TorusFactor) (qa : attachingRegion) : Euc4 :=
  match f with
  | .first => torusBasisAMap qa
  | .second => torusBasisBMap qa

private lemma torusBasisMap_ST_eq_ite (f : TorusFactor) (qa : attachingRegion) :
    (if (match f with | .first => false | .second => true) then torusBasisBMap qa else torusBasisAMap qa) =
      torusBasisMap_ST f qa := by
  cases f <;> rfl

private lemma torusBasisMap_ST_torus_prop (f : TorusFactor) (qa : attachingRegion) :
    ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D ∧
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
      ‖v‖ ≤ 1 ∧ v ≠ 0 ∧
      torusBasisMap_ST f qa = torusThickMap θφ.1.1 θφ.2.1 v := by
  have hqa_norm_cr : 1 < ‖rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0‖ := by
    have hv0 : |qa.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qa.1.2.1 0).trans (mem_closedBall_zero_iff.mp qa.1.2.2)
    have hlt : |(1 / 8 : ℝ) * qa.1.2.1 0| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith [Real.pi_gt_three]
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * qa.1.2.1 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    have hcoord : (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0) 0 < -1 := by
      simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero]; linarith
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hle; linarith
  cases f
  · let θφ : BoundaryS1 × BoundaryS1 :=
      (⟨qa.1.1.1, qa.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩)
    let v : Euc2 := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0
    have hdist : 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖θφ.1.1 - torusBaseE0‖]
    exact ⟨θφ, v, by change (1 / 16 : ℝ) ≤ _; linarith, hdist,
      by dsimp [v]; rw [norm_rotAngle2D, norm_torusBaseE0],
      norm_ne_zero_iff.mp (by dsimp [v]; rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num), rfl⟩
  · let θφ : BoundaryS1 × BoundaryS1 :=
      (⟨rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
       ⟨qa.1.1.1, qa.2⟩)
    let v : Euc2 := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0
    have hdist : 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖θφ.2.1 - torusBaseE0‖]
    exact ⟨θφ, v, by change (1 / 16 : ℝ) ≤ _; linarith, hdist,
      by dsimp [v]; rw [norm_rotAngle2D, norm_torusAntiE0],
      norm_ne_zero_iff.mp (by dsimp [v]; rw [norm_rotAngle2D, norm_torusAntiE0]; norm_num), rfl⟩

private lemma torusBasisMap_ST_mem (f : TorusFactor) (qa : attachingRegion) :
    torusBasisMap_ST f qa ∈ modelPuncturedTorus4D := by
  obtain ⟨θφ, v, h1, _, h3, _, h5⟩ := torusBasisMap_ST_torus_prop f qa
  rw [h5]
  exact ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr h3⟩), ⟨h1, mem_univ _⟩, rfl⟩

private lemma torusBasisMap_ST_norm_v (f : TorusFactor) (qa : attachingRegion) :
    ‖torusThickInvV (torusBasisMap_ST f qa)‖ = 1 := by
  cases f
  · have hrb := torusThickInv_recover_ST
      (θ := qa.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp qa.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num)
    change ‖torusThickInvV (torusThickMap qa.1.1.1 (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0)
      (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusBaseE0))‖ = 1
    rw [hrb.2.2.2, norm_rotAngle2D, norm_torusBaseE0]
  · have hrb := torusThickInv_recover_ST
      (θ := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0) (φ := qa.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp qa.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]; norm_num)
    change ‖torusThickInvV (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 0) torusAntiE0) qa.1.1.1
      (rotAngle2D ((1 / 8 : ℝ) * qa.1.2.1 1) torusAntiE0))‖ = 1
    rw [hrb.2.2.2, norm_rotAngle2D, norm_torusAntiE0]

private lemma torusBasis_eq_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus)
    (f : TorusFactor) (qa : attachingRegion) :
    (match f with
      | .first => S₁.toThickened.basisA j
      | .second => S₁.toThickened.basisB j).map qa =
      S₁.torusMap j (torusBasisMap_ST f qa) := by
  cases f
  · change (S₁.toThickened.basisA j).map qa = S₁.torusMap j (torusBasisAMap qa)
    rw [S₁.basisA_eq j]
  · change (S₁.toThickened.basisB j).map qa = S₁.torusMap j (torusBasisBMap qa)
    rw [S₁.basisB_eq j]

private lemma stage2CollarH_ST_norm_invV_lt_one (side ori s_im : Bool) {p : complexTwoSpace}
    (hr_gt : 3 / 4 < ‖p.1‖) (hr_le : ‖p.1‖ ≤ 1) (him : |p.2.im| ≤ 1 / 4) :
    ‖torusThickInvV (stage2CollarH_ST side ori s_im p)‖ < 1 := by
  have hv_lt1 : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ < 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hlt := stage2Rho_ST_norm_lt_one hr_gt hr_le him
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  have hqz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hrec := torusThickInv_recover_ST
    (θ := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1)
    (φ := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re)
    (v := stage2CollarV_ST side s_im p.1 p.2.im)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarDir_ST_norm _ _ hqz
        · exact stage2CollarCross_ST_norm _ _ _)
    (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact stage2CollarCross_ST_norm _ _ _
        · exact stage2CollarDir_ST_norm _ _ hqz)
    (by linarith)
  change ‖torusThickInvV (torusThickMap _ _ _)‖ < 1
  rwa [hrec.2.2.2]

private lemma stage2CollarH_ST_torus_prop (side ori s_im : Bool) {p : complexTwoSpace}
    (hr_lo : 3 / 4 ≤ ‖p.1‖) (hr_lt : ‖p.1‖ < 1) (hre : |p.2.re| < 1 / 4) (him : |p.2.im| ≤ 1 / 4) :
    ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D ∧
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
      ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
      stage2CollarH_ST side ori s_im p = torusThickMap θφ.1.1 θφ.2.1 v := by
  have hqz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let θv : Euc2 := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1
  let φv : Euc2 := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re
  have hθ : ‖θv‖ = 1 := by
    dsimp [θv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarDir_ST_norm _ _ hqz
    · exact stage2CollarCross_ST_norm _ _ _
  have hφ : ‖φv‖ = 1 := by
    dsimp [φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarCross_ST_norm _ _ _
    · exact stage2CollarDir_ST_norm _ _ hqz
  have hdist1 : 1 < ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2 := by
    have hcr := stage2CollarCross_ST_dist_e0 side ori hre
    dsimp [θv, φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg ‖stage2CollarDir_ST false ori p.1 - torusBaseE0‖,
        sq_nonneg ‖stage2CollarDir_ST true ori p.1 - torusBaseE0‖]
  have hv_le : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ ≤ 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hle := stage2Rho_ST_norm_le_one hr_lo (by linarith) him
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  have hrho_pos : 0 < stage2Rho_ST ‖p.1‖ p.2.im := stage2Rho_ST_pos hr_lt him
  refine ⟨(⟨θv, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φv, mem_sphere_zero_iff_norm.mpr hφ⟩),
    stage2CollarV_ST side s_im p.1 p.2.im,
    by change (1 / 16 : ℝ) ≤ ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2; linarith,
    hdist1, hv_le, ?_, rfl⟩
  unfold stage2CollarV_ST
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] <;> linarith

set_option maxHeartbeats 2400000 in
/-- **Universal Stage-1-to-Stage-2 Gluing Theorem (`exists_stage2_atlas_ST`)**:
Given ANY parent stage `S₁` with `E₁ : IntrinsicStageAtlas_ST S₁ (1/8) _ _ s_im₁`, an outlet
`(j, f)`, and ANY child stage `S₂ : SmoothModelSurfaceStage4D (basis{A,B} j)` meeting `S₁` only
along its attaching boundary (`S₂.thickening ∩ S₁.thickening = range (basis{A,B} j).map`),
constructs a child `IntrinsicStageAtlas_ST S₂ (1/8) _ _ s_im₂` whose:
- outer collar matches `E₁.Ψ ∘ C₁.outletChart p_j f 1` IDENTICALLY near `attachingCircle`,
- zero section maps into `S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D`,
- interior zero section (`C₂.interior ×ˢ {0}`) is **DISJOINT** from `E₁.Ψ '' C₁.zeroSection`,
  and satisfies the signed normal separation property for pairwise disjointness across outlets! -/
theorem exists_stage2_atlas_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) {s_im₁ : Bool}
    (E₁ : IntrinsicStageAtlas_ST S₁ (1 / 8) (by norm_num) (by norm_num) s_im₁)
    (j : Fin S₁.toThickened.genus) (f : TorusFactor)
    (S₂ : SmoothModelSurfaceStage4D (match f with
      | .first => S₁.toThickened.basisA j
      | .second => S₁.toThickened.basisB j))
    (hS₂_inter : S₂.toThickened.thickening ∩ S₁.toThickened.thickening =
      Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map)
    (hE₁_disj_S₂ : Disjoint
      (E₁.Ψ '' (oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8)
        (by norm_num) (by norm_num)).zeroSection)
      (S₂.toThickened.thickening \ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map))
    (hE₁_base_disj : ∀ z ∈ (oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8)
        (by norm_num) (by norm_num)).puncturedDisk,
      ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D →
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 → v ≠ 0 →
        E₁.Ψ ((oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8)
          (by norm_num) (by norm_num)).planeInclusion z, 0) ≠
          S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) :
    let side : Bool := match f with | .first => false | .second => true
    let s_im₂ : Bool := stage2OutImSign_ST side (E₁.oriPos j) s_im₁
    let C₁ := oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) (by norm_num)
    let p_j := oaiHandleSite_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) j
    let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
    ∃ E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) s_im₂,
      (E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart p_j f 1) ∧
      (E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (E₂.Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) (E₁.Ψ '' C₁.zeroSection) ∧
      (∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
        E₂.Ψ x ∈ S₂.toThickened.thickening ∨
        ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
          θφ ∈ torusPunctured2D ∧
          1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
          ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
          E₂.Ψ x = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) := by
  classical
  intro side s_im₂ C₁ p_j C₂
  let ori : Bool := E₁.oriPos j
  -- Step 1: Build `E₂_inner` on `S₂` via `exists_intrinsic_oai_stage_embedding_A9`!
  obtain ⟨flipIso, t₀, hIso⟩ := exists_oaiEuc2Iso_rotation_ST
  let H_rot : ℝ → ℝ := fun t => t₀ + turnBridgeShifted_ST t
  have hH_cd : ContDiff ℝ ∞ H_rot := contDiff_const.add turnBridgeShifted_ST_contDiff
  have hH_pos : ∀ t, 0 < deriv H_rot t := fun t => by
    have hd : HasDerivAt H_rot (deriv turnBridgeShifted_ST t) t := by
      have h1 := (hasDerivAt_const t t₀).add ((turnBridgeShifted_ST_contDiff.differentiable (by simp) t).hasDerivAt)
      rw [zero_add] at h1
      exact h1
    rw [hd.deriv]; exact turnBridgeShifted_ST_deriv_pos t
  have hH_per : ∀ t, H_rot (t + 1) = H_rot t + 1 := fun t => by
    dsimp [H_rot]; rw [turnBridgeShifted_ST_add_one]; ring
  let G_outer : ℂ → ℂ := circleCollarIsoRev_A9 H_rot
  let reflBase₂ : Bool := (side && !ori) != flipIso
  have hG_outer_eq : ∀ z : ℂ, 4 / 5 ≤ ‖z‖ →
      (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id) (oaiEuc2Iso.symm (G_outer z)) =
        ‖z‖ • stage2CollarDir_ST side ori z := by
    intro z hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let f_rot : unitCircle → unitCircle := fun u => circleParam t₀ * oaiCircleBridge_A9 u
    have hf_rot : ∀ t : ℝ, f_rot (circleParam t) = circleParam (H_rot t) := fun t => by
      simp [f_rot, H_rot, circleParam_add, oaiCircleBridge_A9_eq_turnBridgeShifted]
    have hG := circleCollarIsoRev_A9_eq_circle_map hf_rot hz
    change (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id) (oaiEuc2Iso.symm (circleCollarIsoRev_A9 H_rot z)) = _
    rw [hG, ← Complex.real_smul, map_smul]
    have hsm : (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id)
        (‖z‖ • oaiEuc2Iso.symm (f_rot (radialDirection z)).val) =
        ‖z‖ • (if reflBase₂ then (euc2Refl1_A9 : Euc2 → Euc2) else id)
          (oaiEuc2Iso.symm (f_rot (radialDirection z)).val) := by
      cases reflBase₂ <;> simp
    rw [hsm]; congr 1
    have hval : (f_rot (radialDirection z)).val = (circleParam t₀).val * bridgeUnit_ST z := by
      change (circleParam t₀).val * (oaiCircleBridge_A9 (radialDirection z)).val = _
      rw [bridgeUnit_ST_eq hzne]
    rw [hval, ← hIso (bridgeUnit_ST z), LinearIsometryEquiv.symm_apply_apply]
    unfold stage2CollarDir_ST
    dsimp only [reflBase₂]
    have hrefl_aux (b fl : Bool) (v : Euc2) :
        (if (b != fl) then (euc2Refl1_A9 : Euc2 → Euc2) else id)
          ((if fl then (euc2Refl1_A9 : Euc2 → Euc2) else id) v) =
          (if b then (euc2Refl1_A9 : Euc2 → Euc2) else id) v := by
      cases b <;> cases fl <;> simp [euc2Refl1_A9_self]
    exact hrefl_aux (side && !ori) flipIso _
  obtain ⟨E₂_in⟩ := exists_intrinsic_oai_stage_embedding_A9 S₂ (1 / 8) (by norm_num) (by norm_num)
    reflBase₂ (G_outer := G_outer)
    (hG_cd := (circleCollarIsoRev_A9_contDiffOn hH_cd hH_per).mono fun z hz => norm_ne_zero_iff.mp (by linarith [show 1 / 4 < ‖z‖ from hz]))
    (hG_norm := fun z hz => circleCollarIsoRev_A9_norm H_rot (norm_ne_zero_iff.mp (by linarith)))
    (hG_id := fun z hz hle => circleCollarIsoRev_A9_eq_id (norm_ne_zero_iff.mp (by linarith)) (by linarith))
    (hG_inj := (circleCollarIsoRev_A9_injOn hH_cd hH_pos hH_per).mono fun z hz => norm_ne_zero_iff.mp (by linarith [show 1 / 4 < ‖z‖ from hz]))
    (hG_bij := fun z hz => circleCollarIsoRev_A9_bijective_fderiv hH_cd hH_pos hH_per (norm_ne_zero_iff.mp (by linarith)))
    (R_v := 1 / 128) (hRv_pos := by norm_num)
    (N_norm := stage2NormBridge_ST side ori s_im₁)
    (N_in := fun w => WithLp.toLp 2 ![w.re, (if s_im₂ then (1 : ℝ) else -1) * w.im])
    (hN_cd := (stage2NormBridge_ST_contDiffOn side ori s_im₁).mono
      (prod_mono Subset.rfl (ball_subset_ball (by norm_num))))
    (hN_zero := stage2NormBridge_ST_zero side ori s_im₁)
    (hN_in := fun r hr w _ => stage2NormBridge_ST_eq_in side ori s_im₁ hr w)
    (hN_le1 := fun r w hw => stage2NormBridge_ST_norm_le_one side ori s_im₁ r (mem_ball_zero_iff.mp hw))
    (hN_bij := fun r w hw => stage2NormBridge_ST_bijective_fderiv side ori s_im₁ r
      (ball_subset_ball (by norm_num) hw))
  -- Step 2: Choose uniform normal radius `R_w` small enough for `E₂_in.R_dom`, `R_inj`,
  -- `stage2Rho_ST_strict_deriv`, `stage2NormalAdj_ST` norm `≤ 1`, and `S₁.torusOpenDom j`!
  obtain ⟨R_inj, hRinj_pos, hRinj_lt, hE₂_inj_thick⟩ := E₂_in.toAtlas_ST.exists_injOn_thickened_surface_ST
  obtain ⟨R_ρ, hRρ_pos, hRρ_le, hRρ_deriv⟩ := exists_stage2Rho_ST_strict_deriv
  let R_w : ℝ := min (min (min (E₂_in.R_dom / 2) R_inj) (R_ρ / 2)) (1 / 256)
  have hRw_pos : 0 < R_w :=
    lt_min (lt_min (lt_min (half_pos E₂_in.R_dom_pos) hRinj_pos) (half_pos hRρ_pos)) (by norm_num)
  have hRw_dom : R_w < E₂_in.R_dom :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt (half_lt_self E₂_in.R_dom_pos)
  have hRw_inj : R_w ≤ R_inj :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hRw_ρ : R_w < R_ρ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hRρ_pos)
  have hRw_256 : R_w ≤ 1 / 256 := min_le_right _ _
  -- Step 3: Glue `F_in` (from `E₂_in` via `stage2RadMap_ST`) and `F_out` (from `S₁.torusMap j ∘ stage2CollarH_ST`)
  -- across the seam `‖u‖ = 1` (corresponding to `‖z‖ = 3/4` via `z = (3/4) • u`, `w = R_w • v`)!
  let L_sc (q : Euc4) : complexTwoSpace :=
    ((3 / 4 : ℝ) • (euc2ToComplex_A9 (euc4ToEuc2Prod q).1),
     R_w • (euc2ToComplex_A9 (euc4ToEuc2Prod q).2))
  let scaleComplex (c : ℝ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => c • z
        invFun := fun z => c⁻¹ • z
        left_inv := fun z => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        right_inv := fun z => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        map_add' := fun x y => smul_add c x y
        map_smul' := fun r x => smul_comm c r x }
  let L_sc_cle : Euc4 ≃L[ℝ] complexTwoSpace :=
    euc2ProdToEuc4CLE_ST.symm.trans
      ((euc2ToComplex_A9.toContinuousLinearEquiv.trans (scaleComplex (3 / 4) (by norm_num))).prodCongr
        (euc2ToComplex_A9.toContinuousLinearEquiv.trans (scaleComplex R_w hRw_pos.ne')))
  have hLsc_eq : (⇑L_sc_cle : Euc4 → complexTwoSpace) = L_sc := by
    funext q; rfl
  have hLsc_norm1 (q : Euc4) : ‖(L_sc q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := by
    simp [L_sc]
  have hLsc_norm2 (q : Euc4) : ‖(L_sc q).2‖ = R_w * ‖(euc4ToEuc2Prod q).2‖ := by
    simp [L_sc, abs_of_pos hRw_pos]
  let F_in : Euc4 → M := fun q =>
    E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (L_sc q).1), (L_sc q).2)
  let F_out : Euc4 → M := fun q =>
    S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_sc q))
  -- Verify `O_in` (`7/8 < ‖u‖ < 1 + ε_in, ‖v‖ < 1 + ε_in`) where `F_in` is smooth & regular:
  have hObase_open : IsOpen (E₂_in.O_base) := E₂_in.open_O_base
  have hbase_ann : {z : ℂ | 7 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ E₂_in.O_base := fun z hz => by
    apply E₂_in.puncturedDisk_sub_O_base
    have hu : oaiEuc2Iso (oaiEuc2Iso.symm z) = z := oaiEuc2Iso.apply_symm_apply z
    rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
    refine ⟨by simpa using hz.2, fun k => ?_⟩
    have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
    have htr : ‖oaiEuc2Iso.symm z‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
        ‖oaiEuc2Iso.symm z - punctureCenter S₂.toThickened.genus k‖ :=
      norm_sub_norm_le _ _
    have hr := punctureRadius_pos S₂.genus_pos
    rw [LinearIsometryEquiv.norm_map] at htr
    nlinarith [hz.1, norm_nonneg (punctureCenter S₂.toThickened.genus k)]
  let U_in : Set Euc4 :=
    {q | 11 / 12 < ‖(euc4ToEuc2Prod q).1‖ ∧ stage2RadMap_ST (L_sc q).1 ∈ E₂_in.O_base ∧
      ‖(L_sc q).2‖ < E₂_in.R_dom}
  have hU_in_open : IsOpen U_in :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (((stage2RadMap_ST_contDiff.continuous.comp (continuous_fst.comp L_sc_cle.continuous)).isOpen_preimage _ E₂_in.open_O_base).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp L_sc_cle.continuous)) continuous_const))
  have hSub_in : {q : Euc4 | 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_in := by
    intro q ⟨hlo, hhi, hv⟩
    have hn1 : ‖(L_sc q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := hLsc_norm1 q
    have hrm_eq : stage2RadMap_ST (L_sc q).1 = euc2ToComplex_A9 (euc4ToEuc2Prod q).1 := by
      rw [stage2RadMap_ST_eq_four_thirds (by linarith)]
      dsimp only [L_sc]; rw [smul_smul]; norm_num
    refine ⟨by linarith, hbase_ann ?_, ?_⟩
    · show 7 / 8 ≤ ‖stage2RadMap_ST (L_sc q).1‖ ∧ ‖stage2RadMap_ST (L_sc q).1‖ ≤ 1
      rw [hrm_eq, LinearIsometryEquiv.norm_map]; exact ⟨by linarith, hhi⟩
    · rw [hLsc_norm2 q]; nlinarith
  have hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in := by
    let g_in : Euc4 → Euc4 := fun q => oaiComplexToEuc4_A9 (stage2RadMap_ST (L_sc q).1, (L_sc q).2)
    have hg_cd : ContDiff ℝ ∞ g_in :=
      oaiComplexToEuc4_A9.contDiff.comp
        ((stage2RadMap_ST_contDiff.comp (contDiff_fst.comp L_sc_cle.contDiff)).prodMk
          (contDiff_snd.comp L_sc_cle.contDiff))
    have hmaps : MapsTo g_in U_in (oaiEuc4ToComplex_A9 ⁻¹' (E₂_in.O_base ×ˢ ball 0 E₂_in.R_dom)) := by
      intro q hq
      rw [mem_preimage]
      dsimp only [g_in]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hq.2.1, mem_ball_zero_iff.mpr hq.2.2⟩
    have hcomp_eq : EqOn F_in (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) ∘ g_in) U_in := by
      intro q _
      change _ = E₂_in.Ψ (C₂.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 _)))
      rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
    exact (E₂_in.base_smooth.comp hg_cd.contMDiff.contMDiffOn hmaps).congr hcomp_eq
  have hF_in_bij : ∀ q ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in q) ∘ F_in) q) := by
    intro q hq
    let g_in : Euc4 → Euc4 := fun x => oaiComplexToEuc4_A9 (stage2RadMap_ST (L_sc x).1, (L_sc x).2)
    have hg_cd : ContDiff ℝ ∞ g_in :=
      oaiComplexToEuc4_A9.contDiff.comp
        ((stage2RadMap_ST_contDiff.comp (contDiff_fst.comp L_sc_cle.contDiff)).prodMk
          (contDiff_snd.comp L_sc_cle.contDiff))
    have hg_bij : Function.Bijective (fderiv ℝ g_in q) := by
      have hpair_bij : Function.Bijective (fderiv ℝ (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2)) (L_sc q)) := by
        have hfd : HasFDerivAt (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2))
            ((fderiv ℝ stage2RadMap_ST (L_sc q).1).prodMap (ContinuousLinearMap.id ℝ ℂ)) (L_sc q) :=
          ((stage2RadMap_ST_contDiff.differentiable (by simp) _).hasFDerivAt.comp (L_sc q)
            (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).prodMk
            (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        rw [hfd.fderiv]
        exact (stage2RadMap_ST_bijective_fderiv (L_sc q).1).prodMap Function.bijective_id
      have hpair_diff : DifferentiableAt ℝ (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2)) (L_sc_cle q) :=
        ((stage2RadMap_ST_contDiff.comp contDiff_fst).prodMk contDiff_snd).differentiable (by simp) _
      have h1 : g_in = oaiComplexToEuc4_A9 ∘ (fun p : complexTwoSpace => (stage2RadMap_ST p.1, p.2)) ∘ L_sc_cle := by
        funext x; simp [g_in, hLsc_eq]
      rw [h1, fderiv_comp q oaiComplexToEuc4_A9.differentiableAt (hpair_diff.comp q L_sc_cle.differentiableAt),
        fderiv_comp q hpair_diff L_sc_cle.differentiableAt,
        oaiComplexToEuc4_A9.fderiv, L_sc_cle.fderiv, show L_sc_cle q = L_sc q from congrFun hLsc_eq q]
      exact (oaiComplexToEuc4_A9.bijective.comp hpair_bij).comp L_sc_cle.bijective
    have hbase_mem : (stage2RadMap_ST (L_sc q).1, (L_sc q).2) ∈ E₂_in.O_base ×ˢ ball 0 E₂_in.R_dom :=
      ⟨hq.2.1, mem_ball_zero_iff.mpr hq.2.2⟩
    have hbase_bij := E₂_in.base_bij _ hbase_mem
    have hbase_cd : ContDiffAt ℝ ∞
        (chartAt Euc4 (F_in q) ∘ ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (g_in q) := by
      have hopen_pre : IsOpen (oaiEuc4ToComplex_A9 ⁻¹' (E₂_in.O_base ×ˢ ball (0 : ℂ) E₂_in.R_dom)) :=
        oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E₂_in.open_O_base.prod isOpen_ball)
      have hm_cd := E₂_in.base_smooth.contMDiffAt (x := g_in q)
        (hopen_pre.mem_nhds (by simpa [g_in] using hbase_mem))
      have hval_eq : ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (g_in q) = F_in q := by
        change E₂_in.Ψ (C₂.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 _))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_in q))
          (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (g_in q)) :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_in q))
          (hval_eq.symm ▸ mem_chart_source Euc4 (F_in q))
      exact contMDiffAt_iff_contDiffAt.mp (hch.comp (g_in q) hm_cd)
    have hEq_f : chartAt Euc4 (F_in q) ∘ F_in =
        (chartAt Euc4 (F_in q) ∘ ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) ∘ g_in := by
      funext x
      change chartAt Euc4 (F_in q) (F_in x) =
        chartAt Euc4 (F_in q) (E₂_in.Ψ (C₂.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 _))))
      rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
    rw [hEq_f, fderiv_comp q (hbase_cd.differentiableAt (by simp)) (hg_cd.differentiable (by simp) q)]
    exact hbase_bij.comp hg_bij
  -- Check `F_in` agrees with `S₂.baseMap (stage2CollarDir_ST ..., stage2NormalAdj_ST ...)` on `15/16 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1`:
  have hF_in_eq_base : ∀ q : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      F_in q = S₂.baseMap (euc2ProdToEuc4
        (‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1,
         stage2NormalAdj_ST side ori s_im₁ (L_sc q).2)) := by
    intro q hlo hhi hv
    have hrm_eq : stage2RadMap_ST (L_sc q).1 = euc2ToComplex_A9 (euc4ToEuc2Prod q).1 := by
      rw [stage2RadMap_ST_eq_four_thirds (by rw [hLsc_norm1 q]; linarith)]
      dsimp only [L_sc]; rw [smul_smul]; norm_num
    have hnorm_rm : ‖stage2RadMap_ST (L_sc q).1‖ = ‖(euc4ToEuc2Prod q).1‖ := by
      rw [hrm_eq, LinearIsometryEquiv.norm_map]
    have hmem_O : stage2RadMap_ST (L_sc q).1 ∈ E₂_in.O_base :=
      hbase_ann ⟨by rw [hnorm_rm]; linarith, by rw [hnorm_rm]; exact hhi⟩
    have hmem_R : (L_sc q).2 ∈ ball (0 : ℂ) E₂_in.R_dom := by
      rw [mem_ball_zero_iff, hLsc_norm2 q]; nlinarith
    dsimp only [F_in]
    rw [E₂_in.outer_base_eq _ (by rw [hnorm_rm]; linarith) hmem_O _ hmem_R]
    rw [hG_outer_eq _ (by rw [hnorm_rm]; linarith), hnorm_rm,
      stage2NormBridge_ST_eq_adj side ori s_im₁ (by linarith)]
    have hdir_sc : stage2CollarDir_ST side ori (stage2RadMap_ST (L_sc q).1) =
        stage2CollarDir_ST side ori (L_sc q).1 := by
      have hz : (L_sc q).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q]; linarith)
      have hz' : stage2RadMap_ST (L_sc q).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_rm]; linarith)
      unfold stage2CollarDir_ST
      rw [bridgeUnit_ST_eq hz, bridgeUnit_ST_eq hz', stage2RadMap_ST_eq_four_thirds (by rw [hLsc_norm1 q]; linarith),
        radialDirection_smul (by norm_num : (0 : ℝ) < 4 / 3)]
    rw [hdir_sc]
  have hAdj_le : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ‖stage2NormalAdj_ST side ori s_im₁ (L_sc q).2‖ ≤ 1 := by
    intro q hv
    have h2 : ‖(L_sc q).2‖ < 1 / 128 := by rw [hLsc_norm2 q]; nlinarith
    have := stage2NormBridge_ST_norm_le_one side ori s_im₁ 1 h2
    rwa [stage2NormBridge_ST_eq_adj side ori s_im₁ (by norm_num)] at this
  have hF_in_inj : InjOn F_in {q : Euc4 | 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rw [hF_in_eq_base q₁ hq₁.1 hq₁.2.1 hq₁.2.2, hF_in_eq_base q₂ hq₂.1 hq₂.2.1 hq₂.2.2] at hEq
    have hmem_pb (q : Euc4) (hq : 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
        euc2ProdToEuc4 (‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1,
          stage2NormalAdj_ST side ori s_im₁ (L_sc q).2) ∈
          handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      have hqz : (L_sc q).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q]; linarith [hq.1])
      have hnu : ‖‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1‖ = ‖(euc4ToEuc2Prod q).1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hq.1]),
          stage2CollarDir_ST_norm side ori hqz, mul_one]
      let p : StandardHandle :=
        (⟨‖(euc4ToEuc2Prod q).1‖ • stage2CollarDir_ST side ori (L_sc q).1,
            mem_closedBall_zero_iff.mpr (hnu.le.trans hq.2.1)⟩,
         ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q).2,
            mem_closedBall_zero_iff.mpr (hAdj_le q hq.2.2)⟩)
      refine ⟨p, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      have hr := punctureRadius_pos S₂.genus_pos
      change punctureRadius S₂.toThickened.genus ≤ ‖p.1.1 - punctureCenter S₂.toThickened.genus k‖
      linarith [hnu, hq.1, norm_nonneg (punctureCenter S₂.toThickened.genus k)]
    have hEuc := S₂.injOn_base (hmem_pb q₁ hq₁) (hmem_pb q₂ hq₂) hEq
    have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hEuc
    have h2 := congrArg (fun x => (euc4ToEuc2Prod x).2) hEuc
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hqz₁ : (L_sc q₁).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₁]; linarith [hq₁.1])
    have hqz₂ : (L_sc q₂).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₂]; linarith [hq₂.1])
    have hn_eq : ‖(euc4ToEuc2Prod q₁).1‖ = ‖(euc4ToEuc2Prod q₂).1‖ := by
      have := congrArg norm h1
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [hq₁.1]), abs_of_pos (by linarith [hq₂.1]),
        stage2CollarDir_ST_norm side ori hqz₁, stage2CollarDir_ST_norm side ori hqz₂, mul_one, mul_one] at this
      exact this
    have hdir_eq : stage2CollarDir_ST side ori (L_sc q₁).1 = stage2CollarDir_ST side ori (L_sc q₂).1 :=
      smul_right_injective Euc2 (by linarith [hq₁.1]) (hn_eq ▸ h1)
    have hrad_eq : radialDirection (L_sc q₁).1 = radialDirection (L_sc q₂).1 := by
      have hb_eq : bridgeUnit_ST (L_sc q₁).1 = bridgeUnit_ST (L_sc q₂).1 := by
        apply euc2ToComplex_A9.symm.injective
        unfold stage2CollarDir_ST at hdir_eq
        generalize hb : (side && !ori) = b at hdir_eq
        cases b
        · simpa using hdir_eq
        · exact euc2Refl1_A9.injective (by simpa using hdir_eq)
      rw [bridgeUnit_ST_eq hqz₁, bridgeUnit_ST_eq hqz₂] at hb_eq
      exact oaiCircleBridge_A9_bijective.1 (Subtype.ext hb_eq)
    have hu_eq : (euc4ToEuc2Prod q₁).1 = (euc4ToEuc2Prod q₂).1 := by
      apply euc2ToComplex_A9.injective
      apply smul_right_injective ℂ (by norm_num : (3 / 4 : ℝ) ≠ 0)
      change (L_sc q₁).1 = (L_sc q₂).1
      rw [← scale_radialDirection (L_sc q₁).1, ← scale_radialDirection (L_sc q₂).1,
        hLsc_norm1 q₁, hLsc_norm1 q₂, hn_eq, hrad_eq]
    have hv_eq : (euc4ToEuc2Prod q₁).2 = (euc4ToEuc2Prod q₂).2 := by
      apply euc2ToComplex_A9.injective
      apply smul_right_injective ℂ hRw_pos.ne'
      change (L_sc q₁).2 = (L_sc q₂).2
      have hre : (L_sc q₁).2.re = (L_sc q₂).2.re := by
        have h0 := congrArg (fun v : Euc2 => v 0) h2
        simp only [stage2NormalAdj_ST, Matrix.cons_val_zero] at h0
        generalize hb : (!side && !ori) = b at h0
        cases b <;> simp at h0 <;> exact h0
      have him : (L_sc q₁).2.im = (L_sc q₂).2.im := by
        have h1' := congrArg (fun v : Euc2 => v 1) h2
        simp only [stage2NormalAdj_ST, Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
        have ha_eq : Real.arcsin (L_sc q₁).2.im = Real.arcsin (L_sc q₂).2.im := by
          generalize hb : (side == s_im₁) = b at h1'
          cases b <;> simp at h1' <;> linarith
        have hlt₁ : |(L_sc q₁).2.im| ≤ 1 := by
          have h := Complex.abs_im_le_norm (L_sc q₁).2
          rw [hLsc_norm2 q₁] at h; nlinarith [hq₁.2.2, hRw_256]
        have hlt₂ : |(L_sc q₂).2.im| ≤ 1 := by
          have h := Complex.abs_im_le_norm (L_sc q₂).2
          rw [hLsc_norm2 q₂] at h; nlinarith [hq₂.2.2, hRw_256]
        have := congrArg Real.sin ha_eq
        rwa [Real.sin_arcsin (abs_le.mp hlt₁).1 (abs_le.mp hlt₁).2,
          Real.sin_arcsin (abs_le.mp hlt₂).1 (abs_le.mp hlt₂).2] at this
      exact Complex.ext hre him
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)
  -- Now verify `U_out` and `F_out` hypotheses for `exists_glued_4d_annulus_seam_A9` with `r_hi = 4/3 + 1/96`!
  let r_hi : ℝ := 4 / 3 + 1 / 96
  let R_w_open : ℝ := min (R_ρ) (1 / 4)
  let U_out : Set Euc4 :=
    L_sc_cle ⁻¹' (stage2CollarOpenDom_ST R_w_open ∩ stage2CollarH_ST side ori s_im₁ ⁻¹' S₁.torusOpenDom j)
  have hU_out_open : IsOpen U_out := by
    have hinner : IsOpen (stage2CollarOpenDom_ST R_w_open ∩
        stage2CollarH_ST side ori s_im₁ ⁻¹' S₁.torusOpenDom j) :=
      ((stage2CollarH_ST_contDiffOn side ori s_im₁ (min_le_right _ _)).mono
        (stage2CollarOpenDom_ST_sub R_w_open)).continuousOn.isOpen_inter_preimage
        (stage2CollarOpenDom_ST_open R_w_open) (S₁.isOpen_torusOpenDom j)
    exact L_sc_cle.continuous.isOpen_preimage _ hinner
  have hSub_out : {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_out := by
    intro q ⟨h1, hhi, hv⟩
    have hn1 : ‖(L_sc q).1‖ = (3 / 4 : ℝ) * ‖(euc4ToEuc2Prod q).1‖ := hLsc_norm1 q
    have hn2 : ‖(L_sc q).2‖ ≤ R_w := by rw [hLsc_norm2 q]; nlinarith
    have hre : |(L_sc q).2.re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt (by linarith)
    have him_R : |(L_sc q).2.im| < R_w_open :=
      (Complex.abs_im_le_norm _).trans_lt (lt_min (by linarith) (by linarith))
    have hmem_dom : L_sc q ∈ stage2CollarOpenDom_ST R_w_open :=
      ⟨by linarith, by dsimp [r_hi] at hhi; linarith, hre, him_R⟩
    have hmem_tor : stage2CollarH_ST side ori s_im₁ (L_sc q) ∈ modelPuncturedTorus4D :=
      stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁ (by linarith)
        (by dsimp [r_hi] at hhi; linarith) hre (him_R.le.trans (min_le_right _ _))
    exact ⟨by rwa [hLsc_eq], by rw [hLsc_eq]; exact S₁.torus_subset_dom j hmem_tor⟩
  have hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have hH_cd : ContDiffOn ℝ ∞ (stage2CollarH_ST side ori s_im₁ ∘ L_sc_cle) U_out :=
      ((stage2CollarH_ST_contDiffOn side ori s_im₁ (min_le_right _ _)).mono
        (stage2CollarOpenDom_ST_sub R_w_open)).comp L_sc_cle.contDiff.contDiffOn (fun q hq => hq.1)
    have hEq_out : F_out = S₁.torusMap j ∘ (stage2CollarH_ST side ori s_im₁ ∘ L_sc_cle) := by
      funext q; simp [F_out, hLsc_eq]
    rw [hEq_out]
    exact (S₁.contMDiffOn_torusMap j).comp hH_cd.contMDiffOn (fun q hq => hq.2)
  have hF_out_bij : ∀ q ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out q) ∘ F_out) q) := by
    intro q hq
    have hH_at : ContDiffAt ℝ ∞ (stage2CollarH_ST side ori s_im₁) (L_sc q) :=
      (stage2CollarH_ST_contDiffOn side ori s_im₁ (min_le_right _ _)).contDiffAt
        ((stage2CollarDom_ST_open R_w_open).mem_nhds (stage2CollarOpenDom_ST_sub R_w_open (hLsc_eq ▸ hq.1)))
    have hH_bij : Function.Bijective (fderiv ℝ (stage2CollarH_ST side ori s_im₁) (L_sc q)) :=
      stage2CollarH_ST_bijective_fderiv side ori s_im₁ (min_le_right _ _)
        (fun r w₁ hw₁ => hRρ_deriv r w₁ (hw₁.trans (min_le_left _ _))) (hLsc_eq ▸ hq.1)
    have htm_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out q) ∘ S₁.torusMap j)
        (stage2CollarH_ST side ori s_im₁ (L_sc q)) := by
      have hm := (S₁.contMDiffOn_torusMap j).contMDiffAt
        ((S₁.isOpen_torusOpenDom j).mem_nhds (hLsc_eq ▸ hq.2))
      have hch := contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_out q))
        (mem_chart_source Euc4 (F_out q))
      exact contMDiffAt_iff_contDiffAt.mp (hch.comp (stage2CollarH_ST side ori s_im₁ (L_sc q)) hm)
    have htm_bij := S₁.bij_fderiv_torusMap j _ (hLsc_eq ▸ hq.2)
    have hEq_f : chartAt Euc4 (F_out q) ∘ F_out =
        (chartAt Euc4 (F_out q) ∘ S₁.torusMap j) ∘ (stage2CollarH_ST side ori s_im₁ ∘ L_sc_cle) := by
      funext x; simp [F_out, hLsc_eq]
    have hLsc_q : L_sc_cle q = L_sc q := congrFun hLsc_eq q
    have hH_at' : DifferentiableAt ℝ (stage2CollarH_ST side ori s_im₁) (L_sc_cle q) :=
      hLsc_q.symm ▸ hH_at.differentiableAt (by simp)
    rw [hEq_f, fderiv_comp q (by rw [Function.comp_apply, hLsc_q]; exact htm_cd.differentiableAt (by simp))
      (hH_at'.comp q L_sc_cle.differentiableAt),
      fderiv_comp q hH_at' L_sc_cle.differentiableAt, L_sc_cle.fderiv, hLsc_q]
    exact (htm_bij.comp hH_bij).comp L_sc_cle.bijective
  have hF_out_inj : InjOn F_out {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hm₁ := hSub_out hq₁
    have hm₂ := hSub_out hq₂
    have ht₁ := stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
      (by rw [hLsc_norm1 q₁]; linarith [hq₁.1])
      (by rw [hLsc_norm1 q₁]; dsimp [r_hi] at hq₁; linarith [hq₁.2.1])
      ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q₁]; nlinarith [hq₁.2.2]))
      ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q₁]; nlinarith [hq₁.2.2]))
    have ht₂ := stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
      (by rw [hLsc_norm1 q₂]; linarith [hq₂.1])
      (by rw [hLsc_norm1 q₂]; dsimp [r_hi] at hq₂; linarith [hq₂.2.1])
      ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q₂]; nlinarith [hq₂.2.2]))
      ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q₂]; nlinarith [hq₂.2.2]))
    have hH_eq := S₁.injOn_torus j ht₁ ht₂ hEq
    have hL_eq := stage2CollarH_ST_injOn side ori s_im₁ (min_le_right _ _)
      (fun r w₁ hw₁ => hRρ_deriv r w₁ (hw₁.trans (min_le_left _ _)))
      (hLsc_eq ▸ hm₁.1) (hLsc_eq ▸ hm₂.1) hH_eq
    exact L_sc_cle.injective (by simpa [hLsc_eq] using hL_eq)
  have hSeam : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ = 1 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 → F_in q = F_out q := by
    intro q h1 hv
    rw [hF_in_eq_base q (by linarith) h1.le hv, h1, one_smul]
    have hL1 : ‖(L_sc q).1‖ = 3 / 4 := by rw [hLsc_norm1 q, h1, mul_one]
    have hw₁ : |(L_sc q).2.im| ≤ 1 / 4 :=
      (Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q]; nlinarith)
    have hH_at := stage2CollarH_ST_at_seam side ori s_im₁ hL1 (hAdj_le q hv) hw₁
    dsimp only [F_out]
    rw [hH_at]
    let u_dir : BoundaryS1 := ⟨stage2CollarDir_ST side ori (L_sc q).1,
      mem_sphere_zero_iff_norm.mpr (stage2CollarDir_ST_norm side ori (norm_ne_zero_iff.mp (by linarith)))⟩
    let v_adj : ClosedD2 := ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q).2, mem_closedBall_zero_iff.mpr (hAdj_le q hv)⟩
    let qa : attachingRegion := ⟨(boundaryS1ToD2 u_dir, v_adj), u_dir.2⟩
    have hb_eq : S₂.baseMap (handleToEuc4 qa.1) =
        (match f with | .first => S₁.toThickened.basisA j | .second => S₁.toThickened.basisB j).map qa :=
      S₂.agrees_b qa
    rw [torusBasisMap_ST_eq_ite f qa]
    exact hb_eq.trans (torusBasis_eq_ST S₁ j f qa)
  have hDisj : ∀ q₁ q₂ : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q₁).1‖ → ‖(euc4ToEuc2Prod q₁).1‖ < 1 →
      ‖(euc4ToEuc2Prod q₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod q₂).1‖ → ‖(euc4ToEuc2Prod q₂).1‖ ≤ r_hi → ‖(euc4ToEuc2Prod q₂).2‖ ≤ 1 →
      F_in q₁ ≠ F_out q₂ := by
    intro q₁ q₂ h1lo h1lt h1v h2lo h2hi h2v hEq
    -- `F_in q₁ ∈ S₂.thickening` and `F_out q₂ ∈ S₁.thickening`, so `F_in q₁ ∈ range (basis{A,B} j).map`!
    -- But `S₂.agrees_b` + `S₂.injOn_base` forces `‖u₁‖ = 1`, contradicting `‖u₁‖ < 1`!
    have hmem2 : F_in q₁ ∈ S₂.toThickened.thickening := by
      rw [hF_in_eq_base q₁ h1lo h1lt.le h1v, S₂.thickening_eq]
      refine Or.inl ⟨_, ?_, rfl⟩
      have hqz : (L_sc q₁).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₁]; linarith)
      have hnu : ‖‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1‖ = ‖(euc4ToEuc2Prod q₁).1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
      let p : StandardHandle :=
        (⟨‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1,
            mem_closedBall_zero_iff.mpr (hnu.le.trans h1lt.le)⟩,
         ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q₁).2,
            mem_closedBall_zero_iff.mpr (hAdj_le q₁ h1v)⟩)
      refine ⟨p, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hmem1 : F_out q₂ ∈ S₁.toThickened.thickening := by
      rw [S₁.thickening_eq]
      refine Or.inr (mem_iUnion.mpr ⟨j, _, ?_, rfl⟩)
      exact stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
        (by rw [hLsc_norm1 q₂]; linarith) (by rw [hLsc_norm1 q₂]; dsimp [r_hi] at h2hi; linarith)
        ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q₂]; nlinarith))
        ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q₂]; nlinarith))
    have hinter : F_in q₁ ∈ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map := by
      rw [← hS₂_inter]; exact ⟨hmem2, hEq ▸ hmem1⟩
    obtain ⟨qa, hqa⟩ := hinter
    rw [← S₂.agrees_b qa, hF_in_eq_base q₁ h1lo h1lt.le h1v] at hqa
    have hqz : (L_sc q₁).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q₁]; linarith)
    have hnu : ‖‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1‖ = ‖(euc4ToEuc2Prod q₁).1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
    let p₁ : StandardHandle :=
      (⟨‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1,
          mem_closedBall_zero_iff.mpr (hnu.le.trans h1lt.le)⟩,
       ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q₁).2,
          mem_closedBall_zero_iff.mpr (hAdj_le q₁ h1v)⟩)
    have hp₁_mem : handleToEuc4 p₁ ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨p₁, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p₁.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p₁.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hqa_mem : handleToEuc4 qa.1 ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨qa.1, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖qa.1.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖qa.1.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      have h1 := mem_sphere_zero_iff_norm.mp qa.2
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hE := S₂.injOn_base hqa_mem hp₁_mem hqa
    have hn1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hE
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp qa.2] at hn1
    change (1 : ℝ) = ‖‖(euc4ToEuc2Prod q₁).1‖ • stage2CollarDir_ST side ori (L_sc q₁).1‖ at hn1
    rw [hnu] at hn1; linarith
  -- Step 4: Call `exists_glued_4d_annulus_seam_A9` with `r_hi_glue = 5/4` so `1 + ε_hi < 5/4 < 4/3`,
  -- leaving an open collar `(r_cut_hi, 15/16)` where `F_glued = F_out` identically before reaching `‖z‖ = 1`!
  let r_hi_glue : ℝ := 5 / 4
  have hSub_out_glue : {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi_glue ∧
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_out := fun q hq =>
    hSub_out ⟨hq.1, hq.2.1.trans (by dsimp [r_hi_glue, r_hi]; norm_num), hq.2.2⟩
  have hF_out_inj_glue : InjOn F_out {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
      ‖(euc4ToEuc2Prod q).1‖ ≤ r_hi_glue ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    refine hF_out_inj.mono ?_
    intro q hq
    exact ⟨hq.1, hq.2.1.trans (by dsimp [r_hi_glue, r_hi]; norm_num), hq.2.2⟩
  have hDisj_glue : ∀ q₁ q₂ : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q₁).1‖ → ‖(euc4ToEuc2Prod q₁).1‖ < 1 →
      ‖(euc4ToEuc2Prod q₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod q₂).1‖ → ‖(euc4ToEuc2Prod q₂).1‖ ≤ r_hi_glue → ‖(euc4ToEuc2Prod q₂).2‖ ≤ 1 →
      F_in q₁ ≠ F_out q₂ := fun q₁ q₂ h1 h2 h3 h4 h5 h6 =>
    hDisj q₁ q₂ h1 h2 h3 h4 (h5.trans (by dsimp [r_hi_glue, r_hi]; norm_num)) h6
  obtain ⟨δ_g, ε_hi, W_glued, F_glued, _, hδ_pos, hδ_le, hrlo_lt, hε_pos, hε_lt,
      hWg_open, hWg_sub, hFg_cd, hFg_bij, hFg_inj, _, _, _, _, hFg_in, hFg_out, hFg_in_img, hFg_out_img⟩ :=
    exists_glued_4d_annulus_seam_A9 (r_lo := 15 / 16) (r_hi := r_hi_glue)
      (by norm_num) (by norm_num) (by dsimp [r_hi_glue]; norm_num)
      hU_in_open hU_out_open hSub_in hSub_out_glue hF_in_cd hF_in_bij hF_in_inj
      hF_out_cd hF_out_bij hF_out_inj_glue hSeam hDisj_glue
  have hLsc_symm_norm1 (p : complexTwoSpace) :
      ‖(euc4ToEuc2Prod (L_sc_cle.symm p)).1‖ = (4 / 3 : ℝ) * ‖p.1‖ := by
    have h1 := hLsc_norm1 (L_sc_cle.symm p)
    have h2 : L_sc (L_sc_cle.symm p) = p := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    rw [h2] at h1; linarith
  have hLsc_symm_norm2 (p : complexTwoSpace) :
      ‖(euc4ToEuc2Prod (L_sc_cle.symm p)).2‖ = R_w⁻¹ * ‖p.2‖ := by
    have h1 := hLsc_norm2 (L_sc_cle.symm p)
    have h2 : L_sc (L_sc_cle.symm p) = p := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    rw [h2] at h1
    rw [inv_mul_eq_div, eq_div_iff hRw_pos.ne']; linarith
  -- Key geometric property of `F_out q`: for `1 < ‖u‖ ≤ 4/3, ‖v‖ ≤ 1`, `F_out q ∉ S₂.toThickened.thickening`!
  -- And for `1 ≤ ‖u‖ < 4/3, ‖v‖ ≤ 1`, `F_out q` is `S₁.torusMap j (torusThickMap θφ v)` with `1 < dist²` and signed `v 0`!
  have hF_out_not_S₂ : ∀ q : Euc4, 1 < ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ ≤ 4 / 3 →
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1 → F_out q ∉ S₂.toThickened.thickening := by
    intro q h1lt hle hv hmem2
    have hL1_gt : 3 / 4 < ‖(L_sc q).1‖ := by rw [hLsc_norm1 q]; linarith
    have hL1_le : ‖(L_sc q).1‖ ≤ 1 := by rw [hLsc_norm1 q]; linarith
    have hre : |(L_sc q).2.re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q]; nlinarith)
    have him : |(L_sc q).2.im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q]; nlinarith)
    have hmem_tor : stage2CollarH_ST side ori s_im₁ (L_sc q) ∈ modelPuncturedTorus4D :=
      stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁ hL1_gt.le (by linarith) hre him
    have hmem1 : F_out q ∈ S₁.toThickened.thickening := by
      rw [S₁.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hmem_tor, rfl⟩)
    have hinter : F_out q ∈ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map := by
      rw [← hS₂_inter]; exact ⟨hmem2, hmem1⟩
    obtain ⟨qa, hqa⟩ := hinter
    rw [torusBasis_eq_ST S₁ j f qa] at hqa
    have hH_eq : torusBasisMap_ST f qa = stage2CollarH_ST side ori s_im₁ (L_sc q) :=
      S₁.injOn_torus j (torusBasisMap_ST_mem f qa) hmem_tor hqa
    have hv_eq := congrArg (fun x => ‖torusThickInvV x‖) hH_eq
    rw [torusBasisMap_ST_norm_v f qa] at hv_eq
    have hv_lt := stage2CollarH_ST_norm_invV_lt_one side ori s_im₁ hL1_gt hL1_le him
    linarith
  have hF_out_torus_prop : ∀ q : Euc4, 1 ≤ ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ < 4 / 3 →
      ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
        F_out q = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    intro q h1lo hlt hv
    obtain ⟨θφ, v, h1, h2, h3, h4, h5⟩ := stage2CollarH_ST_torus_prop side ori s_im₁
      (by rw [hLsc_norm1 q]; linarith) (by rw [hLsc_norm1 q]; linarith)
      ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q]; nlinarith))
      ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q]; nlinarith))
    exact ⟨θφ, v, h1, h2, h3, h4, congrArg (S₁.torusMap j) h5⟩
  -- Define cutoffs `r_cut < (3/4)*(1 - 2*δ_g) < 3/4 < (3/4)*(1 + ε_hi) < r_cut_hi < 15/16 < 1`!
  let r_cut : ℝ := (3 / 4 : ℝ) * ((15 / 16 + (1 - 2 * δ_g)) / 2)
  have hr_cut_gt : 45 / 64 < r_cut := by dsimp [r_cut]; linarith
  have hr_cut_lt : r_cut < (3 / 4 : ℝ) * (1 - 2 * δ_g) := by dsimp [r_cut]; linarith
  have hr_cut_lt_34 : r_cut < 3 / 4 := by linarith
  let r_cut_hi : ℝ := (3 / 4 : ℝ) * ((1 + ε_hi + 5 / 4) / 2)
  have hr_cut_hi_gt : (3 / 4 : ℝ) * (1 + ε_hi) < r_cut_hi := by dsimp [r_cut_hi, r_hi_glue] at hε_lt ⊢; linarith
  have hr_cut_hi_lt : r_cut_hi < 15 / 16 := by dsimp [r_cut_hi, r_hi_glue] at hε_lt ⊢; linarith
  have h34_lt_rcuthi : 3 / 4 < r_cut_hi := by linarith
  -- Define global `Ψ₂ : C₂.ambientSurface × ℂ → M`:
  let Ψ₂ : C₂.ambientSurface × ℂ → M := fun p =>
    if h0 : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = p.1 ∧ r_cut_hi < ‖z‖ then
      S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (Classical.choose h0, p.2))
    else if h1 : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = p.1 ∧ r_cut < ‖z‖ then
      F_glued (L_sc_cle.symm (Classical.choose h1, p.2))
    else if h2 : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = p.1 then
      E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (Classical.choose h2)), p.2)
    else
      E₂_in.Ψ p
  -- Exact evaluation of `Ψ₂` on all 3 base regions + overlaps + tori!
  have hΨ₂_plane_outer : ∀ z ∈ C₂.planeChartSource, r_cut_hi < ‖z‖ → ∀ w : ℂ,
      Ψ₂ (C₂.planeInclusion z, w) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, w)) := by
    intro z hz hgt w
    have hex : ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut_hi < ‖z'‖ :=
      ⟨z, hz, rfl, hgt⟩
    dsimp only [Ψ₂]; rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    rw [C₂.diffeoOn_planeInclusion.injOn hch.1 hz hch.2.1]
  have hΨ₂_plane_mid : ∀ z ∈ C₂.planeChartSource, r_cut < ‖z‖ → ‖z‖ ≤ r_cut_hi → ∀ w : ℂ,
      Ψ₂ (C₂.planeInclusion z, w) = F_glued (L_sc_cle.symm (z, w)) := by
    intro z hz hgt hle w
    have hnot0 : ¬ ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut_hi < ‖z'‖ := by
      rintro ⟨z', hz', hEq, hgt'⟩
      have := C₂.diffeoOn_planeInclusion.injOn hz' hz hEq; subst this; linarith
    have hex : ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut < ‖z'‖ :=
      ⟨z, hz, rfl, hgt⟩
    dsimp only [Ψ₂]; rw [dite_eq_right hnot0, dite_eq_left hex]
    have hch := Classical.choose_spec hex
    rw [C₂.diffeoOn_planeInclusion.injOn hch.1 hz hch.2.1]
  have hΨ₂_plane_lo : ∀ z ∈ C₂.planeChartSource, ‖z‖ ≤ r_cut → ∀ w : ℂ,
      Ψ₂ (C₂.planeInclusion z, w) = E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST z), w) := by
    intro z hz hle w
    have hnot0 : ¬ ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut_hi < ‖z'‖ := by
      rintro ⟨z', hz', hEq, hgt'⟩
      have := C₂.diffeoOn_planeInclusion.injOn hz' hz hEq; subst this; linarith
    have hnot1 : ¬ ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z ∧ r_cut < ‖z'‖ := by
      rintro ⟨z', hz', hEq, hgt'⟩
      have := C₂.diffeoOn_planeInclusion.injOn hz' hz hEq; subst this; linarith
    have hex : ∃ z' ∈ C₂.planeChartSource, C₂.planeInclusion z' = C₂.planeInclusion z := ⟨z, hz, rfl⟩
    dsimp only [Ψ₂]; rw [dite_eq_right hnot0, dite_eq_right hnot1, dite_eq_left hex]
    have hch := Classical.choose_spec hex
    rw [C₂.diffeoOn_planeInclusion.injOn hch.1 hz hch.2]
  have hΨ₂_plane_lo_all : ∀ z ∈ C₂.planeChartSource, ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g) →
      ∀ w : ℂ, ‖w‖ ≤ R_w →
      Ψ₂ (C₂.planeInclusion z, w) = E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST z), w) := by
    intro z hz hhi w hw
    by_cases hgt : r_cut < ‖z‖
    · rw [hΨ₂_plane_mid z hz hgt (by linarith) w]
      have hq_mem : L_sc_cle.symm (z, w) ∈ W_glued := hWg_sub
        ⟨by rw [hLsc_symm_norm1]; linarith,
         by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
         by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
      rw [hFg_in _ hq_mem (by rw [hLsc_symm_norm1]; linarith)]
      change E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (L_sc (L_sc_cle.symm (z, w))).1),
        (L_sc (L_sc_cle.symm (z, w))).2) = _
      have hinv : L_sc (L_sc_cle.symm (z, w)) = (z, w) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
      rw [hinv]
    · exact hΨ₂_plane_lo z hz (le_of_not_gt hgt) w
  have hΨ₂_plane_mid_all : ∀ z ∈ C₂.planeChartSource, 45 / 64 ≤ ‖z‖ → ‖z‖ ≤ 15 / 16 →
      ∀ w : ℂ, ‖w‖ ≤ R_w →
      Ψ₂ (C₂.planeInclusion z, w) = F_glued (L_sc_cle.symm (z, w)) := by
    intro z hz hlo hhi w hw
    have hq_mem : L_sc_cle.symm (z, w) ∈ W_glued := hWg_sub
      ⟨by rw [hLsc_symm_norm1]; linarith,
       by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
       by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
    by_cases hhi' : r_cut_hi < ‖z‖
    · rw [hΨ₂_plane_outer z hz hhi' w, hFg_out _ hq_mem (by rw [hLsc_symm_norm1]; linarith)]
      change S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, w)) =
        S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_sc (L_sc_cle.symm (z, w))))
      have hinv : L_sc (L_sc_cle.symm (z, w)) = (z, w) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
      rw [hinv]
    · push Not at hhi'
      by_cases hgt : r_cut < ‖z‖
      · exact hΨ₂_plane_mid z hz hgt hhi' w
      · push Not at hgt
        rw [hΨ₂_plane_lo z hz hgt w, hFg_in _ hq_mem (by rw [hLsc_symm_norm1]; linarith)]
        change E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST z), w) =
          E₂_in.Ψ (C₂.planeInclusion (stage2RadMap_ST (L_sc (L_sc_cle.symm (z, w))).1),
            (L_sc (L_sc_cle.symm (z, w))).2)
        have hinv : L_sc (L_sc_cle.symm (z, w)) = (z, w) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
        rw [hinv]
  have hΨ₂_torus : ∀ (k : Fin S₂.toThickened.genus) (q : twoTorus), q ∈ E₂_in.O_tor → ∀ w : ℂ,
      Ψ₂ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, w) =
        E₂_in.Ψ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, w) := by
    intro k q hq w
    let pk := oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k
    have hpk_mem : pk ∈ C₂.sites := ⟨k, rfl⟩
    by_cases hex : ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = C₂.torusInclusion pk q
    · obtain ⟨z, hz, hEq⟩ := hex
      obtain ⟨x_s, hx_ann, rfl, _⟩ := C₂.exists_seam_coordinates hpk_mem hz (E₂_in.O_tor_sub_chart hq) hEq
      have hz_dd : pk.parametrize x_s ∈ pk.doubleDisk := pk.parametrize_mem_doubleDisk hx_ann.2.le
      have hz_lt14 : ‖pk.parametrize x_s‖ < 1 / 4 := by
        have hzu := oaiEuc2Iso.apply_symm_apply (pk.parametrize x_s)
        rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hz_dd
        have hr := punctureRadius_pos S₂.genus_pos
        have hle : ‖oaiEuc2Iso.symm (pk.parametrize x_s) - punctureCenter S₂.toThickened.genus k‖ ≤
            punctureRadius S₂.toThickened.genus := by linarith
        have hlt := punctureBall_norm_lt_quarter S₂.genus_pos k hle
        rwa [LinearIsometryEquiv.norm_map] at hlt
      rw [← hEq, hΨ₂_plane_lo (pk.parametrize x_s) hz (by linarith) w, stage2RadMap_ST_eq_id (by linarith)]
    · have hnot0 : ¬ ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = C₂.torusInclusion pk q ∧ r_cut_hi < ‖z‖ :=
        fun ⟨z, hz, hEq, _⟩ => hex ⟨z, hz, hEq⟩
      have hnot1 : ¬ ∃ z ∈ C₂.planeChartSource, C₂.planeInclusion z = C₂.torusInclusion pk q ∧ r_cut < ‖z‖ :=
        fun ⟨z, hz, hEq, _⟩ => hex ⟨z, hz, hEq⟩
      dsimp only [Ψ₂]; rw [dite_eq_right hnot0, dite_eq_right hnot1, dite_eq_right hex]
  -- Define `O_base₂`:
  let O_base₂ : Set ℂ :=
    (stage2RadMap_ST ⁻¹' E₂_in.O_base ∩ {z : ℂ | ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g)}) ∪
    ({z : ℂ | 45 / 64 < ‖z‖ ∧ ‖z‖ < 1 + 1 / 128} ∩ C₂.planeChartSource)
  have hObase₂_open : IsOpen O_base₂ :=
    ((stage2RadMap_ST_contDiff.continuous.isOpen_preimage _ E₂_in.open_O_base).inter
      (isOpen_lt continuous_norm continuous_const)).union
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).inter C₂.open_planeChartSource)
  have hObase₂_sub : O_base₂ ⊆ C₂.planeChartSource := by
    rintro z (⟨hz1, _⟩ | ⟨_, hz2⟩)
    · by_cases hle : ‖z‖ ≤ 1 / 2
      · rw [mem_preimage, stage2RadMap_ST_eq_id hle] at hz1; exact E₂_in.O_base_sub_chart hz1
      · push Not at hle
        rw [HandleSites.planeChartSource, HandleSites.remainingPlane_iff]
        rintro p ⟨k, rfl⟩ hmem
        have hzu := oaiEuc2Iso.apply_symm_apply z
        have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
        have htr : ‖oaiEuc2Iso.symm z‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
            ‖oaiEuc2Iso.symm z - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
        rw [LinearIsometryEquiv.norm_map] at htr
        have hdd : z ∈ (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).doubleDisk :=
          ScaledDisk.mem_image_iff.mpr (mem_closedBall.mpr (hmem.trans (by norm_num)))
        rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hdd
        have hr := punctureRadius_pos S₂.genus_pos
        linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k)]
    · exact hz2
  have hpd_sub_Obase₂ : C₂.puncturedDisk ⊆ O_base₂ := by
    intro z hz
    by_cases hgt : 45 / 64 < ‖z‖
    · exact Or.inr ⟨⟨hgt, by linarith [mem_closedUnitDisk_iff.mp hz.1]⟩, C₂.puncturedDisk_subset_chart hz⟩
    · push Not at hgt
      refine Or.inl ⟨?_, show ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g) by linarith [hrlo_lt]⟩
      by_cases hle : ‖z‖ ≤ 1 / 2
      · rw [mem_preimage, stage2RadMap_ST_eq_id hle]; exact E₂_in.puncturedDisk_sub_O_base hz
      · push Not at hle
        apply E₂_in.puncturedDisk_sub_O_base
        have hnorm : ‖stage2RadMap_ST z‖ ≤ 1 := by
          rw [stage2RadMap_ST_norm]
          have hsc : stage2RadScale_ST ‖z‖ ≤ 4 / 3 := by
            unfold stage2RadScale_ST; linarith [Real.smoothTransition.le_one (8 * (‖z‖ - 1 / 2))]
          nlinarith [norm_nonneg z]
        have hgt12 : 1 / 2 < ‖stage2RadMap_ST z‖ := by
          rw [stage2RadMap_ST_norm]; nlinarith [stage2RadScale_ST_ge_one ‖z‖]
        have hu := oaiEuc2Iso.apply_symm_apply (stage2RadMap_ST z)
        rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
        refine ⟨by simpa using hnorm, fun k => ?_⟩
        have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
        have htr : ‖oaiEuc2Iso.symm (stage2RadMap_ST z)‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
            ‖oaiEuc2Iso.symm (stage2RadMap_ST z) - punctureCenter S₂.toThickened.genus k‖ :=
          norm_sub_norm_le _ _
        rw [LinearIsometryEquiv.norm_map] at htr
        linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
  -- Smoothness and bijective `fderiv` on `O_base₂ ×ˢ ball 0 R_w` (3 overlapping open regimes):
  have hbase_reg₂ : ∀ p ∈ O_base₂ ×ˢ ball (0 : ℂ) R_w,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p) ∧
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ₂ (C₂.thickenedBase p)) ∘
          ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 p)) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw_lt : ‖w‖ < R_w := mem_ball_zero_iff.mp hw
    have hz_ch : z ∈ C₂.planeChartSource := hObase₂_sub hz
    by_cases h1 : ‖z‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g)
    · -- Regime 1: Inner `E₂_in.Ψ ∘ (stage2RadMap_ST, id)`!
      have hz_rm : stage2RadMap_ST z ∈ E₂_in.O_base := by
        rcases hz with ⟨hz1, _⟩ | ⟨⟨hlo, _⟩, _⟩
        · exact hz1
        · have hrm_norm : ‖stage2RadMap_ST z‖ = (4 / 3 : ℝ) * ‖z‖ := by
            rw [stage2RadMap_ST_eq_four_thirds (by linarith), norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num)]
          exact hbase_ann ⟨by rw [hrm_norm]; linarith, by rw [hrm_norm]; linarith⟩
      let U_loc : Set complexTwoSpace :=
        (C₂.planeChartSource ∩ (stage2RadMap_ST ⁻¹' E₂_in.O_base ∩ {z' | ‖z'‖ < (3 / 4 : ℝ) * (1 - 2 * δ_g)})) ×ˢ
          ball (0 : ℂ) R_w
      have hU_loc_open : IsOpen U_loc :=
        (C₂.open_planeChartSource.inter
          ((stage2RadMap_ST_contDiff.continuous.isOpen_preimage _ E₂_in.open_O_base).inter
            (isOpen_lt continuous_norm continuous_const))).prod isOpen_ball
      have hev : (Ψ₂ ∘ C₂.thickenedBase) =ᶠ[𝓝 (z, w)]
          fun q => E₂_in.Ψ (C₂.thickenedBase (stage2RadMap_ST q.1, q.2)) :=
        Filter.eventually_of_mem (hU_loc_open.mem_nhds ⟨⟨hz_ch, hz_rm, h1⟩, hw⟩) fun q hq =>
          hΨ₂_plane_lo_all q.1 hq.1.1 hq.1.2.2 q.2 (mem_ball_zero_iff.mp hq.2).le
      have hld : LocalDiffeoAt (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2)) (z, w) :=
        (LocalDiffeoAt.of_iso (SmoothAt.of_contDiff stage2RadMap_ST_contDiff)
          (by rw [differential_eq_fderiv]; exact make_iso (stage2RadMap_ST_bijective_fderiv z))).prodMap
          (LocalDiffeoAt.id w)
      have hmem_in : (stage2RadMap_ST z, w) ∈ E₂_in.O_base ×ˢ ball (0 : ℂ) E₂_in.R_dom :=
        ⟨hz_rm, mem_ball_zero_iff.mpr (hw_lt.trans hRw_dom)⟩
      have hcd_in : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (stage2RadMap_ST z, w)) :=
        E₂_in.base_smooth.contMDiffAt
          ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E₂_in.open_O_base.prod isOpen_ball)).mem_nhds
            (by simpa using hmem_in))
      have hres := contMDiffAt_euc4_of_complexTwoSpace_A9 hcd_in (E₂_in.base_bij _ hmem_in) hld
      have hev_euc : ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) ∘ oaiEuc4ToComplex_A9) := by
        have hc := oaiEuc4ToComplex_A9.continuous.continuousAt (x := oaiComplexToEuc4_A9 (z, w))
        have hev' : ∀ᶠ q in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))),
            (Ψ₂ ∘ C₂.thickenedBase) q = ((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) q := by
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev
        exact hc.eventually hev'
      have hval := hev.self_of_nhds
      refine ⟨hres.1.congr_of_eventuallyEq hev_euc, ?_⟩
      have hev_c : (chartAt Euc4 (Ψ₂ (C₂.thickenedBase (z, w))) ∘ ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          (chartAt Euc4 (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) (z, w)) ∘
            (((E₂_in.Ψ ∘ C₂.thickenedBase) ∘ (fun q : complexTwoSpace => (stage2RadMap_ST q.1, q.2))) ∘ oaiEuc4ToComplex_A9)) := by
        rw [show Ψ₂ (C₂.thickenedBase (z, w)) = _ from hval]
        exact hev_euc.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]; exact hres.2
    · push Not at h1
      have hz_hi : ‖z‖ < 1 + 1 / 128 := by
        rcases hz with ⟨_, hlt⟩ | ⟨⟨_, hhi⟩, _⟩
        · change ‖z‖ < 3 / 4 * (1 - 2 * δ_g) at hlt; linarith
        · exact hhi
      by_cases h2 : ‖z‖ < 15 / 16
      · -- Regime 2: Glued collar `F_glued ∘ L_sc_cle.symm` on `(45/64, 15/16)`!
        let U_loc : Set complexTwoSpace :=
          (C₂.planeChartSource ∩ {z' | 45 / 64 < ‖z'‖ ∧ ‖z'‖ < 15 / 16}) ×ˢ ball (0 : ℂ) R_w
        have hU_loc_open : IsOpen U_loc :=
          (C₂.open_planeChartSource.inter ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))).prod isOpen_ball
        have hev : (Ψ₂ ∘ C₂.thickenedBase) =ᶠ[𝓝 (z, w)] (F_glued ∘ L_sc_cle.symm) :=
          Filter.eventually_of_mem (hU_loc_open.mem_nhds ⟨⟨hz_ch, by linarith, h2⟩, hw⟩) fun q hq =>
            hΨ₂_plane_mid_all q.1 hq.1.1 hq.1.2.1.le hq.1.2.2.le q.2 (mem_ball_zero_iff.mp hq.2).le
        let T_cle : Euc4 ≃L[ℝ] Euc4 := oaiEuc4ToComplex_A9.trans L_sc_cle.symm
        have hT_eq : T_cle (oaiComplexToEuc4_A9 (z, w)) = L_sc_cle.symm (z, w) := by simp [T_cle]
        have hq_Wg : L_sc_cle.symm (z, w) ∈ W_glued := hWg_sub
          ⟨by rw [hLsc_symm_norm1]; linarith,
           by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
           by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
        have hcd_fg := (hFg_cd.contMDiffAt (hWg_open.mem_nhds (hT_eq.symm ▸ hq_Wg))).comp
          (oaiComplexToEuc4_A9 (z, w)) T_cle.contDiff.contMDiff.contMDiffAt
        have hbij_fg : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘
            (F_glued ∘ T_cle)) (oaiComplexToEuc4_A9 (z, w))) := by
          have hcd_ch : ContDiffAt ℝ ∞ (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ F_glued)
              (L_sc_cle.symm (z, w)) := by
            have hm := hFg_cd.contMDiffAt (hWg_open.mem_nhds hq_Wg)
            have hch := contMDiffAt_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_glued (L_sc_cle.symm (z, w))))
              (mem_chart_source Euc4 (F_glued (L_sc_cle.symm (z, w))))
            exact contMDiffAt_iff_contDiffAt.mp (hch.comp _ hm)
          rw [show chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ (F_glued ∘ T_cle) =
              (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ F_glued) ∘ T_cle from rfl,
            fderiv_comp _ (by rw [hT_eq]; exact hcd_ch.differentiableAt (by simp)) T_cle.differentiableAt,
            T_cle.fderiv, hT_eq]
          exact (hFg_bij _ hq_Wg).comp T_cle.bijective
        have hev_euc : ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (F_glued ∘ T_cle) := by
          have hc := oaiEuc4ToComplex_A9.continuous.continuousAt (x := oaiComplexToEuc4_A9 (z, w))
          have hev' : ∀ᶠ q in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))),
              (Ψ₂ ∘ C₂.thickenedBase) q = (F_glued ∘ L_sc_cle.symm) q := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev
          exact (hc.eventually hev').mono fun x hx => hx
        have hval : Ψ₂ (C₂.thickenedBase (z, w)) = F_glued (L_sc_cle.symm (z, w)) := hev.self_of_nhds
        refine ⟨hcd_fg.congr_of_eventuallyEq hev_euc, ?_⟩
        have hev_c : (chartAt Euc4 (Ψ₂ (C₂.thickenedBase (z, w))) ∘ ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (chartAt Euc4 (F_glued (L_sc_cle.symm (z, w))) ∘ (F_glued ∘ T_cle)) := by
          rw [hval]; exact hev_euc.mono fun x hx => congrArg _ hx
        rw [hev_c.fderiv_eq]; exact hbij_fg
      · -- Regime 3: Outer exact torus collar `F_out ∘ L_sc_cle.symm` on `(r_cut_hi, 1 + 1/128)`!
        push Not at h2
        let U_loc : Set complexTwoSpace :=
          (C₂.planeChartSource ∩ {z' | r_cut_hi < ‖z'‖ ∧ ‖z'‖ < 1 + 1 / 128}) ×ˢ ball (0 : ℂ) R_w
        have hU_loc_open : IsOpen U_loc :=
          (C₂.open_planeChartSource.inter ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))).prod isOpen_ball
        have hev : (Ψ₂ ∘ C₂.thickenedBase) =ᶠ[𝓝 (z, w)] (F_out ∘ L_sc_cle.symm) :=
          Filter.eventually_of_mem (hU_loc_open.mem_nhds ⟨⟨hz_ch, by linarith, hz_hi⟩, hw⟩) fun q hq => by
            rw [show (Ψ₂ ∘ C₂.thickenedBase) q = Ψ₂ (C₂.planeInclusion q.1, q.2) from rfl,
              hΨ₂_plane_outer q.1 hq.1.1 hq.1.2.1 q.2]
            change S₁.torusMap j (stage2CollarH_ST side ori s_im₁ q) =
              S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (L_sc (L_sc_cle.symm q)))
            have hinv : L_sc (L_sc_cle.symm q) = q := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
            rw [hinv]
        let T_cle : Euc4 ≃L[ℝ] Euc4 := oaiEuc4ToComplex_A9.trans L_sc_cle.symm
        have hT_eq : T_cle (oaiComplexToEuc4_A9 (z, w)) = L_sc_cle.symm (z, w) := by simp [T_cle]
        have hq_Uout : L_sc_cle.symm (z, w) ∈ U_out := hSub_out
          ⟨by rw [hLsc_symm_norm1]; linarith,
           by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith,
           by rw [hLsc_symm_norm2]; exact (inv_mul_le_iff₀ hRw_pos).mpr (by linarith)⟩
        have hcd_fo := (hF_out_cd.contMDiffAt (hU_out_open.mem_nhds (hT_eq.symm ▸ hq_Uout))).comp
          (oaiComplexToEuc4_A9 (z, w)) T_cle.contDiff.contMDiff.contMDiffAt
        have hbij_fo : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘
            (F_out ∘ T_cle)) (oaiComplexToEuc4_A9 (z, w))) := by
          have hcd_ch : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ F_out)
              (L_sc_cle.symm (z, w)) := by
            have hm := hF_out_cd.contMDiffAt (hU_out_open.mem_nhds hq_Uout)
            have hch := contMDiffAt_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F_out (L_sc_cle.symm (z, w))))
              (mem_chart_source Euc4 (F_out (L_sc_cle.symm (z, w))))
            exact contMDiffAt_iff_contDiffAt.mp (hch.comp _ hm)
          rw [show chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ (F_out ∘ T_cle) =
              (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ F_out) ∘ T_cle from rfl,
            fderiv_comp _ (by rw [hT_eq]; exact hcd_ch.differentiableAt (by simp)) T_cle.differentiableAt,
            T_cle.fderiv, hT_eq]
          exact (hF_out_bij _ hq_Uout).comp T_cle.bijective
        have hev_euc : ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (F_out ∘ T_cle) := by
          have hc := oaiEuc4ToComplex_A9.continuous.continuousAt (x := oaiComplexToEuc4_A9 (z, w))
          have hev' : ∀ᶠ q in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))),
              (Ψ₂ ∘ C₂.thickenedBase) q = (F_out ∘ L_sc_cle.symm) q := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev
          exact (hc.eventually hev').mono fun x hx => hx
        have hval : Ψ₂ (C₂.thickenedBase (z, w)) = F_out (L_sc_cle.symm (z, w)) := hev.self_of_nhds
        refine ⟨hcd_fo.congr_of_eventuallyEq hev_euc, ?_⟩
        have hev_c : (chartAt Euc4 (Ψ₂ (C₂.thickenedBase (z, w))) ∘ ((Ψ₂ ∘ C₂.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
            (chartAt Euc4 (F_out (L_sc_cle.symm (z, w))) ∘ (F_out ∘ T_cle)) := by
          rw [hval]; exact hev_euc.mono fun x hx => congrArg _ hx
        rw [hev_c.fderiv_eq]; exact hbij_fo
  -- Torus regularity on `(torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w` (identical to `E₂_in`):
  have htor_eq_fun : ∀ (k : Fin S₂.toThickened.genus),
      EqOn
        ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        ((E₂_in.Ψ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w)) := by
    intro k q hq
    exact hΨ₂_torus k (torusParam (oaiEuc4ToComplex_A9 q).1) hq.1 (oaiEuc4ToComplex_A9 q).2
  have htor_smooth₂ : ∀ k : Fin S₂.toThickened.genus,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w)) := fun k =>
    ((E₂_in.torus_smooth k).mono (preimage_mono (prod_mono Subset.rfl (ball_subset_ball hRw_dom.le)))).congr (htor_eq_fun k)
  have htor_bij₂ : ∀ (k : Fin S₂.toThickened.genus), ∀ p ∈ (torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball (0 : ℂ) R_w,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ₂ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) (torusParam p.1), p.2)) ∘
          ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          (oaiComplexToEuc4_A9 p)) := by
    intro k p hp
    have hopen : IsOpen (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w)) :=
      oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((continuous_torusParam.isOpen_preimage _ E₂_in.open_O_tor).prod isOpen_ball)
    have hp_mem : oaiComplexToEuc4_A9 p ∈ oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E₂_in.O_tor) ×ˢ ball 0 R_w) := by
      simpa using hp
    have hev : (chartAt Euc4 (Ψ₂ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) (torusParam p.1), p.2)) ∘
        ((Ψ₂ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 p)]
        (chartAt Euc4 (E₂_in.Ψ (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) (torusParam p.1), p.2)) ∘
        ((E₂_in.Ψ ∘ Prod.map (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)) := by
      rw [hΨ₂_torus k (torusParam p.1) hp.1 p.2]
      exact Filter.eventually_of_mem (hopen.mem_nhds hp_mem) fun q hq => congrArg _ (htor_eq_fun k hq)
    rw [hev.fderiv_eq]
    exact E₂_in.torus_bij k p ⟨hp.1, ball_subset_ball hRw_dom.le hp.2⟩
  -- Helper: mapping `Inner` points of `C₂.surface` into `C₂.surface` via `stage2RadMap_ST` (with `‖stage2RadMap_ST z‖ < 15/16`!):
  have hrad_mem_pd : ∀ z ∈ C₂.puncturedDisk, ‖z‖ < 45 / 64 →
      stage2RadMap_ST z ∈ C₂.puncturedDisk ∧ ‖stage2RadMap_ST z‖ < 15 / 16 := by
    intro z hz hlt
    have hnorm_lt : ‖stage2RadMap_ST z‖ < 15 / 16 := by
      rw [stage2RadMap_ST_norm]
      have hsc : stage2RadScale_ST ‖z‖ ≤ 4 / 3 := by
        unfold stage2RadScale_ST; linarith [Real.smoothTransition.le_one (8 * (‖z‖ - 1 / 2))]
      nlinarith [norm_nonneg z]
    refine ⟨?_, hnorm_lt⟩
    by_cases hle : ‖z‖ ≤ 1 / 2
    · rwa [stage2RadMap_ST_eq_id hle]
    · push Not at hle
      have hgt12 : 1 / 2 < ‖stage2RadMap_ST z‖ := by
        rw [stage2RadMap_ST_norm]; nlinarith [stage2RadScale_ST_ge_one ‖z‖]
      have hu := oaiEuc2Iso.apply_symm_apply (stage2RadMap_ST z)
      rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
      refine ⟨by rw [LinearIsometryEquiv.norm_map]; linarith, fun k => ?_⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖oaiEuc2Iso.symm (stage2RadMap_ST z)‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖oaiEuc2Iso.symm (stage2RadMap_ST z) - punctureCenter S₂.toThickened.genus k‖ :=
        norm_sub_norm_le _ _
      rw [LinearIsometryEquiv.norm_map] at htr
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
  -- Helper: any `q' ∈ {15/16 ≤ ‖u'‖ ≤ 1, ‖v'‖ ≤ 1}` has `F_in q' = E₂_in.Ψ (planeInclusion z', w')` with `15/16 ≤ ‖z'‖ ≤ 1, ‖w'‖ ≤ R_inj`!
  have hF_in_as_E₂ : ∀ q' : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q').1‖ → ‖(euc4ToEuc2Prod q').1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod q').2‖ ≤ 1 →
      ∃ (z' w' : ℂ), z' ∈ C₂.puncturedDisk ∧ 15 / 16 ≤ ‖z'‖ ∧ ‖z'‖ ≤ 1 ∧ ‖w'‖ ≤ R_inj ∧
        F_in q' = E₂_in.Ψ (C₂.planeInclusion z', w') := by
    intro q' hlo hhi hv
    let z' := stage2RadMap_ST (L_sc q').1
    have hrm : z' = euc2ToComplex_A9 (euc4ToEuc2Prod q').1 := by
      dsimp [z']; rw [stage2RadMap_ST_eq_four_thirds (by rw [hLsc_norm1 q']; linarith)]
      dsimp only [L_sc]; rw [smul_smul]; norm_num
    have hnz : ‖z'‖ = ‖(euc4ToEuc2Prod q').1‖ := by rw [hrm, LinearIsometryEquiv.norm_map]
    have hz'_pd : z' ∈ C₂.puncturedDisk := by
      have hu := oaiEuc2Iso.apply_symm_apply z'
      rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
      refine ⟨by rw [LinearIsometryEquiv.norm_map, hnz]; exact hhi, fun k => ?_⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖oaiEuc2Iso.symm z'‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖oaiEuc2Iso.symm z' - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      rw [LinearIsometryEquiv.norm_map, hnz] at htr
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    exact ⟨z', (L_sc q').2, hz'_pd, by linarith, by linarith,
      by rw [hLsc_norm2 q']; nlinarith [hRw_inj], rfl⟩
  -- Helper: `F_in q'` for `15/16 ≤ ‖u'‖ < 1, ‖v'‖ ≤ 1` lies in `S₂.toThickened.thickening \ range basis`!
  have hF_in_mem_S₂_sdiff : ∀ q' : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q').1‖ → ‖(euc4ToEuc2Prod q').1‖ < 1 →
      ‖(euc4ToEuc2Prod q').2‖ ≤ 1 →
      F_in q' ∈ S₂.toThickened.thickening \ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map := by
    intro q' hq'_lo hq'_lt hq'_v
    have h2 := hF_in_eq_base q' hq'_lo hq'_lt.le hq'_v
    have hqz : (L_sc q').1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hLsc_norm1 q']; linarith)
    have hnu : ‖‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1‖ = ‖(euc4ToEuc2Prod q').1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), stage2CollarDir_ST_norm side ori hqz, mul_one]
    let p' : StandardHandle :=
      (⟨‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1,
          mem_closedBall_zero_iff.mpr (hnu.le.trans hq'_lt.le)⟩,
       ⟨stage2NormalAdj_ST side ori s_im₁ (L_sc q').2,
          mem_closedBall_zero_iff.mpr (hAdj_le q' hq'_v)⟩)
    have hp'_mem : handleToEuc4 p' ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨p', fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖p'.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖p'.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      linarith [hnu, norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    refine ⟨by rw [h2, S₂.thickening_eq]; exact Or.inl ⟨_, hp'_mem, rfl⟩, ?_⟩
    rintro ⟨qa, hqa⟩
    rw [← S₂.agrees_b qa, h2] at hqa
    have hqa_mem : handleToEuc4 qa.1 ∈ handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos := by
      refine ⟨qa.1, fun k => ?_, rfl⟩
      have hc := punctureCenter_norm_add_radius_lt_quarter S₂.genus_pos k
      have htr : ‖qa.1.1.1‖ - ‖punctureCenter S₂.toThickened.genus k‖ ≤
          ‖qa.1.1.1 - punctureCenter S₂.toThickened.genus k‖ := norm_sub_norm_le _ _
      have h1 := mem_sphere_zero_iff_norm.mp qa.2
      linarith [norm_nonneg (punctureCenter S₂.toThickened.genus k), punctureRadius_pos S₂.genus_pos]
    have hE := S₂.injOn_base hqa_mem hp'_mem hqa
    have hn1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hE
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp qa.2] at hn1
    change (1 : ℝ) = ‖‖(euc4ToEuc2Prod q').1‖ • stage2CollarDir_ST side ori (L_sc q').1‖ at hn1
    rw [hnu] at hn1; linarith
  -- Classify every `a ∈ C₂.surface` into 3 mutually exclusive regions:
  -- R1 (Inner): `a ∉ {C₂.planeInclusion z | z ∈ C₂.puncturedDisk ∧ 45/64 ≤ ‖z‖}` → maps via `E₂_in.Ψ x_in` into `S₂.thickening`!
  -- R2 (Mid): `a = C₂.planeInclusion z` with `45/64 ≤ ‖z‖ ≤ 15/16` → maps via `F_glued (L_sc_cle.symm (z, 0))`!
  -- R3 (Outer): `a = C₂.planeInclusion z` with `15/16 < ‖z‖ ≤ 1` → maps via `F_out (L_sc_cle.symm (z, 0))`!
  have hR1_prop : ∀ a ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a) →
      ∃ x_in ∈ C₂.zeroSection, Ψ₂ (a, 0) = E₂_in.Ψ x_in ∧
        (∀ z' ∈ C₂.puncturedDisk, 15 / 16 ≤ ‖z'‖ → C₂.planeInclusion z' ≠ x_in.1) ∧
        E₂_in.Ψ x_in ∈ S₂.toThickened.thickening := by
    intro a ha hnot
    rcases C₂.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
    · have hlt : ‖z‖ < 45 / 64 := by
        by_contra hge; push Not at hge; exact hnot ⟨z, hz, hge, rfl⟩
      obtain ⟨hrm_pd, hrm_lt⟩ := hrad_mem_pd z hz hlt
      refine ⟨(C₂.planeInclusion (stage2RadMap_ST z), 0), ⟨C₂.plane_mem_surface hrm_pd, rfl⟩,
        hΨ₂_plane_lo z (C₂.puncturedDisk_subset_chart hz) (by linarith) 0, ?_,
        E₂_in.zeroSection_sub_thickening ⟨(C₂.planeInclusion (stage2RadMap_ST z), 0),
          ⟨C₂.plane_mem_surface hrm_pd, rfl⟩, rfl⟩⟩
      intro z' hz' h15 hEq
      have heq := C₂.diffeoOn_planeInclusion.injOn (C₂.puncturedDisk_subset_chart hz') (C₂.puncturedDisk_subset_chart hrm_pd) hEq
      subst heq; linarith
    · rcases hp with ⟨k, rfl⟩
      refine ⟨(C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, 0),
        ⟨C₂.torus_mem_surface ⟨k, rfl⟩ q hq, rfl⟩,
        hΨ₂_torus k q (E₂_in.puncturedTorus_sub_O_tor hq) 0, ?_,
        E₂_in.zeroSection_sub_thickening ⟨(C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q, 0),
          ⟨C₂.torus_mem_surface ⟨k, rfl⟩ q hq, rfl⟩, rfl⟩⟩
      intro z' hz' h15 hEq
      obtain ⟨x_s, hx_ann, rfl, _⟩ := C₂.exists_seam_coordinates ⟨k, rfl⟩ (C₂.puncturedDisk_subset_chart hz') (puncturedTorus_subset_chart hq) hEq
      have hdd := (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize_mem_doubleDisk hx_ann.2.le
      have hzu := oaiEuc2Iso.apply_symm_apply ((oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize x_s)
      rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hdd
      have hr := punctureRadius_pos S₂.genus_pos
      have hlt14 := punctureBall_norm_lt_quarter S₂.genus_pos k (by linarith)
      rw [LinearIsometryEquiv.norm_map] at hlt14; linarith
  -- Injectivity on R1 (comparing `x_in₁ = x_in₂` recovers `a₁ = a₂`!):
  have hR1_inj : ∀ a₁ ∈ C₂.surface, ∀ a₂ ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₁) →
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₂) →
      Ψ₂ (a₁, 0) = Ψ₂ (a₂, 0) → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ hnot₁ hnot₂ hEq
    -- Map `φ_in a`: applies `stage2RadMap_ST` to plane points (fixing `{‖z‖ ≤ 1/2}`), fixes torus points!
    have hphi_eq : ∀ a ∈ C₂.surface, (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a) →
        ∀ z ∈ C₂.puncturedDisk, C₂.planeInclusion z = a → ‖z‖ < 45 / 64 := fun a _ hnot z hz heq => by
      by_contra hge; push Not at hge; exact hnot ⟨z, hz, hge, heq⟩
    have htor_lt14 : ∀ (k : Fin S₂.toThickened.genus) (q : twoTorus) (z : ℂ),
        q ∈ puncturedTorus → z ∈ C₂.puncturedDisk →
        C₂.planeInclusion z = C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k) q →
        ‖z‖ < 1 / 4 := fun k q z hq hz heq => by
      obtain ⟨x_s, hx_ann, rfl, _⟩ := C₂.exists_seam_coordinates ⟨k, rfl⟩ (C₂.puncturedDisk_subset_chart hz) (puncturedTorus_subset_chart hq) heq
      have hdd := (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize_mem_doubleDisk hx_ann.2.le
      have hzu := oaiEuc2Iso.apply_symm_apply ((oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k).parametrize x_s)
      rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hdd
      have hr := punctureRadius_pos S₂.genus_pos
      have hlt14 := punctureBall_norm_lt_quarter S₂.genus_pos k (by linarith)
      rwa [LinearIsometryEquiv.norm_map] at hlt14
    rcases C₂.mem_surface_iff.mp ha₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, ⟨k₁, rfl⟩, q₁, hq₁, rfl⟩
    · have hz₁_lt := hphi_eq _ ha₁ hnot₁ z₁ hz₁ rfl
      obtain ⟨hrm₁_pd, _⟩ := hrad_mem_pd z₁ hz₁ hz₁_lt
      rw [hΨ₂_plane_lo z₁ (C₂.puncturedDisk_subset_chart hz₁) (by linarith) 0] at hEq
      rcases C₂.mem_surface_iff.mp ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, ⟨k₂, rfl⟩, q₂, hq₂, rfl⟩
      · have hz₂_lt := hphi_eq _ ha₂ hnot₂ z₂ hz₂ rfl
        obtain ⟨hrm₂_pd, _⟩ := hrad_mem_pd z₂ hz₂ hz₂_lt
        rw [hΨ₂_plane_lo z₂ (C₂.puncturedDisk_subset_chart hz₂) (by linarith) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection (x₁ := (C₂.planeInclusion (stage2RadMap_ST z₁), 0))
          (x₂ := (C₂.planeInclusion (stage2RadMap_ST z₂), 0))
          ⟨C₂.plane_mem_surface hrm₁_pd, rfl⟩ ⟨C₂.plane_mem_surface hrm₂_pd, rfl⟩ hEq
        have hpeq := C₂.diffeoOn_planeInclusion.injOn (C₂.puncturedDisk_subset_chart hrm₁_pd)
          (C₂.puncturedDisk_subset_chart hrm₂_pd) (congrArg Prod.fst hinj)
        rw [stage2RadMap_ST_injective hpeq]
      · rw [hΨ₂_torus k₂ q₂ (E₂_in.puncturedTorus_sub_O_tor hq₂) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection (x₁ := (C₂.planeInclusion (stage2RadMap_ST z₁), 0))
          (x₂ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₂) q₂, 0))
          ⟨C₂.plane_mem_surface hrm₁_pd, rfl⟩
          ⟨C₂.torus_mem_surface ⟨k₂, rfl⟩ q₂ hq₂, rfl⟩ hEq
        have hpeq : C₂.planeInclusion (stage2RadMap_ST z₁) =
            C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₂) q₂ :=
          congrArg Prod.fst hinj
        have hlt14 := htor_lt14 k₂ q₂ (stage2RadMap_ST z₁) hq₂ hrm₁_pd hpeq
        have hz₁_le : ‖z₁‖ ≤ 1 / 2 := by
          rw [stage2RadMap_ST_norm] at hlt14
          have hge1 := stage2RadScale_ST_ge_one ‖z₁‖
          nlinarith [norm_nonneg z₁]
        rw [stage2RadMap_ST_eq_id hz₁_le] at hpeq; exact hpeq
    · rw [hΨ₂_torus k₁ q₁ (E₂_in.puncturedTorus_sub_O_tor hq₁) 0] at hEq
      rcases C₂.mem_surface_iff.mp ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, ⟨k₂, rfl⟩, q₂, hq₂, rfl⟩
      · have hz₂_lt := hphi_eq _ ha₂ hnot₂ z₂ hz₂ rfl
        obtain ⟨hrm₂_pd, _⟩ := hrad_mem_pd z₂ hz₂ hz₂_lt
        rw [hΨ₂_plane_lo z₂ (C₂.puncturedDisk_subset_chart hz₂) (by linarith) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection
          (x₁ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₁) q₁, 0))
          (x₂ := (C₂.planeInclusion (stage2RadMap_ST z₂), 0))
          ⟨C₂.torus_mem_surface ⟨k₁, rfl⟩ q₁ hq₁, rfl⟩
          ⟨C₂.plane_mem_surface hrm₂_pd, rfl⟩ hEq
        have hpeq : C₂.planeInclusion (stage2RadMap_ST z₂) =
            C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₁) q₁ :=
          (congrArg Prod.fst hinj).symm
        have hlt14 := htor_lt14 k₁ q₁ (stage2RadMap_ST z₂) hq₁ hrm₂_pd hpeq
        have hz₂_le : ‖z₂‖ ≤ 1 / 2 := by
          rw [stage2RadMap_ST_norm] at hlt14
          have hge1 := stage2RadScale_ST_ge_one ‖z₂‖
          nlinarith [norm_nonneg z₂]
        rw [stage2RadMap_ST_eq_id hz₂_le] at hpeq; exact hpeq.symm
      · rw [hΨ₂_torus k₂ q₂ (E₂_in.puncturedTorus_sub_O_tor hq₂) 0] at hEq
        have hinj := E₂_in.injOn_zeroSection
          (x₁ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₁) q₁, 0))
          (x₂ := (C₂.torusInclusion (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) k₂) q₂, 0))
          ⟨C₂.torus_mem_surface ⟨k₁, rfl⟩ q₁ hq₁, rfl⟩
          ⟨C₂.torus_mem_surface ⟨k₂, rfl⟩ q₂ hq₂, rfl⟩ hEq
        exact congrArg Prod.fst hinj
  -- Cross-disjointness helpers between R1, R2 (`45/64 ≤ ‖z‖ ≤ 15/16`), R3 (`15/16 < ‖z‖ ≤ 1`):
  have hR1_disj_R2 : ∀ a₁ ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₁) →
      ∀ z₂ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₂‖ → ‖z₂‖ ≤ 15 / 16 →
      Ψ₂ (a₁, 0) ≠ Ψ₂ (C₂.planeInclusion z₂, 0) := by
    intro a₁ ha₁ hnot₁ z₂ hz₂ h2lo h2hi hEq
    obtain ⟨x_in, hx_in, hΨ1, hne_hi, hx_th⟩ := hR1_prop a₁ ha₁ hnot₁
    rw [hΨ1, hΨ₂_plane_mid_all z₂ (C₂.puncturedDisk_subset_chart hz₂) h2lo h2hi 0 (by simp [hRw_pos.le])] at hEq
    by_cases h34 : ‖z₂‖ < 3 / 4
    · have hmem := hFg_in_img (L_sc_cle.symm (z₂, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; linarith)
        (by have h := hLsc_symm_norm2 (z₂, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
      obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hmem
      obtain ⟨z', w', hz'_pd, hz'lo, _, hw'_inj, hFin_eq⟩ := hF_in_as_E₂ q' hq'lo hq'lt.le hq'v
      have hEq' : E₂_in.Ψ x_in = E₂_in.Ψ (C₂.planeInclusion z', w') := by rw [hEq, ← hq'eq, hFin_eq]
      have hx_eq := hE₂_inj_thick ⟨hx_in.1, by rw [hx_in.2]; exact mem_closedBall_self hRinj_pos.le⟩
        ⟨C₂.plane_mem_surface hz'_pd, mem_closedBall_zero_iff.mpr hw'_inj⟩ hEq'
      exact hne_hi z' hz'_pd hz'lo (congrArg Prod.fst hx_eq).symm
    · push Not at h34
      have hmem := hFg_out_img (L_sc_cle.symm (z₂, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
        (by rw [hLsc_symm_norm2]; simp)
      obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hmem
      by_cases h1 : ‖(euc4ToEuc2Prod q').1‖ = 1
      · rw [← hSeam q' h1 hq'v] at hq'eq
        obtain ⟨z', w', hz'_pd, hz'lo, _, hw'_inj, hFin_eq⟩ := hF_in_as_E₂ q' (by linarith) h1.le hq'v
        have hEq' : E₂_in.Ψ x_in = E₂_in.Ψ (C₂.planeInclusion z', w') := by rw [hEq, ← hq'eq, hFin_eq]
        have hx_eq := hE₂_inj_thick ⟨hx_in.1, by rw [hx_in.2]; exact mem_closedBall_self hRinj_pos.le⟩
          ⟨C₂.plane_mem_surface hz'_pd, mem_closedBall_zero_iff.mpr hw'_inj⟩ hEq'
        exact hne_hi z' hz'_pd hz'lo (congrArg Prod.fst hx_eq).symm
      · have h1lt : 1 < ‖(euc4ToEuc2Prod q').1‖ := lt_of_le_of_ne hq'lo (Ne.symm h1)
        exact hF_out_not_S₂ q' h1lt (by dsimp [r_hi_glue] at hq'hi; linarith) hq'v (hq'eq ▸ hEq ▸ hx_th)
  have hR1_disj_R3 : ∀ a₁ ∈ C₂.surface,
      (¬ ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a₁) →
      ∀ z₂ ∈ C₂.puncturedDisk, 15 / 16 < ‖z₂‖ →
      Ψ₂ (a₁, 0) ≠ Ψ₂ (C₂.planeInclusion z₂, 0) := by
    intro a₁ ha₁ hnot₁ z₂ hz₂ h2gt hEq
    obtain ⟨x_in, _, hΨ1, _, hx_th⟩ := hR1_prop a₁ ha₁ hnot₁
    rw [hΨ1, hΨ₂_plane_outer z₂ (C₂.puncturedDisk_subset_chart hz₂) (hr_cut_hi_lt.trans h2gt) 0] at hEq
    have hinv : L_sc (L_sc_cle.symm (z₂, 0)) = (z₂, 0) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    have hfo_eq : F_out (L_sc_cle.symm (z₂, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z₂, 0)) := by
      dsimp only [F_out]; rw [hinv]
    exact hF_out_not_S₂ (L_sc_cle.symm (z₂, 0))
      (by rw [hLsc_symm_norm1]; linarith)
      (by rw [hLsc_symm_norm1]; linarith [mem_closedUnitDisk_iff.mp hz₂.1])
      (by rw [hLsc_symm_norm2]; simp) (hfo_eq ▸ hEq ▸ hx_th)
  have hR2_disj_R3 : ∀ z₁ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₁‖ → ‖z₁‖ ≤ 15 / 16 →
      ∀ z₂ ∈ C₂.puncturedDisk, 15 / 16 < ‖z₂‖ →
      Ψ₂ (C₂.planeInclusion z₁, 0) ≠ Ψ₂ (C₂.planeInclusion z₂, 0) := by
    intro z₁ hz₁ h1lo h1hi z₂ hz₂ h2gt hEq
    rw [hΨ₂_plane_mid_all z₁ (C₂.puncturedDisk_subset_chart hz₁) h1lo h1hi 0 (by simp [hRw_pos.le]),
      hΨ₂_plane_outer z₂ (C₂.puncturedDisk_subset_chart hz₂) (hr_cut_hi_lt.trans h2gt) 0] at hEq
    have hinv : L_sc (L_sc_cle.symm (z₂, 0)) = (z₂, 0) := by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]
    have hfo_eq : F_out (L_sc_cle.symm (z₂, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z₂, 0)) := by
      dsimp only [F_out]; rw [hinv]
    rw [← hfo_eq] at hEq
    by_cases h34 : ‖z₁‖ < 3 / 4
    · have hmem := hFg_in_img (L_sc_cle.symm (z₁, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; linarith)
        (by have h := hLsc_symm_norm2 (z₁, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
      obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hmem
      have hth := (hF_in_mem_S₂_sdiff q' hq'lo hq'lt hq'v).1
      exact hF_out_not_S₂ (L_sc_cle.symm (z₂, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; linarith [mem_closedUnitDisk_iff.mp hz₂.1])
        (by rw [hLsc_symm_norm2]; simp) (hEq ▸ hq'eq ▸ hth)
    · push Not at h34
      have hmem := hFg_out_img (L_sc_cle.symm (z₁, 0))
        (by rw [hLsc_symm_norm1]; linarith)
        (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
        (by rw [hLsc_symm_norm2]; simp)
      obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hmem
      have hEq_fo : F_out q' = F_out (L_sc_cle.symm (z₂, 0)) := hq'eq.trans hEq
      have hq'_eq := hF_out_inj
        ⟨hq'lo, by dsimp [r_hi_glue, r_hi] at hq'hi ⊢; linarith, hq'v⟩
        ⟨by rw [hLsc_symm_norm1]; linarith,
         by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith [mem_closedUnitDisk_iff.mp hz₂.1],
         by rw [hLsc_symm_norm2]; simp⟩
        hEq_fo
      have hn1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hq'_eq
      rw [hLsc_symm_norm1] at hn1
      dsimp [r_hi_glue] at hq'hi; linarith
  -- Global injectivity on `C₂.zeroSection`:
  have hinj₂ : InjOn Ψ₂ C₂.zeroSection := by
    rintro ⟨a₁, w₁⟩ ⟨ha₁, rfl⟩ ⟨a₂, w₂⟩ ⟨ha₂, rfl⟩ hEq
    refine Prod.ext ?_ rfl
    by_cases h1 : ∃ z₁ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₁‖ ∧ C₂.planeInclusion z₁ = a₁
    · obtain ⟨z₁, hz₁, h1lo, rfl⟩ := h1
      by_cases h2 : ∃ z₂ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₂‖ ∧ C₂.planeInclusion z₂ = a₂
      · obtain ⟨z₂, hz₂, h2lo, rfl⟩ := h2
        by_cases h1hi : ‖z₁‖ ≤ 15 / 16
        · by_cases h2hi : ‖z₂‖ ≤ 15 / 16
          · rw [hΨ₂_plane_mid_all z₁ (C₂.puncturedDisk_subset_chart hz₁) h1lo h1hi 0 (by simp [hRw_pos.le]),
              hΨ₂_plane_mid_all z₂ (C₂.puncturedDisk_subset_chart hz₂) h2lo h2hi 0 (by simp [hRw_pos.le])] at hEq
            have hq1 : L_sc_cle.symm (z₁, 0) ∈ W_glued := hWg_sub
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
               by rw [hLsc_symm_norm2]; simp⟩
            have hq2 : L_sc_cle.symm (z₂, 0) ∈ W_glued := hWg_sub
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith,
               by rw [hLsc_symm_norm2]; simp⟩
            have hzeq : z₁ = z₂ := congrArg Prod.fst (L_sc_cle.symm.injective (hFg_inj hq1 hq2 hEq))
            exact congrArg C₂.planeInclusion hzeq
          · push Not at h2hi
            exact absurd hEq (hR2_disj_R3 z₁ hz₁ h1lo h1hi z₂ hz₂ h2hi)
        · push Not at h1hi
          by_cases h2hi : ‖z₂‖ ≤ 15 / 16
          · exact absurd hEq.symm (hR2_disj_R3 z₂ hz₂ h2lo h2hi z₁ hz₁ h1hi)
          · push Not at h2hi
            rw [hΨ₂_plane_outer z₁ (C₂.puncturedDisk_subset_chart hz₁) (hr_cut_hi_lt.trans h1hi) 0,
              hΨ₂_plane_outer z₂ (C₂.puncturedDisk_subset_chart hz₂) (hr_cut_hi_lt.trans h2hi) 0] at hEq
            have hfo (z : ℂ) : F_out (L_sc_cle.symm (z, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, 0)) := by
              dsimp only [F_out]; rw [show L_sc (L_sc_cle.symm (z, 0)) = (z, 0) by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]]
            rw [← hfo z₁, ← hfo z₂] at hEq
            have hqeq := hF_out_inj
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith [mem_closedUnitDisk_iff.mp hz₁.1],
               by rw [hLsc_symm_norm2]; simp⟩
              ⟨by rw [hLsc_symm_norm1]; linarith,
               by rw [hLsc_symm_norm1]; dsimp [r_hi]; linarith [mem_closedUnitDisk_iff.mp hz₂.1],
               by rw [hLsc_symm_norm2]; simp⟩ hEq
            have hzeq : z₁ = z₂ := congrArg Prod.fst (L_sc_cle.symm.injective hqeq)
            exact congrArg C₂.planeInclusion hzeq
      · by_cases h1hi : ‖z₁‖ ≤ 15 / 16
        · exact absurd hEq.symm (hR1_disj_R2 a₂ ha₂ h2 z₁ hz₁ h1lo h1hi)
        · push Not at h1hi
          exact absurd hEq.symm (hR1_disj_R3 a₂ ha₂ h2 z₁ hz₁ h1hi)
    · by_cases h2 : ∃ z₂ ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z₂‖ ∧ C₂.planeInclusion z₂ = a₂
      · obtain ⟨z₂, hz₂, h2lo, rfl⟩ := h2
        by_cases h2hi : ‖z₂‖ ≤ 15 / 16
        · exact absurd hEq (hR1_disj_R2 a₁ ha₁ h1 z₂ hz₂ h2lo h2hi)
        · push Not at h2hi
          exact absurd hEq (hR1_disj_R3 a₁ ha₁ h1 z₂ hz₂ h2hi)
      · exact hR1_inj a₁ ha₁ a₂ ha₂ h1 h2 hEq
  -- Package `E₂ : IntrinsicStageAtlas_ST S₂ (1/8) _ _ s_im₂`:
  let E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) s_im₂ :=
    { Ψ := Ψ₂
      oriPos := E₂_in.oriPos
      δ_seam := E₂_in.δ_seam
      δ_seam_pos := E₂_in.δ_seam_pos
      δ_seam_lt := E₂_in.δ_seam_lt
      O_base := O_base₂
      O_tor := E₂_in.O_tor
      R_dom := R_w
      R_dom_pos := hRw_pos
      open_O_base := hObase₂_open
      open_O_tor := E₂_in.open_O_tor
      puncturedDisk_sub_O_base := hpd_sub_Obase₂
      O_base_sub_chart := hObase₂_sub
      puncturedTorus_sub_O_tor := E₂_in.puncturedTorus_sub_O_tor
      O_tor_sub_chart := E₂_in.O_tor_sub_chart
      base_smooth := by
        intro q hq
        have h := (hbase_reg₂ (oaiEuc4ToComplex_A9 q) hq).1
        simpa using h.contMDiffWithinAt
      base_bij := fun p hp => (hbase_reg₂ p hp).2
      torus_smooth := htor_smooth₂
      torus_bij := htor_bij₂
      torus_away_from_seam_eq := fun k q hq hnot w hw => by
        rw [hΨ₂_torus k q hq w]
        exact E₂_in.torus_away_from_seam_eq k q hq hnot w (ball_subset_ball hRw_dom.le hw)
      zeroSection_torus_or_seam := fun k q hq hnot => by
        obtain ⟨θφ, v, h1, h2, h3, h4, h5⟩ := E₂_in.zeroSection_torus_or_seam k q hq hnot
        refine ⟨θφ, v, h1, h2, h3, h4, ?_⟩
        rw [hΨ₂_torus k q (E₂_in.puncturedTorus_sub_O_tor hq) 0]; exact h5
      injOn_zeroSection := hinj₂ }
  -- Helper: `E₁.Ψ '' C₁.zeroSection` avoids every `S₁.torusMap j (torusThickMap θφ v)` with `1 < dist²` and `v ≠ 0`!
  have hE₁_avoids_torus : ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D →
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 → v ≠ 0 →
      S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∉ E₁.Ψ '' C₁.zeroSection := by
    intro θφ v hθφ hdist hv hvn ⟨y, ⟨hy_surf, hy_w⟩, hy_eq⟩
    rcases y with ⟨b, w⟩; dsimp only at hy_w; subst hy_w
    rcases C₁.mem_surface_iff.mp hy_surf with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, ⟨k₁, rfl⟩, q₁, hq₁, rfl⟩
    · exact hE₁_base_disj z₁ hz₁ θφ v hθφ hdist hv hvn hy_eq
    · by_cases hseam : q₁ ∈ diskInTorus '' unitCircleSet
      · obtain ⟨u, hu, rfl⟩ := hseam
        have hu1 : ‖u‖ = 1 := mem_unitCircleSet.mp hu
        have hinv1 : ‖sphereInversion u‖ = 1 := by rw [norm_inversion, hu1, inv_one]
        have hopen : sphereInversion u ∈ openSeamAnnulus := ⟨by linarith, by linarith⟩
        have hpd : (oaiHandleSite_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) k₁).parametrize (sphereInversion u) ∈ C₁.puncturedDisk :=
          C₁.circle_mem_puncturedDisk ⟨k₁, rfl⟩ (mem_unitCircleSet.mpr hinv1)
        have hglue := C₁.seam_identification ⟨k₁, rfl⟩ hopen
        rw [inversion_inversion] at hglue
        rw [← hglue] at hy_eq
        exact hE₁_base_disj _ hpd θφ v hθφ hdist hv hvn hy_eq
      · obtain ⟨θφ₁, v₁, hθφ₁, _, hv₁, hcond, hEq₁⟩ := E₁.zeroSection_torus_or_seam k₁ q₁ hq₁ hseam
        rw [hEq₁] at hy_eq
        have hmem_t : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
          ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩
        have hmem_t₁ : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
          ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθφ₁, mem_univ _⟩, rfl⟩
        by_cases hkj : k₁ = j
        · subst hkj
          have htt := S₁.injOn_torus k₁ hmem_t₁ hmem_t hy_eq
          have hr₁ := torusThickInv_recover_ST (θ := θφ₁.1.1) (φ := θφ₁.2.1) (v := v₁)
            (mem_sphere_zero_iff_norm.mp θφ₁.1.2)
            (mem_sphere_zero_iff_norm.mp θφ₁.2.2) (by linarith)
          have hr := torusThickInv_recover_ST (θ := θφ.1.1) (φ := θφ.2.1) (v := v)
            (mem_sphere_zero_iff_norm.mp θφ.1.2)
            (mem_sphere_zero_iff_norm.mp θφ.2.2) (by linarith)
          have hθ_eq : θφ₁.1.1 = θφ.1.1 := by
            have := congrArg torusThickInvTheta htt; rwa [hr₁.2.1, hr.2.1] at this
          have hφ_eq : θφ₁.2.1 = θφ.2.1 := by
            have := congrArg torusThickInvPhi htt; rwa [hr₁.2.2.1, hr.2.2.1] at this
          have hv_eq : v₁ = v := by
            have := congrArg torusThickInvV htt; rwa [hr₁.2.2.2, hr.2.2.2] at this
          rcases hcond with hv0 | hdist_le
          · exact hvn (hv_eq ▸ hv0)
          · rw [hθ_eq, hφ_eq] at hdist_le; linarith
        · exact Set.disjoint_left.mp (S₁.torus_pw_disjoint hkj)
            ⟨_, hmem_t₁, rfl⟩ ⟨_, hmem_t, hy_eq.symm⟩
  -- Deduce `Disjoint (E₁.Ψ '' C₁.zeroSection) S₂.toThickened.thickening`!
  have hE₁_disj_all_S₂ : Disjoint (E₁.Ψ '' C₁.zeroSection) S₂.toThickened.thickening := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases hb : x ∈ Set.range (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j).map
    · obtain ⟨qa, rfl⟩ := hb
      rw [torusBasis_eq_ST S₁ j f qa] at hx1
      obtain ⟨θφ, v, h1, h2, h3, h4, h5⟩ := torusBasisMap_ST_torus_prop f qa
      rw [h5] at hx1
      exact hE₁_avoids_torus θφ v h1 h2 h3 h4 hx1
    · exact Set.disjoint_left.mp hE₁_disj_S₂ hx1 ⟨hx2, hb⟩
  -- Interior classification lemma for `x ∈ C₂.interior ×ˢ {0}`:
  have hInt_class : ∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
      E₂.Ψ x ∈ S₂.toThickened.thickening ∨
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
        E₂.Ψ x = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    rintro ⟨a, w⟩ ⟨ha_int, hw⟩
    rw [mem_singleton_iff] at hw; subst hw
    have ha : a ∈ C₂.surface := ha_int.1
    by_cases h1 : ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a
    · obtain ⟨z, hz, hlo, rfl⟩ := h1
      have hz_lt1 : ‖z‖ < 1 := (C₂.planeInclusion_mem_interior_iff (C₂.puncturedDisk_subset_chart hz)).mp ha_int
      by_cases hhi : ‖z‖ ≤ 15 / 16
      · dsimp only [E₂]
        rw [hΨ₂_plane_mid_all z (C₂.puncturedDisk_subset_chart hz) hlo hhi 0 (by simp [hRw_pos.le])]
        by_cases h34 : ‖z‖ < 3 / 4
        · left
          obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hFg_in_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; linarith)
            (by have h := hLsc_symm_norm2 (z, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
          rw [← hq'eq]; exact (hF_in_mem_S₂_sdiff q' hq'lo hq'lt hq'v).1
        · push Not at h34
          right
          obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hFg_out_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
            (by rw [hLsc_symm_norm2]; simp)
          rw [← hq'eq]
          exact hF_out_torus_prop q' hq'lo (by dsimp [r_hi_glue] at hq'hi; linarith) hq'v
      · push Not at hhi
        right
        change ∃ θφ v, _ ∧ _ ∧ _ ∧ _ ∧ Ψ₂ (C₂.planeInclusion z, 0) = _
        rw [hΨ₂_plane_outer z (C₂.puncturedDisk_subset_chart hz) (hr_cut_hi_lt.trans hhi) 0]
        have hfo : F_out (L_sc_cle.symm (z, 0)) = S₁.torusMap j (stage2CollarH_ST side ori s_im₁ (z, 0)) := by
          dsimp only [F_out]; rw [show L_sc (L_sc_cle.symm (z, 0)) = (z, 0) by rw [← hLsc_eq, L_sc_cle.apply_symm_apply]]
        rw [← hfo]
        exact hF_out_torus_prop (L_sc_cle.symm (z, 0))
          (by rw [hLsc_symm_norm1]; linarith)
          (by rw [hLsc_symm_norm1]; linarith)
          (by rw [hLsc_symm_norm2]; simp)
    · left
      obtain ⟨x_in, _, hΨ1, _, hx_th⟩ := hR1_prop a ha h1
      change Ψ₂ (a, 0) ∈ S₂.toThickened.thickening
      rwa [hΨ1]
  -- Assemble all 4 conclusions of `exists_stage2_atlas_ST`!
  refine ⟨E₂, ?_, ?_, ?_, hInt_class⟩
  · -- 1. Outer germ match: `E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart p_j f 1`
    have h1 := atlas_outletChart_eventuallyEq_collarH_ST E₁ j f
    have hU_open : IsOpen ((C₂.planeChartSource ∩ {z : ℂ | r_cut_hi < ‖z‖}) ×ˢ (univ : Set ℂ)) :=
      (C₂.open_planeChartSource.inter (isOpen_lt continuous_const continuous_norm)).prod isOpen_univ
    have hU_sub : attachingCircle ⊆ (C₂.planeChartSource ∩ {z : ℂ | r_cut_hi < ‖z‖}) ×ˢ (univ : Set ℂ) := by
      rintro ⟨z, w⟩ hp
      rw [attachingCircle_iff] at hp
      refine ⟨⟨C₂.puncturedDisk_subset_chart (C₂.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr hp.1)), ?_⟩, trivial⟩
      change r_cut_hi < ‖z‖; linarith
    have h2 : (E₂.Ψ ∘ C₂.thickenedBase) =ᶠ[𝓝ˢ attachingCircle]
        (S₁.torusMap j ∘ stage2CollarH_ST side ori s_im₁) :=
      Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hU_sub) fun p hp =>
        hΨ₂_plane_outer p.1 hp.1.1 hp.1.2 p.2
    exact h2.trans h1.symm
  · -- 2. `E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D`
    rintro _ ⟨⟨a, w⟩, ⟨ha, rfl⟩, rfl⟩
    by_cases h1 : ∃ z ∈ C₂.puncturedDisk, 45 / 64 ≤ ‖z‖ ∧ C₂.planeInclusion z = a
    · obtain ⟨z, hz, hlo, rfl⟩ := h1
      by_cases hhi : ‖z‖ ≤ 15 / 16
      · change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
        rw [hΨ₂_plane_mid_all z (C₂.puncturedDisk_subset_chart hz) hlo hhi 0 (by simp [hRw_pos.le])]
        by_cases h34 : ‖z‖ < 3 / 4
        · left
          obtain ⟨q', ⟨hq'lo, hq'lt, hq'v⟩, hq'eq⟩ := hFg_in_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; linarith)
            (by have h := hLsc_symm_norm2 (z, 0); simp only [norm_zero, mul_zero] at h; exact norm_eq_zero.mp h)
          rw [← hq'eq]; exact (hF_in_mem_S₂_sdiff q' hq'lo hq'lt hq'v).1
        · push Not at h34
          right
          obtain ⟨q', ⟨hq'lo, hq'hi, hq'v⟩, hq'eq⟩ := hFg_out_img (L_sc_cle.symm (z, 0))
            (by rw [hLsc_symm_norm1]; linarith)
            (by rw [hLsc_symm_norm1]; dsimp [r_hi_glue]; linarith)
            (by rw [hLsc_symm_norm2]; simp)
          rw [← hq'eq]
          exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
            (by rw [hLsc_norm1 q']; linarith)
            (by rw [hLsc_norm1 q']; dsimp [r_hi_glue] at hq'hi; linarith)
            ((Complex.abs_re_le_norm _).trans_lt (by rw [hLsc_norm2 q']; nlinarith))
            ((Complex.abs_im_le_norm _).trans (by rw [hLsc_norm2 q']; nlinarith)), rfl⟩
      · push Not at hhi
        right
        change Ψ₂ (C₂.planeInclusion z, 0) ∈ _
        rw [hΨ₂_plane_outer z (C₂.puncturedDisk_subset_chart hz) (hr_cut_hi_lt.trans hhi) 0]
        exact ⟨_, stage2CollarH_ST_mem_modelPuncturedTorus4D side ori s_im₁
          (by linarith) (by linarith [mem_closedUnitDisk_iff.mp hz.1]) (by simp) (by simp), rfl⟩
    · left
      obtain ⟨x_in, _, hΨ1, _, hx_th⟩ := hR1_prop a ha h1
      change Ψ₂ (a, 0) ∈ S₂.toThickened.thickening
      rwa [hΨ1]
  · -- 3. `Disjoint (E₂.Ψ '' (C₂.interior ×ˢ {0})) (E₁.Ψ '' C₁.zeroSection)`
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx1
    rcases hInt_class x hx with hS₂ | ⟨θφ, v, hθφ, hdist, hv, hsign, hEq⟩
    · exact Set.disjoint_left.mp hE₁_disj_all_S₂ hx1 hS₂
    · have hvn : v ≠ 0 := by
        intro h0; rw [h0] at hsign
        simp only [PiLp.zero_apply] at hsign
        split_ifs at hsign <;> linarith
      exact hE₁_avoids_torus θφ v hθφ hdist hv hvn (hEq ▸ hx1)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.pullback_by_oai_framedSurface_ST
#print axioms Poincare4DModern.Core.exists_stage2_atlas_ST
