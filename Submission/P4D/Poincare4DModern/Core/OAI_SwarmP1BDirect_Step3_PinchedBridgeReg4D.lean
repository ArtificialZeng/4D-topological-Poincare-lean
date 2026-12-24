import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CollarBridge4D
import Submission.P4D.Poincare4DModern.Core.OAI_A9_IntrinsicStage4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4B1: Signed Pinched Torus Regularity, Collar Twist & Exit Bounds

Completes the Euclidean differential-topology bridge needed by `OAIStageToSmoothModel4D`:
1. **`p1bStep3_oaiTorusPinchedMapSigned`**: signed-normal variant (`|sgn| = 1`) of
   `p1bStep3_oaiTorusPinchedMap`, matching BOTH `torusBasisAMap` (sign `sgn`) and
   `torusBasisBMap` (sign `-sgn`) AND the interior puncture seam verbatim!
2. **`p1bStep3_oaiTorusPinchedMapSigned_localLift`**: at EVERY `z₀ ∈ torusThickOpenDom`,
   produces a local `C^∞` lift `L : Euc4 → complexTwoSpace` with `Bijective (fderiv ℝ L z₀)`
   satisfying `Prod.map torusParam id ∘ L =ᶠ[𝓝 z₀] p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn`!
3. **`p1bStep3_collarTwist` & `p1bStep3_collarTwistEuc4`**: global `C^∞` norm-preserving
   diffeomorphism equal to `id` on `{‖u‖ ≤ 1 - η / 2}` (protecting arbitrary interior site disks!)
   and matching `p1bStep3_pinchBridgeCircle lam` on `{‖u‖ ≥ 1 - η / 8}`.
4. **`p1bStep3_polarCollarMap_exit_norm_gt`**: proves the exact algebraic exit inequality
   `ρ < ‖(u.outletCoordinates (p1bStep3_polarCollarMap η ρ sgn (u, v))).2‖` for ALL
   `1 - η / 8 ≤ ‖u‖ < 1`, ensuring zero interior overlap between child and parent stages!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Signed Pinched Torus Map & Local `torusParam` Regularity -/

section SignedPinchedTorus

/-- Normal-fiber sign reflection `w ↦ ⟨w.re, sgn * w.im⟩` (`|sgn| = 1`). -/
def p1bStep3_normalSign (sgn : ℝ) (w : ℂ) : ℂ :=
  ⟨w.re, sgn * w.im⟩

lemma p1bStep3_normalSign_sq {sgn : ℝ} (hsgn : |sgn| = 1) : sgn * sgn = 1 := by
  have h : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
  linarith [sq sgn]

lemma p1bStep3_normalSign_invol {sgn : ℝ} (hsgn : |sgn| = 1) (w : ℂ) :
    p1bStep3_normalSign sgn (p1bStep3_normalSign sgn w) = w := by
  apply Complex.ext
  · rfl
  · change sgn * (sgn * w.im) = w.im
    rw [← mul_assoc, p1bStep3_normalSign_sq hsgn, one_mul]

lemma p1bStep3_normalSign_norm {sgn : ℝ} (hsgn : |sgn| = 1) (w : ℂ) :
    ‖p1bStep3_normalSign sgn w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  have hsq := p1bStep3_normalSign_sq hsgn
  dsimp only [p1bStep3_normalSign]
  calc w.re * w.re + sgn * w.im * (sgn * w.im)
      = w.re * w.re + (sgn * sgn) * (w.im * w.im) := by ring
    _ = w.re * w.re + w.im * w.im := by rw [hsq, one_mul]

/-- Continuous `ℝ`-linear equivalence for `p1bStep3_normalSign sgn`. -/
def p1bStep3_normalSignCLE {sgn : ℝ} (hsgn : |sgn| = 1) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := p1bStep3_normalSign sgn
      map_add' := fun a b => Complex.ext rfl (by change sgn * (a.im + b.im) = sgn * a.im + sgn * b.im; ring)
      map_smul' := fun r a => Complex.ext (by simp [p1bStep3_normalSign]) (by simp [p1bStep3_normalSign]; ring)
      invFun := p1bStep3_normalSign sgn
      left_inv := p1bStep3_normalSign_invol hsgn
      right_inv := p1bStep3_normalSign_invol hsgn }

lemma p1bStep3_normalSign_contDiff (sgn : ℝ) : ContDiff ℝ ∞ (p1bStep3_normalSign sgn) := by
  have heq : p1bStep3_normalSign sgn = fun w : ℂ =>
      Complex.ofRealCLM (Complex.reCLM w) + (Complex.ofRealCLM (sgn * Complex.imCLM w)) * Complex.I := by
    funext w; apply Complex.ext <;> simp [p1bStep3_normalSign]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul contDiff_const)

/-- Signed-normal pinched inverse torus map `torusThickOpenDom → twoTorus × ℂ`. -/
def p1bStep3_oaiTorusPinchedMapSigned (lam ρ sgn : ℝ) (z : Euc4) : twoTorus × ℂ :=
  ((p1bStep3_oaiTorusPinchedMap lam ρ z).1, p1bStep3_normalSign sgn (p1bStep3_oaiTorusPinchedMap lam ρ z).2)

lemma p1bStep3_oaiTorusPinchedMapSigned_injOn {lam ρ sgn : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) :
    Set.InjOn (p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn) modelPuncturedTorus4D := by
  intro z₁ hz₁ z₂ hz₂ hEq
  apply p1bStep3_oaiTorusPinchedMap_injOn hlam0 hlam1 hρ0 hz₁ hz₂
  have h1 := congrArg Prod.fst hEq
  refine Prod.ext h1 ?_
  have h2 := congrArg (fun p : twoTorus × ℂ => p1bStep3_normalSign sgn p.2) hEq
  simpa only [p1bStep3_oaiTorusPinchedMapSigned, p1bStep3_normalSign_invol hsgn] using h2

lemma p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus {lam ρ sgn : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPunctured2D) (v : ClosedD2) :
    (p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn (torusThickMap q.1.1 q.2.1 v.1)).1 ∈ puncturedTorus :=
  p1bStep3_oaiTorusPinchedMap_mem_puncturedTorus (ρ := ρ) hlam0 hlam1 hq v

lemma p1bStep3_oaiTorusPinchedMapSigned_seam (lam ρ sgn : ℝ) {u v : Euc 2}
    (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) :
    let q : Euc 2 := (1 / 4 : ℝ) • u
    have hq : ‖q‖ < 1 := by
      dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hu]; norm_num
    let sp := chordPairA3 q hq
    p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn (torusThickMap sp.1.1 sp.2.1 v) =
      (diskInTorus (euc2ToComplex_A9 u), ⟨ρ * v 0, sgn * (ρ * v 1)⟩) := by
  intro q hq sp
  unfold p1bStep3_oaiTorusPinchedMapSigned
  rw [p1bStep3_oaiTorusPinchedMap_seam lam ρ hu hv]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp [p1bStep3_normalSign, euc2ToComplex_A9]
  · simp [p1bStep3_normalSign, euc2ToComplex_A9]

lemma p1bStep3_oaiTorusPinchedMapSigned_basisA {η ρ sgn : ℝ} (hη0 : 0 < η)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi)) (p : attachingRegion) :
    let lam := 2 * Real.pi * ρ
    let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
    p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn (torusBasisAMap p) =
      TorusFactor.first.outletCoordinates
        (p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u', p.1.2.1))) := by
  intro lam u'
  have h1 := p1bStep3_oaiTorusPinchedMap_basisA hη0 hρ0 hρ_le p
  have hu'_norm : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.mp
    (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).2
  unfold p1bStep3_oaiTorusPinchedMapSigned
  rw [h1, p1bStep3_polarCollarMap_at_bdy hη0 u' p.1.2.1 hu'_norm,
    p1bStep3_polarCollarMap_at_bdy hη0 u' p.1.2.1 hu'_norm]
  unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
  dsimp only [id_eq]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp [p1bStep3_normalSign, toComplex]
  · simp [p1bStep3_normalSign, toComplex]

lemma p1bStep3_oaiTorusPinchedMapSigned_basisB {η ρ sgn : ℝ} (hη0 : 0 < η)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi)) (p : attachingRegion) :
    let lam := 2 * Real.pi * ρ
    let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
    p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn (torusBasisBMap p) =
      TorusFactor.second.outletCoordinates
        (p1bStep3_polarCollarMap η ρ (-sgn) (euc2ProdToEuc4 (u', p.1.2.1))) := by
  intro lam u'
  have h1 := p1bStep3_oaiTorusPinchedMap_basisB hη0 hρ0 hρ_le p
  have hu'_norm : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.mp
    (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).2
  unfold p1bStep3_oaiTorusPinchedMapSigned
  rw [h1, p1bStep3_polarCollarMap_at_bdy hη0 u' p.1.2.1 hu'_norm,
    p1bStep3_polarCollarMap_at_bdy hη0 u' p.1.2.1 hu'_norm]
  unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
  dsimp only [Prod.swap]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp [p1bStep3_normalSign, toComplex]
  · simp [p1bStep3_normalSign, toComplex]

/-- Wide-range left inverse of `torusThickMap` on `{|v 0| < 2 ∧ |v 1| < 2}` (covers all of `torusThickOpenDom`). -/
lemma p1bStep3_torusThickInv_leftInverse_wide {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [hn1]; unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi
    rw [hn2]; unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i; unfold torusThickInvV; rw [hn1, hn2]; fin_cases i <;> simp

/-- Local `C^∞` angle chart `ℂ → ℝ` centered at `circleParam α₀`. -/
private def p1bStep3_localAngle (α₀ : ℝ) (w : ℂ) : ℝ :=
  let q := w * (circleParam (-α₀)).val
  α₀ + (1 / (2 * Real.pi)) * Real.arctan (q.im / q.re)

private lemma p1bStep3_localAngle_contDiffAt {α₀ : ℝ} {w : ℂ}
    (hre : 0 < (w * (circleParam (-α₀)).val).re) :
    ContDiffAt ℝ ∞ (p1bStep3_localAngle α₀) w := by
  have hq : ContDiff ℝ ∞ (fun z : ℂ => z * (circleParam (-α₀)).val) := contDiff_id.mul contDiff_const
  have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ => (z * (circleParam (-α₀)).val).im / (z * (circleParam (-α₀)).val).re) w :=
    (Complex.imCLM.contDiff.comp hq).contDiffAt.div (Complex.reCLM.contDiff.comp hq).contDiffAt hre.ne'
  exact contDiffAt_const.add (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp w hdiv))

private lemma p1bStep3_circleParam_localAngle {α₀ : ℝ} {w : ℂ} (hw : ‖w‖ = 1)
    (hre : 0 < (w * (circleParam (-α₀)).val).re) :
    (circleParam (p1bStep3_localAngle α₀ w)).val = w := by
  set q := w * (circleParam (-α₀)).val
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_mul, hw, mem_sphere_zero_iff_norm.mp (circleParam (-α₀)).2, mul_one]
  have hq_sq : q.re ^ 2 + q.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq q
    rw [Complex.normSq_apply, hq_norm, one_pow] at h1
    linarith [sq q.re, sq q.im]
  set φ := Real.arctan (q.im / q.re)
  have hrad_pos : 0 < Real.sqrt (1 + (q.im / q.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrad_eq : Real.sqrt (1 + (q.im / q.re) ^ 2) = q.re⁻¹ := by
    have h1 : 1 + (q.im / q.re) ^ 2 = (q.re⁻¹) ^ 2 := by
      field_simp [hre.ne']; linarith
    rw [h1, Real.sqrt_sq (inv_nonneg.mpr hre.le)]
  have hcos : Real.cos φ = q.re := by
    rw [Real.cos_arctan, hrad_eq, one_div, inv_inv]
  have hsin : Real.sin φ = q.im := by
    rw [Real.sin_arctan, hrad_eq]; field_simp [hre.ne']
  have hexp_q : Complex.exp ((φ : ℂ) * Complex.I) = q := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]; exact hcos
    · rw [Complex.exp_ofReal_mul_I_im]; exact hsin
  have harg : (2 * Real.pi * p1bStep3_localAngle α₀ w : ℝ) = 2 * Real.pi * α₀ + φ := by
    dsimp only [p1bStep3_localAngle, q, φ]; field_simp [Real.pi_ne_zero]
  rw [circleParam_val, harg, Complex.ofReal_add, add_mul, Complex.exp_add, hexp_q]
  change Complex.exp (↑(2 * Real.pi * α₀) * Complex.I) * (w * Complex.exp (↑(2 * Real.pi * (-α₀)) * Complex.I)) = w
  rw [mul_left_comm, ← Complex.exp_add]
  have hzero : ↑(2 * Real.pi * α₀) * Complex.I + ↑(2 * Real.pi * (-α₀)) * Complex.I = 0 := by
    push_cast; ring
  rw [hzero, Complex.exp_zero, mul_one]

private lemma p1bStep3_localAngle_circleParam {α₀ u : ℝ} (hu : |u - α₀| < 1 / 4) :
    p1bStep3_localAngle α₀ (circleParam u).val = u := by
  have hq : (circleParam u).val * (circleParam (-α₀)).val = (circleParam (u - α₀)).val := by
    simp only [circleParam_val, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hbd : |2 * Real.pi * (u - α₀)| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hlo : -(Real.pi / 2) < 2 * Real.pi * (u - α₀) := (abs_lt.mp hbd).1
  have hhi : 2 * Real.pi * (u - α₀) < Real.pi / 2 := (abs_lt.mp hbd).2
  unfold p1bStep3_localAngle
  dsimp only
  rw [hq, circleParam_val, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan hlo hhi]
  field_simp [Real.pi_ne_zero]; ring

set_option maxHeartbeats 600000 in
/-- **Local `C^∞` Lift of `p1bStep3_oaiTorusPinchedMapSigned` in `torusParam` Coordinates**:
At every `z₀ ∈ torusThickOpenDom`, produces `L : Euc4 → complexTwoSpace` with `ContDiffAt ℝ ∞ L z₀`,
`Bijective (fderiv ℝ L z₀)`, and `Prod.map torusParam id ∘ L =ᶠ[𝓝 z₀] p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn`! -/
theorem p1bStep3_oaiTorusPinchedMapSigned_localLift {lam ρ sgn : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1)
    {z₀ : Euc4} (hz₀ : z₀ ∈ torusThickOpenDom) :
    ∃ L : Euc4 → complexTwoSpace,
      ContDiffAt ℝ ∞ L z₀ ∧
      Function.Bijective (fderiv ℝ L z₀) ∧
      ∀ᶠ z in 𝓝 z₀, Prod.map torusParam id (L z) = p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn z := by
  have hθ0_norm : ‖torusThickInvTheta z₀‖ = 1 := by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith [hz₀.1])]
  have hφ0_norm : ‖torusThickInvPhi z₀‖ = 1 := by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith [hz₀.2.2.1])]
  let uθ0 : unitCircle := unitCircleEquivBoundaryS1_A9.symm ⟨torusThickInvTheta z₀, mem_sphere_zero_iff_norm.mpr hθ0_norm⟩
  let uφ0 : unitCircle := unitCircleEquivBoundaryS1_A9.symm ⟨torusThickInvPhi z₀, mem_sphere_zero_iff_norm.mpr hφ0_norm⟩
  obtain ⟨α₀, _, hα₀⟩ := circleParam_Ico 0 uθ0
  obtain ⟨β₀, _, hβ₀⟩ := circleParam_Ico 0 uφ0
  obtain ⟨hH_cd, hH_pos, _⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  have hH_circle := p1bStep3_pinchBridgeCircle_circleParam lam
  let H := p1bStep3_pinchBridgeLift lam
  let L : Euc4 → complexTwoSpace := fun z =>
    (⟨H (p1bStep3_localAngle α₀ (euc2ToComplex_A9 (torusThickInvTheta z))),
      H (p1bStep3_localAngle β₀ (euc2ToComplex_A9 (torusThickInvPhi z)))⟩,
     p1bStep3_normalSign sgn (ρ • euc2ToComplex_A9 (torusThickInvV z)))
  have hre_at : ∀ (α : ℝ) (u : Euc 2) (hu : ‖u‖ = 1),
      circleParam α = unitCircleEquivBoundaryS1_A9.symm ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ →
      (euc2ToComplex_A9 u * (circleParam (-α)).val).re = 1 := by
    intro α u hu hα
    have heq : euc2ToComplex_A9 u = (circleParam α).val := by
      have := congrArg (fun x : unitCircle => x.val) hα.symm; exact this
    rw [heq, circleParam_val, circleParam_val, ← Complex.exp_add]
    have h0 : ↑(2 * Real.pi * α) * Complex.I + ↑(2 * Real.pi * (-α)) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, Complex.one_re]
  have hre1 : 0 < (euc2ToComplex_A9 (torusThickInvTheta z₀) * (circleParam (-α₀)).val).re := by
    rw [hre_at α₀ _ hθ0_norm hα₀]; norm_num
  have hre2 : 0 < (euc2ToComplex_A9 (torusThickInvPhi z₀) * (circleParam (-β₀)).val).re := by
    rw [hre_at β₀ _ hφ0_norm hβ₀]; norm_num
  have hinv_cd := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz₀)
  have hθ_cd : ContDiffAt ℝ ∞ (fun z => euc2ToComplex_A9 (torusThickInvTheta z)) z₀ :=
    euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.contDiffAt.comp z₀ (contDiffAt_fst.comp z₀ hinv_cd)
  have hφ_cd : ContDiffAt ℝ ∞ (fun z => euc2ToComplex_A9 (torusThickInvPhi z)) z₀ :=
    euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.contDiffAt.comp z₀
      (contDiffAt_fst.comp _ (contDiffAt_snd.comp z₀ hinv_cd))
  have hv_cd : ContDiffAt ℝ ∞ (fun z => euc2ToComplex_A9 (torusThickInvV z)) z₀ :=
    euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.contDiffAt.comp z₀
      (contDiffAt_snd.comp _ (contDiffAt_snd.comp z₀ hinv_cd))
  have hL_cd : ContDiffAt ℝ ∞ L z₀ := by
    have ht1 : ContDiffAt ℝ ∞ (fun z => H (p1bStep3_localAngle α₀ (euc2ToComplex_A9 (torusThickInvTheta z)))) z₀ :=
      hH_cd.contDiffAt.comp z₀ (ContDiffAt.comp (f := fun z => euc2ToComplex_A9 (torusThickInvTheta z))
        (g := p1bStep3_localAngle α₀) z₀ (p1bStep3_localAngle_contDiffAt hre1) hθ_cd)
    have ht2 : ContDiffAt ℝ ∞ (fun z => H (p1bStep3_localAngle β₀ (euc2ToComplex_A9 (torusThickInvPhi z)))) z₀ :=
      hH_cd.contDiffAt.comp z₀ (ContDiffAt.comp (f := fun z => euc2ToComplex_A9 (torusThickInvPhi z))
        (g := p1bStep3_localAngle β₀) z₀ (p1bStep3_localAngle_contDiffAt hre2) hφ_cd)
    have h1 : ContDiffAt ℝ ∞ (fun z => (L z).1) z₀ := by
      have heq : (fun z => (L z).1) = fun z =>
          Complex.ofRealCLM (H (p1bStep3_localAngle α₀ (euc2ToComplex_A9 (torusThickInvTheta z)))) +
          Complex.ofRealCLM (H (p1bStep3_localAngle β₀ (euc2ToComplex_A9 (torusThickInvPhi z)))) * Complex.I := by
        funext z; apply Complex.ext <;> simp [L]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ ht1).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ ht2).mul contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun z => (L z).2) z₀ :=
      (p1bStep3_normalSign_contDiff sgn).contDiffAt.comp z₀ (hv_cd.const_smul ρ)
    exact h1.prodMk h2
  have hL_eq : ∀ᶠ z in 𝓝 z₀, Prod.map torusParam id (L z) = p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn z := by
    have hopen1 : {z : Euc4 | 0 < (euc2ToComplex_A9 (torusThickInvTheta z) * (circleParam (-α₀)).val).re} ∈ 𝓝 z₀ :=
      ((Complex.reCLM.continuous.comp (continuous_id.mul continuous_const)).continuousAt.comp
        hθ_cd.continuousAt).preimage_mem_nhds (isOpen_Ioi.mem_nhds hre1)
    have hopen2 : {z : Euc4 | 0 < (euc2ToComplex_A9 (torusThickInvPhi z) * (circleParam (-β₀)).val).re} ∈ 𝓝 z₀ :=
      ((Complex.reCLM.continuous.comp (continuous_id.mul continuous_const)).continuousAt.comp
        hφ_cd.continuousAt).preimage_mem_nhds (isOpen_Ioi.mem_nhds hre2)
    filter_upwards [isOpen_torusThickOpenDom.mem_nhds hz₀, hopen1, hopen2] with z hz h1 h2
    have hθz : ‖torusThickInvTheta z‖ = 1 := by
      unfold torusThickInvTheta
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith [hz.1])]
    have hφz : ‖torusThickInvPhi z‖ = 1 := by
      unfold torusThickInvPhi
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith [hz.2.2.1])]
    have hc1 : circleParam (p1bStep3_localAngle α₀ (euc2ToComplex_A9 (torusThickInvTheta z))) =
        unitCircleEquivBoundaryS1_A9.symm ⟨torusThickInvTheta z, mem_sphere_zero_iff_norm.mpr hθz⟩ :=
      Subtype.ext (p1bStep3_circleParam_localAngle (by rw [LinearIsometryEquiv.norm_map]; exact hθz) h1)
    have hc2 : circleParam (p1bStep3_localAngle β₀ (euc2ToComplex_A9 (torusThickInvPhi z))) =
        unitCircleEquivBoundaryS1_A9.symm ⟨torusThickInvPhi z, mem_sphere_zero_iff_norm.mpr hφz⟩ :=
      Subtype.ext (p1bStep3_circleParam_localAngle (by rw [LinearIsometryEquiv.norm_map]; exact hφz) h2)
    unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap
    simp only [hθz, hφz, ↓reduceDIte]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change circleParam (H _) = _; rw [← hH_circle, hc1]
    · change circleParam (H _) = _; rw [← hH_circle, hc2]
  have hL_bij : Function.Bijective (fderiv ℝ L z₀) := by
    let P : complexTwoSpace → Euc4 := fun p =>
      torusThickMap (rotAngle2D (2 * Real.pi * p.1.re) torusBaseE0)
        (rotAngle2D (2 * Real.pi * p.1.im) torusBaseE0) (euc2ToComplex_A9.symm p.2)
    let p₀ : complexTwoSpace := (⟨α₀, β₀⟩, euc2ToComplex_A9 (torusThickInvV z₀))
    have hrot_eq : ∀ (α : ℝ) (u : Euc 2) (hu : ‖u‖ = 1),
        circleParam α = unitCircleEquivBoundaryS1_A9.symm ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ →
        rotAngle2D (2 * Real.pi * α) torusBaseE0 = u := by
      intro α u hu hα
      have heq : euc2ToComplex_A9 u = (circleParam α).val := congrArg Subtype.val hα.symm
      apply euc2ToComplex_A9.injective
      rw [heq, circleParam_val, rotAngle2D_torusBaseE0]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]; simp [euc2ToComplex_A9]
      · rw [Complex.exp_ofReal_mul_I_im]; simp [euc2ToComplex_A9]
    have hP0 : P p₀ = z₀ := by
      dsimp only [P, p₀]
      rw [hrot_eq α₀ _ hθ0_norm hα₀, hrot_eq β₀ _ hφ0_norm hβ₀,
        LinearIsometryEquiv.symm_apply_apply, torusThickMap_rightInverse hz₀]
    have hrot_cd : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D (2 * Real.pi * t) torusBaseE0) := by
      simp_rw [rotAngle2D_torusBaseE0]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
      · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hP_cd : ContDiff ℝ ∞ P := by
      have hv0 : ContDiff ℝ ∞ (fun p : complexTwoSpace => (euc2ToComplex_A9.symm p.2) 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
          (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
      have hv1 : ContDiff ℝ ∞ (fun p : complexTwoSpace => (euc2ToComplex_A9.symm p.2) 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
          (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
      exact euc2ProdToEuc4CLM.contDiff.comp
        (((contDiff_const.add (contDiff_const.mul hv0)).smul
            (hrot_cd.comp (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk
          ((contDiff_const.add (contDiff_const.mul hv1)).smul
            (hrot_cd.comp (Complex.imCLM.contDiff.comp contDiff_fst))))
    let Diag : complexTwoSpace → complexTwoSpace := fun p =>
      (⟨H p.1.re, H p.1.im⟩, p1bStep3_normalSign sgn (ρ • p.2))
    have hLP_ev : (L ∘ P) =ᶠ[𝓝 p₀] Diag := by
      have hv0_lt : |(euc2ToComplex_A9.symm p₀.2) 0| < 2 := by
        dsimp only [p₀]; rw [LinearIsometryEquiv.symm_apply_apply]
        unfold torusThickInvV; simp
        have h : |‖(euc4ToEuc2Prod z₀).1‖ - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith [hz₀.1], by linarith [hz₀.2.1]⟩
        linarith
      have hv1_lt : |(euc2ToComplex_A9.symm p₀.2) 1| < 2 := by
        dsimp only [p₀]; rw [LinearIsometryEquiv.symm_apply_apply]
        unfold torusThickInvV; simp
        have h : |‖(euc4ToEuc2Prod z₀).2‖ - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith [hz₀.2.2.1], by linarith [hz₀.2.2.2]⟩
        linarith
      have ho1 : {p : complexTwoSpace | |p.1.re - α₀| < 1 / 4} ∈ 𝓝 p₀ :=
        (isOpen_lt ((continuous_abs.comp ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))) continuous_const).mem_nhds (by simp [p₀])
      have ho2 : {p : complexTwoSpace | |p.1.im - β₀| < 1 / 4} ∈ 𝓝 p₀ :=
        (isOpen_lt ((continuous_abs.comp ((Complex.imCLM.continuous.comp continuous_fst).sub continuous_const))) continuous_const).mem_nhds (by simp [p₀])
      have ho3 : {p : complexTwoSpace | |(euc2ToComplex_A9.symm p.2) 0| < 2} ∈ 𝓝 p₀ :=
        (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (euc2ToComplex_A9.symm.continuous.comp continuous_snd))) continuous_const).mem_nhds hv0_lt
      have ho4 : {p : complexTwoSpace | |(euc2ToComplex_A9.symm p.2) 1| < 2} ∈ 𝓝 p₀ :=
        (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (euc2ToComplex_A9.symm.continuous.comp continuous_snd))) continuous_const).mem_nhds hv1_lt
      filter_upwards [ho1, ho2, ho3, ho4] with p h1 h2 h3 h4
      have hth1 : ‖rotAngle2D (2 * Real.pi * p.1.re) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D]; exact p1bStep3_norm_torusBaseE0
      have hth2 : ‖rotAngle2D (2 * Real.pi * p.1.im) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D]; exact p1bStep3_norm_torusBaseE0
      obtain ⟨hI1, hI2, hI3⟩ := p1bStep3_torusThickInv_leftInverse_wide hth1 hth2 h3 h4
      have hc1 : euc2ToComplex_A9 (rotAngle2D (2 * Real.pi * p.1.re) torusBaseE0) = (circleParam p.1.re).val := by
        rw [circleParam_val, rotAngle2D_torusBaseE0]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re]; simp [euc2ToComplex_A9]
        · rw [Complex.exp_ofReal_mul_I_im]; simp [euc2ToComplex_A9]
      have hc2 : euc2ToComplex_A9 (rotAngle2D (2 * Real.pi * p.1.im) torusBaseE0) = (circleParam p.1.im).val := by
        rw [circleParam_val, rotAngle2D_torusBaseE0]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re]; simp [euc2ToComplex_A9]
        · rw [Complex.exp_ofReal_mul_I_im]; simp [euc2ToComplex_A9]
      change L (P p) = Diag p
      dsimp only [L, P, Diag]
      rw [hI1, hI2, hI3, hc1, hc2, p1bStep3_localAngle_circleParam h1, p1bStep3_localAngle_circleParam h2,
        LinearIsometryEquiv.apply_symm_apply]
    let dDiag : complexTwoSpace →L[ℝ] complexTwoSpace :=
      (Complex.ofRealCLM.comp ((deriv H α₀) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) +
       (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
         ((deriv H β₀) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))).prod
      ((p1bStep3_normalSignCLE hsgn).toContinuousLinearMap.comp (ρ • ContinuousLinearMap.snd ℝ ℂ ℂ))
    have hDiag_hd : HasFDerivAt Diag dDiag p₀ := by
      have hd1 : HasFDerivAt (fun p : complexTwoSpace => H p.1.re)
          ((deriv H α₀) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p₀ :=
        (hH_cd.differentiable (by simp) α₀).hasDerivAt.comp_hasFDerivAt (h₂ := H) p₀
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
      have hd2 : HasFDerivAt (fun p : complexTwoSpace => H p.1.im)
          ((deriv H β₀) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p₀ :=
        (hH_cd.differentiable (by simp) β₀).hasDerivAt.comp_hasFDerivAt (h₂ := H) p₀
          (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
      have hfst : HasFDerivAt (fun p : complexTwoSpace => (Diag p).1)
          (Complex.ofRealCLM.comp ((deriv H α₀) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) +
           (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
             ((deriv H β₀) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))) p₀ := by
        have heq : (fun p : complexTwoSpace => (Diag p).1) = fun p =>
            Complex.ofRealCLM (H p.1.re) + (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I) (H p.1.im) := by
          funext p; apply Complex.ext <;> simp [Diag]
        rw [heq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp p₀ hd1).add
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).hasFDerivAt.comp p₀ hd2)
      have hsnd : HasFDerivAt (fun p : complexTwoSpace => (Diag p).2)
          ((p1bStep3_normalSignCLE hsgn).toContinuousLinearMap.comp (ρ • ContinuousLinearMap.snd ℝ ℂ ℂ)) p₀ :=
        ((p1bStep3_normalSignCLE hsgn).toContinuousLinearMap.comp (ρ • ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
      exact hfst.prodMk hsnd
    have hdDiag_surj : Function.Surjective dDiag := by
      rintro ⟨y₁, y₂⟩
      refine ⟨(⟨y₁.re / deriv H α₀, y₁.im / deriv H β₀⟩, ρ⁻¹ • p1bStep3_normalSign sgn y₂), ?_⟩
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [dDiag]; exact mul_div_cancel₀ _ (hH_pos α₀).ne'
      · simp [dDiag]; exact mul_div_cancel₀ _ (hH_pos β₀).ne'
      · change p1bStep3_normalSign sgn (ρ • (ρ⁻¹ • p1bStep3_normalSign sgn y₂)) = y₂
        rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, p1bStep3_normalSign_invol hsgn]
    have hcomp_eq : fderiv ℝ L z₀ ∘L fderiv ℝ P p₀ = dDiag := by
      have h1 := hLP_ev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp p₀ (hP0.symm ▸ hL_cd.differentiableAt (by simp)) (hP_cd.differentiable (by simp) p₀),
        hP0, hDiag_hd.fderiv] at h1
      exact h1
    have hL_surj : Function.Surjective (fderiv ℝ L z₀) := by
      intro y
      obtain ⟨x, hx⟩ := hdDiag_surj y
      refine ⟨fderiv ℝ P p₀ x, ?_⟩
      have := congrArg (fun M : complexTwoSpace →L[ℝ] complexTwoSpace => M x) hcomp_eq
      exact this.trans hx
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mpr hL_surj,
      hL_surj⟩
  exact ⟨L, hL_cd, hL_bij, hL_eq⟩

end SignedPinchedTorus

/-! ## Section 2 — Arbitrary-Collar Circle Twist (`p1bStep3_collarTwist`, `p1bStep3_collarTwistEuc4`) -/

section CollarTwist

/-- Global norm-preserving `C^∞` diffeomorphism of `ℂ` fixing `{‖z‖ ≤ 1 - η / 2}` identically
and matching `circleCollarIsoRev_A9 H` (hence `f`) on `{‖z‖ ≥ 1 - η / 8}`! -/
def p1bStep3_collarTwist (η : ℝ) (H : ℝ → ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 - η / 2 then z
  else
    let s := 1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η ‖z‖
    (‖z‖ / s) • circleCollarIsoRev_A9 H ((s / ‖z‖) • z)

lemma p1bStep3_collarTwist_eq_id {η : ℝ} {H : ℝ → ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1 - η / 2) :
    p1bStep3_collarTwist η H z = z := by
  unfold p1bStep3_collarTwist; exact ite_eq_left hz

lemma p1bStep3_collarTwist_eq_formula {η : ℝ} (hη0 : 0 < η) {H : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) :
    let s := 1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η ‖z‖
    p1bStep3_collarTwist η H z = (‖z‖ / s) • circleCollarIsoRev_A9 H ((s / ‖z‖) • z) := by
  intro s
  by_cases hle : ‖z‖ ≤ 1 - η / 2
  · rw [p1bStep3_collarTwist_eq_id hle]
    have hs : s = 1 / 2 := by dsimp only [s]; rw [p1bStep3_collarChi_zero hη0 hle]; ring
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm : ‖(s / ‖z‖) • z‖ = 1 / 2 := by
      rw [hs, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne']
    have hne : (s / ‖z‖) • z ≠ 0 := by rw [← norm_ne_zero_iff, hnorm]; norm_num
    rw [circleCollarIsoRev_A9_eq_id hne (by rw [hnorm]; norm_num), smul_smul, hs]
    have h1 : ‖z‖ / (1 / 2 : ℝ) * ((1 / 2 : ℝ) / ‖z‖) = 1 := by field_simp [hzn.ne']
    rw [h1, one_smul]
  · unfold p1bStep3_collarTwist; exact ite_eq_right hle

lemma p1bStep3_collarTwist_norm {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (H : ℝ → ℝ) (z : ℂ) :
    ‖p1bStep3_collarTwist η H z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; rw [p1bStep3_collarTwist_eq_id (by simp; linarith)]
  · rw [p1bStep3_collarTwist_eq_formula hη0 hz]
    set s := 1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η ‖z‖
    have hs_pos : 0 < s := by dsimp only [s]; linarith [(p1bStep3_collarChi_mem_Icc η ‖z‖).1]
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hne : (s / ‖z‖) • z ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne']
      exact hs_pos.ne'
    rw [norm_smul, Real.norm_of_nonneg (by positivity), circleCollarIsoRev_A9_norm H hne,
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne', div_mul_cancel₀ _ hs_pos.ne']

lemma p1bStep3_collarTwist_eq_circle {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {H : ℝ → ℝ} {f : unitCircle → unitCircle}
    (hf : ∀ t : ℝ, f (circleParam t) = circleParam (H t))
    {z : ℂ} (hge : 1 - η / 8 ≤ ‖z‖) :
    p1bStep3_collarTwist η H z = (‖z‖ : ℂ) * (f (radialDirection z)).val := by
  have hzn : 0 < ‖z‖ := by linarith
  have hz : z ≠ 0 := norm_ne_zero_iff.mp hzn.ne'
  rw [p1bStep3_collarTwist_eq_formula hη0 hz]
  have hs : 1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η ‖z‖ = 1 := by
    rw [p1bStep3_collarChi_one hη0 hge]; ring
  rw [hs, div_one]
  have hnorm1 : ‖(1 / ‖z‖) • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hzn.ne']
  rw [circleCollarIsoRev_A9_eq_circle_map hf (by rw [hnorm1]; norm_num), hnorm1,
    radialDirection_smul (by positivity : (0 : ℝ) < 1 / ‖z‖), Complex.ofReal_one, one_mul, Complex.real_smul]

set_option maxHeartbeats 600000 in
lemma p1bStep3_collarTwist_contDiff_bij_inj {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H) (hH_pos : ∀ t, 0 < deriv H t) (hH_per : ∀ t, H (t + 1) = H t + 1) :
    ContDiff ℝ ∞ (p1bStep3_collarTwist η H) ∧
    (∀ z : ℂ, Function.Bijective (fderiv ℝ (p1bStep3_collarTwist η H) z)) ∧
    Function.Injective (p1bStep3_collarTwist η H) := by
  have hsm_bij : ∀ z : ℂ, ContDiffAt ℝ ∞ (p1bStep3_collarTwist η H) z ∧
      Function.Bijective (fderiv ℝ (p1bStep3_collarTwist η H) z) := by
    intro z
    by_cases hin : ‖z‖ < 1 - η / 2
    · have hev : p1bStep3_collarTwist η H =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hin)
          fun q hq => p1bStep3_collarTwist_eq_id (le_of_lt hq)
      refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
    · push Not at hin
      have hzn : 0 < ‖z‖ := by linarith
      have hz : z ≠ 0 := norm_ne_zero_iff.mp hzn.ne'
      let sFun : ℂ → ℝ := fun q => 1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η ‖q‖
      let G : ℂ → ℂ := fun q => (‖q‖ / sFun q) • circleCollarIsoRev_A9 H ((sFun q / ‖q‖) • q)
      have hev : p1bStep3_collarTwist η H =ᶠ[𝓝 z] G :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun q hq => p1bStep3_collarTwist_eq_formula hη0 hq
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : ℂ => ‖q‖) z := contDiffAt_norm ℝ hz
      have hs_pos : 0 < sFun z := by dsimp only [sFun]; linarith [(p1bStep3_collarChi_mem_Icc η ‖z‖).1]
      have hs_cd : ContDiffAt ℝ ∞ sFun z :=
        contDiffAt_const.add (contDiffAt_const.mul ((p1bStep3_collarChi_contDiff η).contDiffAt.comp z hnorm_cd))
      have harg_cd : ContDiffAt ℝ ∞ (fun q : ℂ => (sFun q / ‖q‖) • q) z :=
        (hs_cd.div hnorm_cd hzn.ne').smul contDiffAt_id
      have harg_ne : (sFun z / ‖z‖) • z ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne']
        exact hs_pos.ne'
      have hrev_cd : ContDiffAt ℝ ∞ (circleCollarIsoRev_A9 H) ((sFun z / ‖z‖) • z) :=
        (circleCollarIsoRev_A9_contDiffOn hH_cd hH_per).contDiffAt (isOpen_ne.mem_nhds harg_ne)
      have hG_cd : ContDiffAt ℝ ∞ G z :=
        (hnorm_cd.div hs_cd hs_pos.ne').smul
          (ContDiffAt.comp (f := fun q : ℂ => (sFun q / ‖q‖) • q) (g := circleCollarIsoRev_A9 H) z hrev_cd harg_cd)
      refine ⟨hG_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      have hinj : Function.Injective (fderiv ℝ G z) := by
        intro w₁ w₂ hEq
        have hker : fderiv ℝ G z (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
        suffices h0 : w₁ - w₂ = 0 from sub_eq_zero.mp h0
        set w := w₁ - w₂
        have hG_diff : DifferentiableAt ℝ G z := hG_cd.differentiableAt (by simp)
        -- Step A: `‖G q‖ = ‖q‖` near `z` ⇒ `inner ℝ z w = 0` ⇒ `fderiv (fun q => ‖q‖) z w = 0`!
        have hG_ne : G z ≠ 0 := by
          have h1 : G z = p1bStep3_collarTwist η H z := hev.self_of_nhds.symm
          rw [← norm_ne_zero_iff, h1, p1bStep3_collarTwist_norm hη0 hη1]; exact hzn.ne'
        have hnorm_ev : (fun q : ℂ => ‖G q‖) =ᶠ[𝓝 z] fun q => ‖q‖ :=
          hev.mono fun q hq => by dsimp only; rw [← hq, p1bStep3_collarTwist_norm hη0 hη1]
        have hnorm_hd_Gz : HasFDerivAt (fun q : ℂ => ‖q‖) ((‖G z‖⁻¹ : ℝ) • innerSL ℝ (G z)) (G z) := by
          have hsq : HasFDerivAt (fun x : ℂ => @inner ℝ _ _ x x) ((2 : ℝ) • innerSL ℝ (G z)) (G z) := by
            have h := (hasFDerivAt_id (𝕜 := ℝ) (G z)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (G z))
            refine h.congr_fderiv ?_; ext v; simp [real_inner_comm v (G z)]; ring
          have hpos : 0 < @inner ℝ _ _ (G z) (G z) := by
            rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hG_ne) 2
          have hsqrt : HasFDerivAt (fun x : ℂ => Real.sqrt (@inner ℝ _ _ x x))
              (((1 / (2 * Real.sqrt (@inner ℝ _ _ (G z) (G z)))) : ℝ) • ((2 : ℝ) • innerSL ℝ (G z))) (G z) :=
            (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt
              (f := fun x : ℂ => @inner ℝ _ _ x x) (G z) hsq
          have heq : (fun x : ℂ => Real.sqrt (@inner ℝ _ _ x x)) = fun x : ℂ => ‖x‖ :=
            funext fun x => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
          rw [heq] at hsqrt
          refine hsqrt.congr_fderiv ?_; ext v
          simp only [smul_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg (G z)), smul_eq_mul]
          field_simp [norm_ne_zero_iff.mpr hG_ne]
        have hdn0 : fderiv ℝ (fun q : ℂ => ‖q‖) z w = 0 := by
          have hfeq := hnorm_ev.fderiv_eq (𝕜 := ℝ)
          have hcomp : HasFDerivAt (fun q : ℂ => ‖G q‖)
              (((‖G z‖⁻¹ : ℝ) • innerSL ℝ (G z)).comp (fderiv ℝ G z)) z :=
            hnorm_hd_Gz.comp z hG_diff.hasFDerivAt
          rw [hcomp.fderiv] at hfeq
          have := congrArg (fun L : ℂ →L[ℝ] ℝ => L w) hfeq
          simpa [hker] using this.symm
        -- Step B: Since `fderiv (fun q => ‖q‖) z w = 0`, all scalar radial factors have derivative `0` along `w`!
        let αFun : ℂ → ℝ := fun q => ‖q‖ / sFun q
        let βFun : ℂ → ℝ := fun q => sFun q / ‖q‖
        have hα_zero : fderiv ℝ αFun z w = 0 := by
          let f1 : ℝ → ℝ := fun r => r / (1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η r)
          have hf1_diff : DifferentiableAt ℝ f1 ‖z‖ :=
            differentiableAt_id.div (differentiableAt_const _ |>.add
              (differentiableAt_const _ |>.mul ((p1bStep3_collarChi_contDiff η).differentiable (by simp) ‖z‖))) hs_pos.ne'
          have hcomp : αFun = f1 ∘ fun q : ℂ => ‖q‖ := rfl
          rw [hcomp, fderiv_comp z hf1_diff (hnorm_cd.differentiableAt (by simp))]
          simp [hdn0]
        have hβ_zero : fderiv ℝ βFun z w = 0 := by
          let f2 : ℝ → ℝ := fun r => (1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η r) / r
          have hf2_diff : DifferentiableAt ℝ f2 ‖z‖ :=
            (differentiableAt_const _ |>.add
              (differentiableAt_const _ |>.mul ((p1bStep3_collarChi_contDiff η).differentiable (by simp) ‖z‖))).div
              differentiableAt_id hzn.ne'
          have hcomp : βFun = f2 ∘ fun q : ℂ => ‖q‖ := rfl
          rw [hcomp, fderiv_comp z hf2_diff (hnorm_cd.differentiableAt (by simp))]
          simp [hdn0]
        -- Step C: Apply product + chain rule to `G q = αFun q • circleCollarIsoRev_A9 H (βFun q • q)`!
        have harg_hd : HasFDerivAt (fun q : ℂ => βFun q • q)
            (βFun z • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ βFun z).smulRight z) z :=
          ((hs_cd.div hnorm_cd hzn.ne').differentiableAt (by simp)).hasFDerivAt.smul
            (hasFDerivAt_id (𝕜 := ℝ) z)
        have harg_w : fderiv ℝ (fun q : ℂ => βFun q • q) z w = βFun z • w := by
          rw [harg_hd.fderiv]
          change (βFun z • (ContinuousLinearMap.id ℝ ℂ) w) + (fderiv ℝ βFun z w) • z = βFun z • w
          rw [hβ_zero, zero_smul, add_zero]; rfl
        have hrev_comp_hd : HasFDerivAt (fun q : ℂ => circleCollarIsoRev_A9 H (βFun q • q))
            ((fderiv ℝ (circleCollarIsoRev_A9 H) (βFun z • z)).comp (fderiv ℝ (fun q : ℂ => βFun q • q) z)) z := by
          rw [harg_hd.fderiv]
          exact HasFDerivAt.comp (𝕜 := ℝ) (f := fun q : ℂ => βFun q • q) (g := circleCollarIsoRev_A9 H) z
            (hrev_cd.differentiableAt (by simp)).hasFDerivAt harg_hd
        have hG_prod : HasFDerivAt G
            (αFun z • ((fderiv ℝ (circleCollarIsoRev_A9 H) (βFun z • z)).comp (fderiv ℝ (fun q : ℂ => βFun q • q) z)) +
              (fderiv ℝ αFun z).smulRight (circleCollarIsoRev_A9 H (βFun z • z))) z :=
          ((hnorm_cd.div hs_cd hs_pos.ne').differentiableAt (by simp)).hasFDerivAt.smul hrev_comp_hd
        have hGw : αFun z • fderiv ℝ (circleCollarIsoRev_A9 H) (βFun z • z) (βFun z • w) = 0 := by
          have := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (hG_prod.unique hG_diff.hasFDerivAt)
          simp only [add_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            hα_zero, zero_smul, add_zero, hker, harg_w] at this
          exact this
        have hα_pos : 0 < αFun z := div_pos hzn hs_pos
        have hβ_pos : 0 < βFun z := div_pos hs_pos hzn
        have h1 : fderiv ℝ (circleCollarIsoRev_A9 H) (βFun z • z) (βFun z • w) = 0 :=
          (smul_eq_zero.mp hGw).resolve_left hα_pos.ne'
        have h2 : βFun z • w = 0 :=
          (circleCollarIsoRev_A9_bijective_fderiv hH_cd hH_pos hH_per harg_ne).1 (h1.trans (map_zero _).symm)
        exact (smul_eq_zero.mp h2).resolve_left hβ_pos.ne'
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => (hsm_bij z).1, fun z => (hsm_bij z).2, ?_⟩
  intro z₁ z₂ hEq
  have hnorm_eq : ‖z₁‖ = ‖z₂‖ := by
    rw [← p1bStep3_collarTwist_norm hη0 hη1 H z₁, hEq, p1bStep3_collarTwist_norm hη0 hη1 H z₂]
  by_cases h0 : z₁ = 0
  · subst h0; rw [norm_zero] at hnorm_eq; exact (norm_eq_zero.mp hnorm_eq.symm).symm
  · have hz2 : z₂ ≠ 0 := by rw [← norm_ne_zero_iff, ← hnorm_eq]; exact norm_ne_zero_iff.mpr h0
    rw [p1bStep3_collarTwist_eq_formula hη0 h0, p1bStep3_collarTwist_eq_formula hη0 hz2] at hEq
    set s := 1 / 2 + (1 / 2 : ℝ) * p1bStep3_collarChi η ‖z₁‖
    have hs_pos : 0 < s := by dsimp only [s]; linarith [(p1bStep3_collarChi_mem_Icc η ‖z₁‖).1]
    have hzn : 0 < ‖z₁‖ := norm_pos_iff.mpr h0
    have hEq' : circleCollarIsoRev_A9 H ((s / ‖z₁‖) • z₁) = circleCollarIsoRev_A9 H ((s / ‖z₁‖) • z₂) := by
      rw [← hnorm_eq] at hEq
      exact smul_right_injective ℂ (div_pos hzn hs_pos).ne' hEq
    have h1 : (s / ‖z₁‖) • z₁ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne']
      exact hs_pos.ne'
    have h2 : (s / ‖z₁‖) • z₂ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), ← hnorm_eq, div_mul_cancel₀ _ hzn.ne']
      exact hs_pos.ne'
    exact smul_right_injective ℂ (div_pos hs_pos hzn).ne' (circleCollarIsoRev_A9_injOn hH_cd hH_pos hH_per h1 h2 hEq')

/-- 4D lift of `p1bStep3_collarTwist`: acts on the base `Euc 2` coordinate, leaving the normal fiber fixed. -/
def p1bStep3_collarTwistEuc4 (η : ℝ) (H : ℝ → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (euc2ToComplex_A9.symm (p1bStep3_collarTwist η H (euc2ToComplex_A9 (euc4ToEuc2Prod z).1)),
     (euc4ToEuc2Prod z).2)

lemma p1bStep3_collarTwistEuc4_props {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H) (hH_pos : ∀ t, 0 < deriv H t) (hH_per : ∀ t, H (t + 1) = H t + 1) :
    ContDiff ℝ ∞ (p1bStep3_collarTwistEuc4 η H) ∧
    (∀ z : Euc4, Function.Bijective (fderiv ℝ (p1bStep3_collarTwistEuc4 η H) z)) ∧
    Function.Injective (p1bStep3_collarTwistEuc4 η H) ∧
    (∀ z : Euc4, ‖(euc4ToEuc2Prod (p1bStep3_collarTwistEuc4 η H z)).1‖ = ‖(euc4ToEuc2Prod z).1‖) ∧
    (∀ z : Euc4, (euc4ToEuc2Prod (p1bStep3_collarTwistEuc4 η H z)).2 = (euc4ToEuc2Prod z).2) ∧
    (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → p1bStep3_collarTwistEuc4 η H z = z) := by
  obtain ⟨hcd, hbij, hinj⟩ := p1bStep3_collarTwist_contDiff_bij_inj hη0 hη1 hH_cd hH_pos hH_per
  have h4_cd : ContDiff ℝ ∞ (p1bStep3_collarTwistEuc4 η H) :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp
        (hcd.comp (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff))).prodMk
        euc4SndCLM.contDiff)
  have h4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (p1bStep3_collarTwistEuc4 η H) z) := by
    intro z
    have hf1 : HasFDerivAt (fun q : Euc4 => euc2ToComplex_A9.symm (p1bStep3_collarTwist η H (euc2ToComplex_A9 (euc4ToEuc2Prod q).1)))
        (euc2ToComplex_A9.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ (p1bStep3_collarTwist η H) (euc2ToComplex_A9 (euc4ToEuc2Prod z).1)).comp
            (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM))) z :=
      euc2ToComplex_A9.symm.toContinuousLinearEquiv.hasFDerivAt.comp z
        ((hcd.differentiable (by simp) _).hasFDerivAt.comp z
          (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM).hasFDerivAt)
    have htot : HasFDerivAt (p1bStep3_collarTwistEuc4 η H)
        (euc2ProdToEuc4CLM.comp
          ((euc2ToComplex_A9.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((fderiv ℝ (p1bStep3_collarTwist η H) (euc2ToComplex_A9 (euc4ToEuc2Prod z).1)).comp
              (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM))).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hf1.prodMk euc4SndCLM.hasFDerivAt)
    rw [htot.fderiv]
    have hi : Function.Injective (euc2ProdToEuc4CLM.comp
        ((euc2ToComplex_A9.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ (p1bStep3_collarTwist η H) (euc2ToComplex_A9 (euc4ToEuc2Prod z).1)).comp
            (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM))).prod euc4SndCLM)) := by
      intro w₁ w₂ hEq
      have hpr := congrArg euc4ToEuc2Prod hEq
      change euc4ToEuc2Prod (euc2ProdToEuc4
        (euc2ToComplex_A9.symm (fderiv ℝ (p1bStep3_collarTwist η H) (euc2ToComplex_A9 (euc4ToEuc2Prod z).1)
          (euc2ToComplex_A9 (euc4ToEuc2Prod w₁).1)), (euc4ToEuc2Prod w₁).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4
        (euc2ToComplex_A9.symm (fderiv ℝ (p1bStep3_collarTwist η H) (euc2ToComplex_A9 (euc4ToEuc2Prod z).1)
          (euc2ToComplex_A9 (euc4ToEuc2Prod w₂).1)), (euc4ToEuc2Prod w₂).2)) at hpr
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpr
      have h1 : (euc4ToEuc2Prod w₁).1 = (euc4ToEuc2Prod w₂).1 :=
        euc2ToComplex_A9.injective ((hbij _).1 (euc2ToComplex_A9.symm.injective hp1))
      have h2 : (euc4ToEuc2Prod w₁).2 = (euc4ToEuc2Prod w₂).2 := hp2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w₁, ← euc2ProdToEuc4_euc4ToEuc2Prod w₂, Prod.ext h1 h2]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  refine ⟨h4_cd, h4_bij, ?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ hEq
    have hpr := congrArg euc4ToEuc2Prod hEq
    simp only [p1bStep3_collarTwistEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
    have h1 := euc2ToComplex_A9.injective (hinj (euc2ToComplex_A9.symm.injective (congrArg Prod.fst hpr)))
    have h2 := congrArg Prod.snd hpr
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext h1 h2]
  · intro z
    simp [p1bStep3_collarTwistEuc4, p1bStep3_collarTwist_norm hη0 hη1]
  · intro z; simp [p1bStep3_collarTwistEuc4]
  · intro z hz
    simp only [p1bStep3_collarTwistEuc4]
    rw [p1bStep3_collarTwist_eq_id (by rw [LinearIsometryEquiv.norm_map]; exact hz),
      LinearIsometryEquiv.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]

end CollarTwist

/-! ## Section 3 — Exact Parent-Collar Exit Inequality & Uniform Norm Bounds -/

section ExitBounds

/-- **Exact Parent-Collar Exit Lemma**:
For EVERY `1 - η / 8 ≤ ‖u‖ < 1` and `|v 1| ≤ 3 / 2`, `p1bStep3_polarCollarMap η ρ sgn (u, v)`
lands STRICTLY outside the `ρ`-normal tube of the parent torus:
`ρ < ‖(f.outletCoordinates (p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v)))).2‖`! -/
lemma p1bStep3_polarCollarMap_exit_norm_gt {η ρ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) (hρ_rad : ρ < (1 - η / 8) / 2)
    {u v : Euc 2} (hlo : 1 - η / 8 ≤ ‖u‖) (hlt : ‖u‖ < 1) (hv1 : |v 1| ≤ 3 / 2) (f : TorusFactor) :
    ρ < ‖(f.outletCoordinates (p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v)))).2‖ := by
  have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  rw [p1bStep3_polarCollarMap_eq_outer hgt]
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
    p1bStep3_collarChi_one hη0 hlo, mul_one, sub_self, zero_mul, zero_add, one_mul]
  have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := v 1 / 8)
    have hv2 : (v 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
    nlinarith
  have hcos_le : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
  have hpos_r : 0 < ‖u‖ - ρ * Real.cos (v 1 / 8) := by nlinarith
  have hu_pos : 0 < ‖u‖ := by linarith
  have hnorm_z1 : ‖((‖u‖ - ρ * Real.cos (v 1 / 8)) / ‖u‖) • euc2ToComplex_A9 u‖ =
      ‖u‖ - ρ * Real.cos (v 1 / 8) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le hu_pos.le),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
  have hsq : ρ ^ 2 < ‖(f.outletCoordinates
      (((‖u‖ - ρ * Real.cos (v 1 / 8)) / ‖u‖) • euc2ToComplex_A9 u,
        ⟨(ρ / 8) * v 0, sgn * (ρ * Real.sin (v 1 / 8))⟩)).2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
    have htrig := Real.cos_sq_add_sin_sq (v 1 / 8)
    have h1 : (1 - (‖u‖ - ρ * Real.cos (v 1 / 8))) ^ 2 + (sgn * (ρ * Real.sin (v 1 / 8))) ^ 2 =
        (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) + ρ ^ 2 := by
      calc (1 - (‖u‖ - ρ * Real.cos (v 1 / 8))) ^ 2 + (sgn * (ρ * Real.sin (v 1 / 8))) ^ 2
          = (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) +
              ρ ^ 2 * Real.cos (v 1 / 8) ^ 2 + sgn ^ 2 * (ρ ^ 2 * Real.sin (v 1 / 8) ^ 2) := by ring
        _ = (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) +
              ρ ^ 2 * (Real.cos (v 1 / 8) ^ 2 + Real.sin (v 1 / 8) ^ 2) := by rw [hsq_sgn]; ring
        _ = (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) + ρ ^ 2 := by rw [htrig, mul_one]
    have hstrict : ρ ^ 2 < (1 - (‖u‖ - ρ * Real.cos (v 1 / 8))) ^ 2 + (sgn * (ρ * Real.sin (v 1 / 8))) ^ 2 := by
      have h2 : 0 < 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) := by
        have h1m : 0 < 1 - ‖u‖ := by linarith
        have hrc : 0 < ρ * Real.cos (v 1 / 8) := mul_pos hρ0 (by linarith)
        positivity
      rw [h1]; nlinarith [sq_nonneg (1 - ‖u‖), h2]
    cases f <;> simp only [TorusFactor.outletCoordinates, TorusFactor.signedDistance, id_eq, hnorm_z1, toComplex,
      Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, mul_one, zero_add] <;> nlinarith [hstrict]
  nlinarith [norm_nonneg (f.outletCoordinates
    (((‖u‖ - ρ * Real.cos (v 1 / 8)) / ‖u‖) • euc2ToComplex_A9 u,
      ⟨(ρ / 8) * v 0, sgn * (ρ * Real.sin (v 1 / 8))⟩)).2]

/-- Uniform coordinate bounds of `p1bStep3_polarCollarMap` on `StandardHandle` (`‖u‖ ≤ 1, ‖v‖ ≤ 1`). -/
lemma p1bStep3_polarCollarMap_handle_bounds {η ρ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) (hρ_rad : ρ < (1 - η / 2) / 2)
    {u v : Euc 2} (_hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    let w := p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v))
    ‖w.1‖ ≤ ‖u‖ ∧ ‖w.2‖ ≤ 2 * ρ ∧ (‖u‖ = 1 → |‖w.1‖ - 1| ≤ ρ) := by
  intro w
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := v 1 / 8)
    have hv2 : (v 1) ^ 2 ≤ 1 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
    nlinarith
  have hcos_le : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
  have hsin_le : |Real.sin (v 1 / 8)| ≤ 1 := Real.abs_sin_le_one _
  by_cases hle : ‖u‖ ≤ 1 - η / 2
  · have hw_eq : w = (euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩) := by
      dsimp only [w]
      rw [p1bStep3_polarCollarMap_eq_inner (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
      simp [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hw_eq]
    refine ⟨by simp, ?_, fun hu1 => by linarith⟩
    have hsq : ‖(⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩ : ℂ)‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
      have hv02 : (v 0) ^ 2 ≤ 1 := by rw [← sq_abs (v 0)]; nlinarith [abs_nonneg (v 0)]
      have hv12 : (v 1) ^ 2 ≤ 1 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
      calc (ρ / 8 * v 0) * (ρ / 8 * v 0) + (sgn * (ρ / 8 * v 1)) * (sgn * (ρ / 8 * v 1))
          = (ρ / 8) ^ 2 * (v 0) ^ 2 + sgn ^ 2 * ((ρ / 8) ^ 2 * (v 1) ^ 2) := by ring
        _ ≤ (ρ / 8) ^ 2 * 1 + 1 * ((ρ / 8) ^ 2 * 1) := by rw [hsq_sgn]; nlinarith [sq_nonneg (ρ / 8)]
        _ ≤ (2 * ρ) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩ : ℂ)]
  · push Not at hle
    have hw_eq : w = let rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
        ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩) := by
      dsimp only [w]
      rw [p1bStep3_polarCollarMap_eq_outer (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
      simp [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hch := p1bStep3_collarChi_mem_Icc η ‖u‖
    have hrn1_pos : 0 < ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) := by
      have h1 : p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos_le]
      nlinarith
    have hrn1_le : ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ ‖u‖ := by
      have : 0 ≤ ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) := by
        have h1 : 0 ≤ ρ * p1bStep3_collarChi η ‖u‖ := mul_nonneg hρ0.le hch.1
        exact mul_nonneg h1 (by linarith)
      linarith
    have hu_pos : 0 < ‖u‖ := by linarith
    have hw1_norm : ‖w.1‖ = ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) := by
      rw [hw_eq]; dsimp only [p1bStep3_radNorm2D]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn1_pos.le hu_pos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
    refine ⟨by linarith, ?_, fun hu1 => ?_⟩
    · rw [hw_eq]; dsimp only [p1bStep3_radNorm2D]
      have him_abs : |sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))| ≤ ρ := by
        rw [abs_mul, hsgn, one_mul]
        have htri := abs_add_le ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1)
          (p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))
        have ha : |(1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1| ≤ (1 - p1bStep3_collarChi η ‖u‖) * ρ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hch.2]), abs_of_pos (by positivity : 0 < ρ / 8)]
          have h1 : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * |v 1| ≤ (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * 1 :=
            mul_le_mul_of_nonneg_left hv1 (by nlinarith [hch.2, hρ0])
          nlinarith [hch.2, hρ0, h1]
        have hb : |p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)| ≤ p1bStep3_collarChi η ‖u‖ * ρ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hch.1, abs_of_pos hρ0]
          nlinarith [hch.1, hsin_le]
        linarith
      have hre_abs : |(ρ / 8) * v 0| ≤ ρ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hv0]
      have hsq : ‖(⟨(ρ / 8) * v 0, sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))⟩ : ℂ)‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have ha2 : ((ρ / 8) * v 0) ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((ρ / 8) * v 0)]
        have hb2 : (sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
            p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))) ^ 2 ≤ ρ ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
            p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)))]
        nlinarith [sq ((ρ / 8) * v 0), sq (sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)))]
      nlinarith [norm_nonneg (⟨(ρ / 8) * v 0, sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
        p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))⟩ : ℂ)]
    · rw [hw1_norm, hu1, p1bStep3_collarChi_one hη0 (by linarith : 1 - η / 8 ≤ 1), mul_one]
      have : |1 - ρ * Real.cos (v 1 / 8) - 1| = ρ * Real.cos (v 1 / 8) := by
        rw [show 1 - ρ * Real.cos (v 1 / 8) - 1 = -(ρ * Real.cos (v 1 / 8)) by ring, abs_neg,
          abs_of_nonneg (by nlinarith)]
      rw [this]; nlinarith

end ExitBounds

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_oaiTorusPinchedMapSigned_localLift
#print axioms Poincare4DModern.Core.p1bStep3_collarTwistEuc4_props
#print axioms Poincare4DModern.Core.p1bStep3_polarCollarMap_exit_norm_gt
#print axioms Poincare4DModern.Core.p1bStep3_polarCollarMap_handle_bounds
