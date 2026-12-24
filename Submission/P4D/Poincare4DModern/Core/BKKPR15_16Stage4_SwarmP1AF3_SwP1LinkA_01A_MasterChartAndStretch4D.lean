/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_01_Model2HitFingerAndFiberInv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha Link A — `SwP1LinkA_01A`: Master Real-Wall Chart Embedding & Pre-Wall `z₁`-Stretch
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D`)

Compact (`≤18 KB`) primitives built strictly on ALREADY-COMPILED `.olean`s
(`Sub24Seal_06`, `SwBBPush_01`, `SwV3BGlue_04A`, `Sub25BInj_08C1`):
1. `swP1LinkA_realWallChart_eq_master`: affine embedding of EVERY `swCaseAAltRealWallChart Qv l_y θ θ₀ e`
   into the single global regular injective chart `swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)` (`Sub24Seal_06`).
2. `swP1LinkA_parB_collarCore_eq_master`: pins EVERY actual B-partner collar core point `(G.C y).disc.core u`
   (`G.r_col y ≤ ‖u‖ < 1`) into `swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4) ![‖u‖, 0, 0, 4 * arcsin(-8 α_y)]`.
3. `swP1LinkA_coord1_preWall_stretch_euc4`: zero-ODE compactly-supported `SmoothEucDiffeo 4` linearly
   stretching `z₁` to full flank width while fixing `(z₀, z₂, z₃)` identically (100% pre-wall `{z₀ < 1}`).
4. `swP1LinkA_swap03`: involutive coordinate swap `0 ↔ 3` on `Euc4`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MasterChartAndCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Exact Affine Master-Chart Embedding**:
Every `swCaseAAltRealWallChart Qv l_y θ θ₀ e` embeds affinely into the single master chart
`swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)`. -/
theorem swP1LinkA_realWallChart_eq_master
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ)
    (θ θ₀ e r_u w n₀ n₁ : ℝ) :
    swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀, n₁]) =
      swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)
        (WithLp.toLp 2 ![r_u, w / Real.cos θ, 4 * e * n₀, 4 * (θ + e * n₁)]) := by
  unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
  apply congrArg (Qv.Q.cornerChart l_y).chart.scaledEmbed
  apply congrArg swarmMeridianBExt
  apply congrArg euc2ProdToEuc4
  apply Prod.ext
  · change r_u • rotAngle2D (θ₀ + e * n₀) torusBaseE0 =
      r_u • rotAngle2D (θ₀ + (1 / 4 : ℝ) * (4 * e * n₀)) torusBaseE0
    congr 2; ring
  · ext i; fin_cases i
    · change w * (Real.cos (θ + e * n₁) / Real.cos θ) =
        (w / Real.cos θ) * (Real.cos (0 + (1 / 4 : ℝ) * (4 * (θ + e * n₁))) / Real.cos 0)
      rw [Real.cos_zero, div_one, show (0 : ℝ) + (1 / 4 : ℝ) * (4 * (θ + e * n₁)) = θ + e * n₁ by ring]
      ring
    · change Real.sin (θ + e * n₁) = Real.sin (0 + (1 / 4 : ℝ) * (4 * (θ + e * n₁)))
      congr 1; ring

private lemma swP1LinkA_rotAngle2D_arg_eq_vec (v : Euc 2) (hv : 0 < ‖v‖) :
    ‖v‖ • rotAngle2D (Complex.arg (⟨v 0, v 1⟩ : ℂ)) torusBaseE0 = v := by
  have hsq : v 0 * v 0 + v 1 * v 1 = ‖v‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith
  let c : ℂ := ⟨v 0, v 1⟩
  have hcn : ‖c‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [c, hsq, Real.sqrt_sq (norm_nonneg v)]
  have hcne : c ≠ 0 := fun h => by rw [h, norm_zero] at hcn; linarith
  ext i; fin_cases i
  · change ‖v‖ * (Real.cos (Complex.arg c) * 1 - Real.sin (Complex.arg c) * 0) = v 0
    rw [mul_one, mul_zero, sub_zero, Complex.cos_arg hcne, hcn]
    change ‖v‖ * (v 0 / ‖v‖) = v 0; field_simp [hv.ne']
  · change ‖v‖ * (Real.sin (Complex.arg c) * 1 + Real.cos (Complex.arg c) * 0) = v 1
    rw [mul_one, mul_zero, add_zero, Complex.sin_arg, hcn]
    change ‖v‖ * (v 1 / ‖v‖) = v 1; field_simp [hv.ne']

/-- **Pre-Tip B-Partner Collar Core Identity**:
For ANY actual B-partner `y = ⟨k_y, ⟨.inr j_y, hpar⟩⟩` and ANY collar core point `u : ClosedD2`
with `G.r_col y ≤ ‖u.1‖`, `(G.C y).disc.core u` equals
`swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4) ![‖u.1‖, 0, 0, 4 * arcsin(-8 α_y)]`. -/
theorem swP1LinkA_parB_collarCore_eq_master
    {η_fill : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P'}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P'.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (hpar : S1.isParTorus k_y (j_y.cast (sep.hG_eq k_y)))
    (u : ClosedD2)
    (hu_col : G.r_col ⟨k_y, ⟨.inr j_y, hpar⟩⟩ ≤ ‖u.1‖) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k_y, ⟨.inr j_y, hpar⟩⟩
    let j' := j_y.cast (sep.hG_eq k_y)
    let l_y := S1.parTorusLabel k_y j' hpar
    let α_y := S1.parTorusAlpha k_y j' hpar
    let θ_start := Real.arcsin (-(8 * α_y))
    let x_u : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv u.1
    let θ₀ := Complex.arg (⟨x_u 0, x_u 1⟩ : ℂ)
    (1 / 2 : ℝ) ≤ ‖u.1‖ ∧
    (G.C y).disc.core u =
      swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)
        (WithLp.toLp 2 ![‖u.1‖, 0, 0, 4 * θ_start]) := by
  intro y j' l_y α_y θ_start x_u θ₀
  have hhalf : (1 / 2 : ℝ) ≤ ‖u.1‖ := (G.hr_col y).1.trans hu_col
  have hb := S1.parTorus_bounds k_y j' hpar
  have hsin_st : Real.sin θ_start = -(8 * α_y) := by
    have hx := extra05E_abs_neg_eight_le_half hb.1
    exact Real.sin_arcsin (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  refine ⟨hhalf, ?_⟩
  let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hGcol : (G.C y).disc.core u =
      ((outCaps.toF3S2.clean.capB l_y).swarmParSubCap
        (S1.parTorusSgn k_y j' hpar) (extra05E_abs_neg_eight_le_half hb.1)
        hb.2.1 hb.2.2).disc.framing p0 :=
    (G.collar y p0 hu_col).trans (sep.hCpar_collar k_y j_y hpar p0 hhalf).2
  obtain ⟨u', w', hu'eq, hw'eq, hu'n, _, hfr⟩ :=
    sub25BInj_parSubCap_framing_mem (outCaps.toF3S2.clean.capB l_y)
      (S1.parTorusSgn k_y j' hpar) (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p0
  rw [hGcol, hfr, outCaps.toF3S2.clean.capB_outer_eq l_y (u', w') (by change 1 / 2 ≤ ‖u'.1‖; rw [hu'n]; exact hhalf)]
  unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
  congr 1
  change swarmMeridianBExt (euc2ProdToEuc4 (u'.1, w'.1)) = _
  congr 1
  apply congrArg euc2ProdToEuc4
  apply Prod.ext
  · change u'.1 = ‖u.1‖ • rotAngle2D (θ₀ + (1 / 4 : ℝ) * 0) torusBaseE0
    rw [mul_zero, add_zero, hu'eq]
    have hxn : ‖x_u‖ = ‖u.1‖ := norm_swarmPuncDiskDiffeo2D u.1
    rw [← hxn]
    exact (swP1LinkA_rotAngle2D_arg_eq_vec x_u (by linarith)).symm
  · rw [hw'eq]
    ext i; fin_cases i
    · simp [p0]
    · change -(8 * α_y) + (if S1.parTorusSgn k_y j' hpar then -S1.parTorusRho k_y j' hpar else S1.parTorusRho k_y j' hpar) * 0 =
        Real.sin (0 + (1 / 4 : ℝ) * (4 * θ_start))
      rw [mul_zero, add_zero, show (0 : ℝ) + (1 / 4 : ℝ) * (4 * θ_start) = θ_start by ring, hsin_st]

end MasterChartAndCollar

section Euc4Primitives

/-- **Zero-ODE Pre-Wall Linear `z₁`-Stretch Diffeomorphism (`swP1LinkA_coord1_preWall_stretch_euc4`)**:
Global `SmoothEucDiffeo 4` preserving coordinates `(0, 2, 3)` identically, fixing every point outside
`(a₀ - δ₀, b₀ + δ₀) × (-R_c, R_c) × (a₂ - δ₂, b₂ + δ₂) × (a₃ - δ₃, b₃ + δ₃)`, and acting as the
exact linear stretch `z₁ ↦ lam⁻¹ * z₁` on `[a₀, b₀] × [-lam * R_b, lam * R_b] × [a₂, b₂] × [a₃, b₃]`. -/
theorem swP1LinkA_coord1_preWall_stretch_euc4
    {lam R_b R_c a₀ b₀ δ₀ a₂ b₂ δ₂ a₃ b₃ δ₃ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hRb0 : 0 < R_b) (hRbc : R_b < R_c)
    (hδ₀ : 0 < δ₀) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    let suppOpen : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (a₀ - δ₀) (b₀ + δ₀) ∧ |z 1| < R_c ∧
        z 2 ∈ Set.Ioo (a₂ - δ₂) (b₂ + δ₂) ∧ z 3 ∈ Set.Ioo (a₃ - δ₃) (b₃ + δ₃)}
    ∃ g : SmoothEucDiffeo 4,
      (∀ z : Euc4, (g.toEquiv z) 0 = z 0 ∧ (g.toEquiv z) 2 = z 2 ∧ (g.toEquiv z) 3 = z 3) ∧
      (∀ z : Euc4, z ∉ suppOpen → g.toEquiv z = z) ∧
      (∀ z : Euc4, z 0 ∈ Set.Icc a₀ b₀ → |z 1| ≤ lam * R_b →
        z 2 ∈ Set.Icc a₂ b₂ → z 3 ∈ Set.Icc a₃ b₃ →
        g.toEquiv z = WithLp.toLp 2 ![z 0, lam⁻¹ * z 1, z 2, z 3]) := by
  intro suppOpen
  let χ : Euc4 → ℝ := fun z =>
    swV3BGlue04Bump1D a₀ b₀ δ₀ (z 0) *
      swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2) *
      swV3BGlue04Bump1D a₃ b₃ δ₃ (z 3)
  let σ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2))
  let F : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![z 0, z 1 * (1 - χ z * (1 - lam) * (1 - σ (z 1))), z 2, z 3]
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (((swV3BGlue04Bump1D_contDiff a₀ b₀ δ₀).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swV3BGlue04Bump1D_contDiff a₂ b₂ δ₂).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
      ((swV3BGlue04Bump1D_contDiff a₃ b₃ δ₃).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hχ_bd : ∀ z : Euc4, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have h0 := swV3BGlue04Bump1D_bounds a₀ b₀ δ₀ (z 0)
    have h2 := swV3BGlue04Bump1D_bounds a₂ b₂ δ₂ (z 2)
    have h3 := swV3BGlue04Bump1D_bounds a₃ b₃ δ₃ (z 3)
    dsimp only [χ]
    exact ⟨mul_nonneg (mul_nonneg h0.1 h2.1) h3.1,
      (mul_le_mul (mul_le_mul h0.2 h2.2 h2.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)⟩
  have hσ_cd : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hF_cd : ContDiff ℝ ∞ F := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hp 0
    · exact (hp 1).mul (contDiff_const.sub ((hχ_cd.mul contDiff_const).mul (contDiff_const.sub (hσ_cd.comp (hp 1)))))
    · exact hp 2
    · exact hp 3
  have hF_other : ∀ (z : Euc4) (k : Fin 4), k ≠ 1 → F z k = z k := fun z k hk => by
    fin_cases k
    · rfl
    · exact (hk rfl).elim
    · rfl
    · rfl
  have hden : 0 < R_c ^ 2 - R_b ^ 2 := by nlinarith
  have hF_deriv : ∀ z : Euc4,
      lam ≤ deriv (fun t : ℝ => F (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0 := by
    intro z
    have hslice_eq : (fun t : ℝ => F (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) =
        fun t : ℝ => (z 1 + t) * (1 - χ z * (1 - lam) * (1 - σ (z 1 + t))) := by
      funext t
      have h0 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 0 = z 0 := by simp [EuclideanSpace.single]
      have h1 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1 = z 1 + t := by simp [EuclideanSpace.single]
      have h2 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 2 = z 2 := by simp [EuclideanSpace.single]
      have h3 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 3 = z 3 := by simp [EuclideanSpace.single]
      change (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1 *
        (1 - χ (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) * (1 - lam) *
          (1 - σ ((z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1))) = _
      simp only [χ, h0, h1, h2, h3]
    rw [hslice_eq]
    have hu : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
    let q : ℝ → ℝ := fun s => (s ^ 2 - R_b ^ 2) / (R_c ^ 2 - R_b ^ 2)
    have hq_d : HasDerivAt q (2 * z 1 / (R_c ^ 2 - R_b ^ 2)) (z 1) := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 - R_b ^ 2) (2 * z 1) (z 1) := by
        simpa using (hasDerivAt_pow 2 (z 1)).sub_const (R_b ^ 2)
      exact hsq.div_const (R_c ^ 2 - R_b ^ 2)
    have hst_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q (z 1))) (q (z 1)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hσ_d : HasDerivAt (fun t : ℝ => σ (z 1 + t))
        (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2))) 0 := by
      have h1 : HasDerivAt σ (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2))) (z 1) :=
        hst_d.comp (z 1) hq_d
      have h2 := (by rw [add_zero]; exact h1 : HasDerivAt σ _ (z 1 + 0)).comp 0 hu
      simpa only [Function.comp_def, mul_one] using h2
    have hfac_d : HasDerivAt (fun t : ℝ => 1 - χ z * (1 - lam) * (1 - σ (z 1 + t)))
        (χ z * (1 - lam) * (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2)))) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hσ_d).const_mul (χ z * (1 - lam))
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
      convert h2 using 1; ring
    have hprod := hu.fun_mul hfac_d
    rw [hprod.deriv, add_zero, one_mul]
    have hst_nn : 0 ≤ deriv Real.smoothTransition (q (z 1)) :=
      swBBPush_smoothTransition_deriv_props.1 (q (z 1))
    have hst_bd0 : 0 ≤ σ (z 1) := Real.smoothTransition.nonneg _
    have hst_bd1 : σ (z 1) ≤ 1 := Real.smoothTransition.le_one _
    have hterm1 : lam ≤ 1 - χ z * (1 - lam) * (1 - σ (z 1)) := by
      have h1 : χ z * (1 - lam) * (1 - σ (z 1)) ≤ 1 - lam := by
        have ha : 0 ≤ (1 - lam) * (1 - σ (z 1)) := mul_nonneg (by linarith) (by linarith)
        have hb : (1 - lam) * (1 - σ (z 1)) ≤ 1 - lam :=
          mul_le_of_le_one_right (by linarith) (by linarith)
        have hc : χ z * ((1 - lam) * (1 - σ (z 1))) ≤ 1 * ((1 - lam) * (1 - σ (z 1))) :=
          mul_le_mul_of_nonneg_right (hχ_bd z).2 ha
        linarith
      linarith
    have hterm2 : 0 ≤ z 1 * (χ z * (1 - lam) * (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2)))) := by
      have heq : z 1 * (χ z * (1 - lam) * (deriv Real.smoothTransition (q (z 1)) * (2 * z 1 / (R_c ^ 2 - R_b ^ 2)))) =
          2 * (z 1) ^ 2 * χ z * (1 - lam) * deriv Real.smoothTransition (q (z 1)) / (R_c ^ 2 - R_b ^ 2) := by ring
      rw [heq]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (hχ_bd z).1) (by linarith)) hst_nn) hden.le
    linarith
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦinv_cd⟩ := swBBPush_fiberwise_euc4_diffeo 1 hF_cd hF_other hlam0 hF_deriv
  let g : SmoothEucDiffeo 4 := ⟨Φ.symm.toEquiv, hΦinv_cd, hΦ_cd⟩
  have hg_other : ∀ z : Euc4, (g.toEquiv z) 0 = z 0 ∧ (g.toEquiv z) 2 = z 2 ∧ (g.toEquiv z) 3 = z 3 := by
    intro z
    have h1 := hΦ_eq (Φ.symm z)
    rw [Φ.apply_symm_apply] at h1
    refine ⟨?_, ?_, ?_⟩
    · exact (hF_other (Φ.symm z) 0 (by decide)).symm.trans (congrArg (fun v : Euc4 => v 0) h1.symm)
    · exact (hF_other (Φ.symm z) 2 (by decide)).symm.trans (congrArg (fun v : Euc4 => v 2) h1.symm)
    · exact (hF_other (Φ.symm z) 3 (by decide)).symm.trans (congrArg (fun v : Euc4 => v 3) h1.symm)
  have hF_fix : ∀ z : Euc4, z ∉ suppOpen → F z = z := by
    intro z hz
    have hterm : χ z * (1 - lam) * (1 - σ (z 1)) = 0 := by
      by_cases h0 : z 0 ∈ Set.Ioo (a₀ - δ₀) (b₀ + δ₀)
      · by_cases h1 : |z 1| < R_c
        · by_cases h2 : z 2 ∈ Set.Ioo (a₂ - δ₂) (b₂ + δ₂)
          · have h3 : z 3 ≤ a₃ - δ₃ ∨ b₃ + δ₃ ≤ z 3 := by
              have hn : z 3 ∉ Set.Ioo (a₃ - δ₃) (b₃ + δ₃) := fun h3 => hz ⟨h0, h1, h2, h3⟩
              simpa only [Set.mem_Ioo, not_and_or, not_lt] using hn
            simp [χ, swV3BGlue04Bump1D_eq_zero hδ₃ h3]
          · have h2' : z 2 ≤ a₂ - δ₂ ∨ b₂ + δ₂ ≤ z 2 := by
              simpa only [Set.mem_Ioo, not_and_or, not_lt] using h2
            simp [χ, swV3BGlue04Bump1D_eq_zero hδ₂ h2']
        · have hge : R_c ≤ |z 1| := not_lt.mp h1
          have hsq : R_c ^ 2 ≤ (z 1) ^ 2 := by rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1)]
          have hσ1 : σ (z 1) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))
          rw [hσ1, sub_self, mul_zero]
      · have h0' : z 0 ≤ a₀ - δ₀ ∨ b₀ + δ₀ ≤ z 0 := by
          simpa only [Set.mem_Ioo, not_and_or, not_lt] using h0
        simp [χ, swV3BGlue04Bump1D_eq_zero hδ₀ h0']
    ext i; fin_cases i
    · rfl
    · change z 1 * (1 - χ z * (1 - lam) * (1 - σ (z 1))) = z 1
      rw [hterm, sub_zero, mul_one]
    · rfl
    · rfl
  refine ⟨g, hg_other, fun z hz => ?_, fun z hz0 hz1 hz2 hz3 => ?_⟩
  · change Φ.symm z = z
    exact Φ.injective (by rw [Φ.apply_symm_apply, hΦ_eq, hF_fix z hz])
  · let y : Euc4 := WithLp.toLp 2 ![z 0, lam⁻¹ * z 1, z 2, z 3]
    change Φ.symm z = y
    apply Φ.injective
    rw [Φ.apply_symm_apply, hΦ_eq]
    have hχy : χ y = 1 := by
      change swV3BGlue04Bump1D a₀ b₀ δ₀ (z 0) *
        swV3BGlue04Bump1D a₂ b₂ δ₂ (z 2) *
        swV3BGlue04Bump1D a₃ b₃ δ₃ (z 3) = 1
      rw [swV3BGlue04Bump1D_eq_one hδ₀ hz0.1 hz0.2,
        swV3BGlue04Bump1D_eq_one hδ₂ hz2.1 hz2.2,
        swV3BGlue04Bump1D_eq_one hδ₃ hz3.1 hz3.2, mul_one, mul_one]
    have hy1_le : |y 1| ≤ R_b := by
      change |lam⁻¹ * z 1| ≤ R_b
      rw [abs_mul, abs_of_pos (inv_pos.mpr hlam0)]
      exact (mul_le_mul_of_nonneg_left hz1 (inv_nonneg.mpr hlam0.le)).trans_eq
        (by field_simp [hlam0.ne'])
    have hσy : σ (y 1) = 0 := by
      have hsq : (y 1) ^ 2 ≤ R_b ^ 2 := by rw [← sq_abs (y 1)]; nlinarith [abs_nonneg (y 1)]
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
    ext i; fin_cases i
    · rfl
    · change z 1 = (lam⁻¹ * z 1) * (1 - χ y * (1 - lam) * (1 - σ (y 1)))
      rw [hχy, hσy]; field_simp [hlam0.ne']; ring
    · rfl
    · rfl

/-- Involutive coordinate swap `0 ↔ 3` on `Euc4` as a `SmoothEucDiffeo 4`. -/
def swP1LinkA_swap03 : SmoothEucDiffeo 4 :=
  let L : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => EuclideanSpace.proj (𝕜 := ℝ) 3
        | 1 => EuclideanSpace.proj (𝕜 := ℝ) 1
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) 2
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) 0)
  have hinv : ∀ z : Euc4, L (L z) = z := fun z => by ext i; fin_cases i <;> rfl
  ⟨⟨L, L, hinv, hinv⟩, L.contDiff, L.contDiff⟩

end Euc4Primitives

#print axioms Poincare4DModern.Core.swP1LinkA_realWallChart_eq_master
#print axioms Poincare4DModern.Core.swP1LinkA_parB_collarCore_eq_master
#print axioms Poincare4DModern.Core.swP1LinkA_coord1_preWall_stretch_euc4
#print axioms Poincare4DModern.Core.swP1LinkA_swap03

end Poincare4DModern.Core
