import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1_ParTorusTwoWallPrims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1B_CornerPushMaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module S32C_08A1: Two-Wall (`v0AllCapBdy Qv`-Free) Parallel-Torus Clearing
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D`)

Upgrades `R2B_05B3B.r2b_parTorus_clear_wall_bB_free` from single-wall (`v6StepDKbB Qv`) to full
two-wall (`v0AllCapBdy Qv = s24cKbA Qv ∪ v6StepDKbB Qv`) clearance on any Stage-1 `.parallelTorus`
puncture `(k, j)` inside a `(c, L)`-shell:

1. **`s32c_sub24_resmooth_miss_1d_curve`**: `03D1B` wrapper re-smoothing `f` inside `< c * η (r p₀)`
   to avoid closed `K_full` AND a compact smooth 1D curve image `curve '' K_c` disjoint from `Φ_col`.
2. **`s32c_sub24_clear_corner_bAbB_free`**: Steps 0 + 1A + 1B (1D axis avoidance + `s24cCornerVPush`
   + `s24cCornerAlphaScale`), clearing `{α_θ < α₂ ∧ α_φ < α₂} × closedBall 0 (1 + 3ε/4)` while
   strictly avoiding `K_avoid ∪ v0AllCapBdy Qv`.
3. **`s32c_sub24_clear_stripB_bAbB_free`**: Step 2 (`r2bVWallPush` + `pushAlpha` on `θ`, fixing `φ`),
   clearing `{α_θ < α_s} × S¹ × closedBall 0 (1 + 3ε/16)` while preserving `α₂ ≤ α_φ` (`b_A`-free)
   and `b_B`-avoidance.
4. **`s32c_sub24_clear_stripA_bAbB_free`**: Step 3 (`s24cReflX ∘ r2bVWallPush ∘ s24cReflX` +
   `pushAlpha` on `φ`, fixing `θ`), clearing `{α_φ < α_s} × closedBall 0 (1 + 3ε/64)` while
   preserving `α_s ≤ α_θ` (never re-entering `{α_θ < α_s}` and staying `b_B`-free) and `b_A`-avoidance.
5. **`s32c_sub24_clear_twoWalls_bAbB_free`**: End-to-end two-wall parallel-torus wall clearance push,
   outputting `0 < α₁ < α_s < 1/4`, `ε_w > 0`, exterior `v0AllCapBdy Qv`-freeness on
   `{α₁ ≤ α_θ ∧ α₁ ≤ α_φ} × closedBall 0 (1 + ε_w)`, and continuous `f'` avoiding `K_avoid ∪ v0AllCapBdy Qv`
   and clearing BOTH `{α_θ < α_s}` and `{α_φ < α_s}` on `closedBall 0 (1 + ε_w)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 1D Curve-Avoidance Re-Smoothing & Algebraic Helpers -/

section TwoWallHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Re-smooth a continuous lens fill `f_core` via `03D1B` inside a `(c, L)`-shell to avoid closed
`K_full` AND a compact smooth 1D curve image `curve '' K_c` disjoint from `Φ_col`'s collar. -/
theorem s32c_sub24_resmooth_miss_1d_curve
    {r : M → HalfLine} (hr : Continuous r)
    {η_r : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r x - η_r y| ≤ L * dist x y)
    {p₀ : M} {K_full : Set M} (hK_full : IsClosed K_full)
    {K_c : Set (Euc 1)} (hKc_cpt : IsCompact K_c)
    {curve : Euc 1 → M} (hcurve_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ curve)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_disj_C : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (curve '' K_c))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r (r p₀))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_full ∪ curve '' K_c) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r (r p₀)) := by
  have hQ_cl : IsClosed (curve '' K_c) := (hKc_cpt.image hcurve_sm.continuous).isClosed
  obtain ⟨W, τ, hW_shell, _, _, _, _, _, _, hW_curve, hW_bandQ, hW_outer_th, _⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip hK_full
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hf_cont hf_bdry hf_disj hf_shell
      zero_lt_one hQ_cl
      (fun p _ hmem => Set.disjoint_left.mp hΦ_disj_C ⟨_, hmem, rfl⟩)
      (B_pr := 0) (surf := Fin.elim0) (fun b => b.elim0) Set.finite_empty
      (C_pr := 1) (K_c := fun _ => K_c) (curve := fun _ => curve)
      (fun _ => hKc_cpt) (fun _ => hcurve_sm)
  obtain ⟨_, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  refine ⟨W.wCore, hW_cd.continuousOn.mono hLens_Uf, fun p hp => r2b_wCore_bdry_eq W hp, ?_,
    fun p hp => hW_shell (W.wCore p) ⟨_, hLens_Uf hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hK | hQ)
  · exact Set.disjoint_left.mp W.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK
  · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · rcases hQ with ⟨s, hs, hEq⟩
      exact hW_curve 0 p hτ s hs hEq.symm
    · by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · exact hW_bandQ p hball hτ hQ
      · have heq : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
          W.core_outer_eq_collarTwist p hp hball
        rw [heq] at hQ
        exact Set.disjoint_left.mp hΦ_disj_C ⟨_, hW_outer_th p hp hball, rfl⟩ hQ

private lemma s32c_sub24_pinch_rotAnti {lam α : ℝ} (hα : |α| ≤ 1) :
    swarmNarrowPinchMap lam (rotAngle2D α torusAntiE0) =
      rotAngle2D (swarmNarrowPinchAngle lam α) torusAntiE0 := by
  have ha : rotAngle2D α torusAntiE0 = rotAngle2D (Real.pi + α) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  rw [ha]; exact r2b_swarmNarrowPinchMap_rotAnti hα

private lemma s32c_sub24_symm_norm (u : Euc 2) (hu : ‖u‖ = 1) :
    ‖swarmPuncDiskDiffeo2D.toEquiv.symm u‖ = 1 := by
  have := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u)
  rw [Equiv.apply_symm_apply] at this; linarith

private lemma s32c_sub24_unpack_of_norm_le {θ φ : BoundaryS1} {v : Euc 2} (hv : ‖v‖ ≤ 2) :
    torusThickMap θ.1 φ.1 v ∈ r2bTorusUnpackDom ∧
    r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v ∧
    r2bTorusUnpackTheta (torusThickMap θ.1 φ.1 v) = θ.1 ∧
    r2bTorusUnpackPhi (torusThickMap θ.1 φ.1 v) = φ.1 :=
  r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
    (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
    (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])

private lemma s32c_sub24_pinch_abs_mono {ρ α α' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hle : |α| ≤ |α'|) :
    |swarmNarrowPinchAngle ρ α| ≤ |swarmNarrowPinchAngle ρ α'| := by
  have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
  have hab : ∀ x : ℝ, |swarmNarrowPinchAngle ρ x| = swarmNarrowPinchAngle ρ |x| := fun x => by
    have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [hsm h])]
    · rw [abs_of_nonpos h, r2b_swarmNarrowPinchAngle_neg, abs_of_nonpos (by linarith [hsm h])]
  rw [hab, hab]; exact hsm hle

private lemma s32c_sub24_pinch_rotAnti_eq_val {ρ α' s' bound : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα'_le : |α'| ≤ bound) (hval_le : swarmNarrowPinchAngle ρ bound ≤ 1 / 4)
    (hs'_le : |s'| ≤ 1 / 8)
    (hEq : rotAngle2D (swarmNarrowPinchAngle ρ α') torusAntiE0 = rotAngle2D s' torusAntiE0) :
    swarmNarrowPinchAngle ρ α' = s' := by
  have hpi := Real.pi_gt_three
  have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
  have hsn_b : |swarmNarrowPinchAngle ρ α'| ≤ 1 / 4 := by
    rw [abs_le]; constructor
    · have := hsm (abs_le.mp hα'_le).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
    · exact (hsm (abs_le.mp hα'_le).2).trans hval_le
  have ha : ∀ x : ℝ, rotAngle2D x torusAntiE0 = rotAngle2D (Real.pi + x) torusBaseE0 := fun x => by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  have hEq' : rotAngle2D (Real.pi + swarmNarrowPinchAngle ρ α') torusBaseE0 =
      rotAngle2D (Real.pi + s') torusBaseE0 := by rw [← ha, ← ha]; exact hEq
  have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
    (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hsn_b).1, (abs_le.mp hsn_b).2,
      (abs_le.mp hs'_le).1, (abs_le.mp hs'_le).2]) hEq'
  linarith

private lemma s32c_sub24_continuous_rotAnti : Continuous (fun a : ℝ => rotAngle2D a torusAntiE0) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · simp only [torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
      exact Real.continuous_cos.neg
    · simp only [torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, add_zero]
      exact Real.continuous_sin.neg)

private lemma s32c_sub24_continuous_rawAlpha : Continuous r2bThetaRawAlpha :=
  Real.continuous_arcsin.comp ((continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _ |>.comp
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous)).neg)

private lemma s32c_sub24_torusThickMap_v_lip (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
  unfold torusThickMap
  have hsubE : ∀ a b c d : Euc 2, euc2ProdToEuc4 (a, b) - euc2ProdToEuc4 (c, d) =
      euc2ProdToEuc4 (a - c, b - d) := fun a b c d => (map_sub euc2ProdToEuc4CLM (a, b) (c, d)).symm
  rw [hsubE]
  have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have hf : (1 + (1 / 4 : ℝ) * v₁ 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₂ 0) • θ.1 =
      ((1 / 4 : ℝ) * (v₁ - v₂) 0) • θ.1 := by rw [← sub_smul]; congr 1; simp [PiLp.sub_apply]; ring
  have hs : (1 + (1 / 4 : ℝ) * v₁ 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₂ 1) • φ.1 =
      ((1 / 4 : ℝ) * (v₁ - v₂) 1) • φ.1 := by rw [← sub_smul]; congr 1; simp [PiLp.sub_apply]; ring
  rw [hf, hs]
  have h1 := hsq (((1 / 4 : ℝ) * (v₁ - v₂) 0) • θ.1) (((1 / 4 : ℝ) * (v₁ - v₂) 1) • φ.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
  linarith [Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 0,
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 1]

private lemma s32c_sub24_beta_lt {α_par ρ ε : ℝ} (sgn : Bool)
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hε32 : ε ≤ 1 / 32) {v : Euc 2} (hv : ‖v‖ ≤ 1 + 2 * ε) :
    |α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| < 1 / 100 := by
  have hv1 : |(swarmParFlipV1 sgn v) 1| ≤ 5 / 4 := by
    rw [swarmParFlipV1_apply1]
    have h1 : |v 1| ≤ 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans (by linarith)
    split_ifs <;> simpa
  have hsa : |stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 2 := by
    have h1 := abs_stripAngle_le ((swarmParFlipV1 sgn v) 1)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [abs_nonneg ((swarmParFlipV1 sgn v) 1)]
  calc |α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)|
      ≤ |α_par| + |ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| := abs_add_le _ _
    _ = α_par + ρ * |stripAngle ((swarmParFlipV1 sgn v) 1)| := by
        rw [abs_of_pos hα0, abs_mul, abs_of_pos hρ0]
    _ < 1 / 100 := by nlinarith

private lemma s32c_sub24_unpack_sphere_mem {z : Euc4} (hz : z ∈ r2bTorusUnpackDom) :
    r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 ∧
    r2bTorusUnpackPhi z ∈ Metric.sphere (0 : Euc 2) 1 := by
  constructor <;> (
    rw [mem_sphere_zero_iff_norm]
    dsimp only [r2bTorusUnpackTheta, r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (by first | exact hz.1 | exact hz.2))])

private lemma s32c_sub24_continuousOn_unpackTheta :
    ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
  (ContinuousOn.inv₀ (s := r2bTorusUnpackDom) (f := fun z => ‖euc4FstCLM z‖) euc4FstCLM.continuous.norm.continuousOn
    fun _ hz => norm_ne_zero_iff.mpr hz.1).smul
    euc4FstCLM.continuous.continuousOn

private lemma s32c_sub24_continuousOn_unpackPhi :
    ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
  (ContinuousOn.inv₀ (s := r2bTorusUnpackDom) (f := fun z => ‖euc4SndCLM z‖) euc4SndCLM.continuous.norm.continuousOn
    fun _ hz => norm_ne_zero_iff.mpr hz.2).smul
    euc4SndCLM.continuous.continuousOn

private def s32cPushAlpha (ε α₀ α_s r α : ℝ) : ℝ :=
  let cv := Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε - r) / (ε / 8))
  let ca := Real.smoothTransition (|α| / α₀)
  if 0 ≤ α then α + cv * ca * max 0 (α_s - α) else α - cv * ca * max 0 (α_s + α)

private lemma continuous_s32cPushAlpha {ε α₀ α_s : ℝ} :
    Continuous (fun p : ℝ × ℝ => s32cPushAlpha ε α₀ α_s p.1 p.2) := by
  let cv : ℝ × ℝ → ℝ := fun p => Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε - p.1) / (ε / 8))
  let ca : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (|p.2| / α₀)
  have hcv_c : Continuous cv := Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_fst).div_const _)
  have hca_c : Continuous ca := Real.smoothTransition.continuous.comp (continuous_snd.abs.div_const _)
  let A₁ : Set (ℝ × ℝ) := {p | 0 ≤ p.2}; let A₂ : Set (ℝ × ℝ) := {p | p.2 ≤ 0}
  have hcov : A₁ ∪ A₂ = Set.univ := by ext p; simp [A₁, A₂, le_total]
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const continuous_snd) (isClosed_le continuous_snd continuous_const)
  · exact (continuous_snd.add ((hcv_c.mul hca_c).mul (continuous_const.max (continuous_const.sub continuous_snd)))).continuousOn.congr
      fun p hp => by dsimp only [s32cPushAlpha]; rw [ite_eq_left (show 0 ≤ p.2 from hp)]; rfl
  · exact (continuous_snd.sub ((hcv_c.mul hca_c).mul (continuous_const.max (continuous_const.add continuous_snd)))).continuousOn.congr
      fun p hp => by
        dsimp only [s32cPushAlpha]
        by_cases h0 : 0 ≤ p.2
        · rw [ite_eq_left h0]; have hp0 : p.2 = 0 := le_antisymm hp h0; simp [hp0, ca]
        · rw [ite_eq_right h0]; rfl

private lemma s32cPushAlpha_props {ε α₀ α_s r α : ℝ} (hε0 : 0 < ε) (hα₀0 : 0 < α₀) (hα_le : |α| ≤ α_s) :
    |α| ≤ |s32cPushAlpha ε α₀ α_s r α| ∧
    |s32cPushAlpha ε α₀ α_s r α| ≤ α_s ∧
    ((|α| = α_s ∨ 1 + (5 / 8 : ℝ) * ε ≤ r) → s32cPushAlpha ε α₀ α_s r α = α) ∧
    (r ≤ 1 + ε / 2 → α₀ ≤ |α| → |s32cPushAlpha ε α₀ α_s r α| = α_s) := by
  set cv := Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε - r) / (ε / 8))
  set ca := Real.smoothTransition (|α| / α₀)
  have hcv0 : 0 ≤ cv := Real.smoothTransition.nonneg _
  have hcv1 : cv ≤ 1 := Real.smoothTransition.le_one _
  have hca0 : 0 ≤ ca := Real.smoothTransition.nonneg _
  have hca1 : ca ≤ 1 := Real.smoothTransition.le_one _
  have hc01 : 0 ≤ cv * ca ∧ cv * ca ≤ 1 := ⟨mul_nonneg hcv0 hca0, by nlinarith⟩
  have hα_b := abs_le.mp hα_le
  by_cases hnn : 0 ≤ α
  · have hdef : s32cPushAlpha ε α₀ α_s r α = α + cv * ca * (α_s - α) := by
      dsimp only [s32cPushAlpha]; rw [ite_eq_left hnn, max_eq_right (by linarith)]
    rw [hdef, abs_of_nonneg hnn, abs_of_nonneg (by nlinarith)]
    refine ⟨by nlinarith, by nlinarith, fun hor => ?_, fun hr ha => ?_⟩
    · rcases hor with heq | hr
      · rw [heq]; ring
      · rw [show cv = 0 from Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
          zero_mul, zero_mul, add_zero]
    · rw [show cv = 1 from Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
        show ca = 1 from Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα₀0, abs_of_nonneg hnn]; linarith)]; ring
  · push Not at hnn
    have hdef : s32cPushAlpha ε α₀ α_s r α = α - cv * ca * (α_s + α) := by
      dsimp only [s32cPushAlpha]; rw [ite_eq_right (not_le.mpr hnn), max_eq_right (by linarith)]
    rw [hdef, abs_of_neg hnn, abs_of_neg (by nlinarith)]
    refine ⟨by nlinarith, by nlinarith, fun hor => ?_, fun hr ha => ?_⟩
    · rcases hor with heq | hr
      · rw [show α_s + α = 0 by linarith, mul_zero, sub_zero]
      · rw [show cv = 0 from Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
          zero_mul, zero_mul, sub_zero]
    · rw [show cv = 1 from Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
        show ca = 1 from Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα₀0, abs_of_neg hnn]; linarith)]; ring

private def s32cReflVWallPush (ε δ_v lam : ℝ) (v : Euc 2) : Euc 2 :=
  s24cReflX (r2bVWallPush ε δ_v lam (s24cReflX v))

private lemma s32cReflVWallPush_zero (ε δ_v : ℝ) (v : Euc 2) :
    s32cReflVWallPush ε δ_v 0 v = v := by
  dsimp only [s32cReflVWallPush]; rw [r2bVWallPush_zero, s24cReflX_invol]

private lemma continuous_s32cReflVWallPush {ε δ_v : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ_v) :
    Continuous (fun p : ℝ × Euc 2 => s32cReflVWallPush ε δ_v p.1 p.2) :=
  continuous_s24cReflX.comp ((continuous_r2bVWallPush hε0 hδ0).comp
    (continuous_fst.prodMk (continuous_s24cReflX.comp continuous_snd)))

private lemma s32cReflVWallPush_props {ε δ_v lam : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ_v)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (v : Euc 2) :
    let v' := s32cReflVWallPush ε δ_v lam v
    ‖v'‖ ≤ max ‖v‖ (1 + ε) ∧ (1 + ε ≤ ‖v‖ → 1 + ε ≤ ‖v'‖) ∧
    (v 0 ≠ -r2bVWall (v 1) → v' 0 ≠ -r2bVWall (v' 1)) ∧
    (lam = 1 → ‖v‖ ≤ 1 + ε → δ_v ≤ |v 0 + r2bVWall (v 1)| → ‖v'‖ = 1 + ε) := by
  have hp := r2bVWallPush_props hε0 hδ0 hl0 hl1 (s24cReflX v)
  rw [s24cReflX_norm] at hp
  refine ⟨by change ‖s24cReflX _‖ ≤ _; rw [s24cReflX_norm]; exact hp.1,
    fun h => by change 1 + ε ≤ ‖s24cReflX _‖; rw [s24cReflX_norm]; exact hp.2.1 h,
    fun hne heq => ?_, fun hl1' hvR hgap => ?_⟩
  · have hne' : (s24cReflX v) 0 ≠ r2bVWall ((s24cReflX v) 1) :=
      fun h => hne (by change -(v 0) = r2bVWall (v 1) at h; linarith)
    have h' := hp.2.2.1 hne'
    change -((r2bVWallPush ε δ_v lam (s24cReflX v)) 0) = -r2bVWall ((r2bVWallPush ε δ_v lam (s24cReflX v)) 1) at heq
    exact h' (neg_inj.mp heq)
  · have hgap' : δ_v ≤ |(s24cReflX v) 0 - r2bVWall ((s24cReflX v) 1)| := by
      change δ_v ≤ |-(v 0) - r2bVWall (v 1)|
      rwa [show -(v 0) - r2bVWall (v 1) = -(v 0 + r2bVWall (v 1)) by ring, abs_neg]
    change ‖s24cReflX _‖ = _; rw [s24cReflX_norm]; exact hp.2.2.2 hl1' hvR hgap'

end TwoWallHelpers

/-! ## Section 2: Step 0 + 1A + 1B — Corner Clearing (`{α_θ < α₂ ∧ α_φ < α₂}`) -/

section CornerClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1600000 in
/-- **Steps 0 + 1A (`s32c_sub24_clear_corner_step0_1A`)**:
1D axis avoidance + `s24cCornerVPush`, clearing `{α_θ ≤ α_c ∧ α_φ ≤ α_c} × ball 0 (1 + ε)` for
some `α_c ∈ (0, α₀)` while avoiding `K_avoid ∪ v0AllCapBdy Qv` inside `< c * η_r (r p₀)`. -/
private theorem s32c_sub24_clear_corner_step0_1A
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α₀ α₀' α₂ ε ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hα₀0 : 0 < α₀) (hα₀lt : α₀ < α₀') (hα₀'lt : α₀' < α₂) (hα₂lt : α₂ < 1 / 4)
    (hval0' : swarmNarrowPinchAngle ρ α₀' = 1 / 9)
    (hval2 : swarmNarrowPinchAngle ρ α₂ = 1256 / 10000)
    (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32) (hε_ext : 2 * ε < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {η_r : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r x - η_r y| ≤ L * dist x y)
    {p₀ : M} {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ' parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ' parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) (K_avoid ∪ v0AllCapBdy Qv))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r (r p₀))
    (hKcor_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
          r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆
        (S1.t k).torusOpenDom j)
    (hKcor_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
          r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hKcor_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α₂ → r2bThetaAbsAlphaClamped φ.1 ≤ α₂ → ‖v‖ ≤ 1 + 2 * ε →
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v))) < c * η_r (r p₀) ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉
        K_avoid ∪ Φ_col '' Metric.thickening ρ' parabLensBdry4D)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r (r p₀)) :
    ∃ (α_c : ℝ) (f_1A : Euc 2 → M),
      0 < α_c ∧ α_c < α₀ ∧
      ContinuousOn f_1A parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_1A p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_1A '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_1A p)) < c * η_r (r p₀)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α_c → r2bThetaAbsAlphaClamped φ.1 ≤ α_c →
        ‖v‖ < 1 + ε → f_1A p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let UG := (S1.t k).torusOpenDom j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let CorSet : Set (BoundaryS1 × BoundaryS1) :=
    {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂}
  have hCor_cpt : IsCompact CorSet :=
    ((isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_fst) continuous_const).inter
     (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_snd) continuous_const)).isCompact
  let K_cor : Set Euc4 := mkT '' (CorSet ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKcor_cpt : IsCompact K_cor := (hCor_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε))).image hmkT_c
  have hKcor_dom : K_cor ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    exact (s32c_sub24_unpack_of_norm_le ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).1
  have hQ_gt_cor : ∀ θ φ : BoundaryS1, r2bThetaAbsAlphaClamped θ.1 ≤ α₂ →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ h => by
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) h
    nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
  have hOpen_cor : ∀ a rad : ℝ, IsOpen {z ∈ r2bTorusUnpackDom |
      max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) < a ∧
      ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have hα1_c : ContinuousOn (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) r2bTorusUnpackDom :=
      continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackTheta
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).1
    have hα2_c : ContinuousOn (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) r2bTorusUnpackDom :=
      continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackPhi
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).2
    have h1 : IsOpen (r2bTorusUnpackDom ∩ (fun z => max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) ⁻¹' Set.Iio a) :=
      ((continuous_fst.max continuous_snd).comp_continuousOn (hα1_c.prodMk hα2_c)).isOpen_inter_preimage
        r2bTorusUnpackDom_isOpen isOpen_Iio
    have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) :=
      contDiffOn_r2bTorusUnpackV.continuousOn.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have heq : (r2bTorusUnpackDom ∩ (fun z => max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) =
        {z ∈ r2bTorusUnpackDom |
          max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
              (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) < a ∧
          ‖r2bTorusUnpackV z‖ < rad} := by ext z; simp [and_left_comm, and_assoc]
    rw [← heq]; exact h1.inter h2
  have hunpack_cor : ∀ z ∈ r2bTorusUnpackDom,
      max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) ≤ α₂ →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε → z ∈ K_cor := fun z hz ha hv =>
    ⟨((⟨_, (s32c_sub24_unpack_sphere_mem hz).1⟩, ⟨_, (s32c_sub24_unpack_sphere_mem hz).2⟩),
      r2bTorusUnpackV z), ⟨⟨(le_max_left _ _).trans ha, (le_max_right _ _).trans ha⟩,
      mem_closedBall_zero_iff.mpr hv⟩, r2bTorusUnpack_reconstruct hz⟩
  -- Step 0: Smooth 1D curve `curve0` covering `{θ = θ_anti, φ = θ_anti, v = (x, 0), |x| ≤ 1 + 7ε/4}`!
  let θ_anti : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm torusAntiE0, by
    rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ norm_torusAntiE0⟩
  have hθanti_eq : swarmPuncDiskDiffeo2D.toEquiv θ_anti.1 = rotAngle2D 0 torusAntiE0 := by
    have h0 : rotAngle2D 0 torusAntiE0 = torusAntiE0 := by
      rw [rotAngle2D_torusAntiE0]; ext i; fin_cases i <;> simp [torusAntiE0]
    rw [h0]; exact Equiv.apply_symm_apply _ _
  have hθanti_α : r2bThetaAbsAlphaClamped θ_anti.1 = 0 := by
    have := (r2b_absAlpha_of_rotAnti (θ := θ_anti) (by norm_num) hθanti_eq).2; simpa using this
  let curveArg : Euc 1 → Euc4 := fun t =>
    torusThickMap θ_anti.1 θ_anti.1 (WithLp.toLp 2 ![(1 + (7 / 4 : ℝ) * ε) * Real.sin (t 0), 0])
  have hcurveArg_mem : ∀ t : Euc 1, curveArg t ∈ K_cor := fun t => by
    refine ⟨((θ_anti, θ_anti), WithLp.toLp 2 ![(1 + (7 / 4 : ℝ) * ε) * Real.sin (t 0), 0]),
      ⟨⟨by rw [hθanti_α]; linarith, by rw [hθanti_α]; linarith⟩, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    have hsq : ‖(WithLp.toLp 2 ![(1 + (7 / 4 : ℝ) * ε) * Real.sin (t 0), 0] : Euc 2)‖ ^ 2 ≤ (1 + 2 * ε) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, abs_zero, zero_pow two_ne_zero, add_zero]
      rw [mul_pow]
      have hs : Real.sin (t 0) ^ 2 ≤ 1 := by
        have := Real.abs_sin_le_one (t 0); rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (t 0))]
      nlinarith [sq_nonneg (1 + (7 / 4 : ℝ) * ε), sq_nonneg (Real.sin (t 0))]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 + (7 / 4 : ℝ) * ε) * Real.sin (t 0), 0] : Euc 2)]
  have hcurveArg_cd : ContDiff ℝ ∞ curveArg := by
    unfold curveArg torusThickMap
    have hsin : ContDiff ℝ ∞ (fun t : Euc 1 => (1 + (7 / 4 : ℝ) * ε) * Real.sin (t 0)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
    have h1 : ContDiff ℝ ∞ (fun t : Euc 1 =>
        (1 + (1 / 4 : ℝ) * ((1 + (7 / 4 : ℝ) * ε) * Real.sin (t 0))) • θ_anti.1) :=
      (contDiff_const.add (contDiff_const.mul hsin)).smul contDiff_const
    have h2 : ContDiff ℝ ∞ (fun _ : Euc 1 => (1 + (1 / 4 : ℝ) * (0 : ℝ)) • θ_anti.1) := contDiff_const
    exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk h2)
  let curve0 : Euc 1 → M := fun t => G (curveArg t)
  have hcurve0_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ curve0 :=
    ((S1.t k).htor_cd j).comp_contMDiff hcurveArg_cd.contMDiff fun t => hKcor_sub (hcurveArg_mem t)
  let K_c : Set (Euc 1) := {t : Euc 1 | -(Real.pi / 2) ≤ t 0 ∧ t 0 ≤ Real.pi / 2}
  have hKc_cpt : IsCompact K_c := by
    have hproj : Continuous (fun t : Euc 1 => t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    refine (isCompact_closedBall (0 : Euc 1) (Real.pi / 2)).of_isClosed_subset
      ((isClosed_le continuous_const hproj).inter (isClosed_le hproj continuous_const)) fun t ht => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖t‖ ^ 2 = (t 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
    have hab : |t 0| ≤ Real.pi / 2 := abs_le.mpr ht
    rw [← sq_abs (t 0)] at hsq; nlinarith [norm_nonneg t, abs_nonneg (t 0), Real.pi_pos]
  have hΦ_disj_C : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) (curve0 '' K_c) := by
    rw [Set.disjoint_right]; rintro _ ⟨t, _, rfl⟩ hmem
    rcases hcurveArg_mem t with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, hEq⟩
    change G (curveArg t) ∈ _ at hmem; rw [← hEq] at hmem
    exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hmem)
  obtain ⟨f₀, hf₀_cont, hf₀_bdry, hf₀_disj, hf₀_shell⟩ :=
    s32c_sub24_resmooth_miss_1d_curve P.continuous_r hc hL hcL hη_lip
      (hK_cl.union (v0AllCapBdy_isClosed Qv)) hKc_cpt hcurve0_sm hρ'0 hρ'1
      hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_disj_C hΦ_shell hf_cont hf_bdry hf_avoid hf_shell
  have hf₀_avoid : Disjoint (f₀ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) :=
    hf₀_disj.mono_right Set.subset_union_left
  have hf₀_miss_axis : ∀ x : ℝ, |x| ≤ 1 + (7 / 4 : ℝ) * ε →
      G (torusThickMap θ_anti.1 θ_anti.1 (WithLp.toLp 2 ![x, 0])) ∉ f₀ '' parabLens2D := by
    intro x hx hmem
    have hdiv_le : |x / (1 + (7 / 4 : ℝ) * ε)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + (7 / 4 : ℝ) * ε), div_le_one (by linarith)]; exact hx
    let t : Euc 1 := WithLp.toLp 2 ![Real.arcsin (x / (1 + (7 / 4 : ℝ) * ε))]
    have ht_mem : t ∈ K_c := ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcurve_eq : curve0 t = G (torusThickMap θ_anti.1 θ_anti.1 (WithLp.toLp 2 ![x, 0])) := by
      dsimp only [curve0, curveArg, t]
      congr 1; congr 1; ext i; fin_cases i
      · simp only [Matrix.cons_val_zero]
        rw [Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2, mul_div_cancel₀ _ (by linarith)]
      · rfl
    exact Set.disjoint_left.mp hf₀_disj hmem (Or.inr ⟨t, ht_mem, hcurve_eq⟩)
  -- Compactness gaps `m_ax > 0` and `δ_v > 0` on `P_cor`:
  let P_cor : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
    {q | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ r2bThetaAbsAlphaClamped q.1.2.1 ≤ α₀' ∧
      ‖q.2‖ ≤ 1 + (3 / 2 : ℝ) * ε ∧ G (mkT q) ∈ f₀ '' parabLens2D}
  have hPcor_cpt : IsCompact P_cor := by
    let B : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := CorSet ×ˢ Metric.closedBall 0 (1 + 2 * ε)
    have hB_cpt : IsCompact B := hCor_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε))
    have hGm_c : ContinuousOn (G ∘ mkT) B :=
      (((S1.t k).htor_cd j).continuousOn.mono hKcor_sub).comp hmkT_c.continuousOn fun q hq => ⟨q, hq, rfl⟩
    have h1_cl : IsClosed {q : (BoundaryS1 × BoundaryS1) × Euc 2 |
        r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ r2bThetaAbsAlphaClamped q.1.2.1 ≤ α₀' ∧
        ‖q.2‖ ≤ 1 + (3 / 2 : ℝ) * ε} :=
      (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
        (continuous_fst.comp continuous_fst)) continuous_const).inter
      ((isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
        (continuous_snd.comp continuous_fst)) continuous_const).inter
       (isClosed_le continuous_snd.norm continuous_const))
    have hf0_cl : IsClosed (f₀ '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hf₀_cont).isClosed
    have hPeq : P_cor = (B ∩ (G ∘ mkT) ⁻¹' (f₀ '' parabLens2D)) ∩
        {q | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ r2bThetaAbsAlphaClamped q.1.2.1 ≤ α₀' ∧
          ‖q.2‖ ≤ 1 + (3 / 2 : ℝ) * ε} := by
      ext q; constructor
      · intro h; exact ⟨⟨⟨⟨h.1.trans hα₀'lt.le, h.2.1.trans hα₀'lt.le⟩,
          mem_closedBall_zero_iff.mpr (h.2.2.1.trans (by linarith))⟩, h.2.2.2⟩, h.1, h.2.1, h.2.2.1⟩
      · rintro ⟨⟨_, h4⟩, h1, h2, h3⟩; exact ⟨h1, h2, h3, h4⟩
    rw [hPeq]
    exact (hB_cpt.inter_right h1_cl).of_isClosed_subset
      ((hGm_c.preimage_isClosed_of_isClosed hB_cpt.isClosed hf0_cl).inter h1_cl) fun q hq => ⟨hq.1.1, hq.2⟩
  have hPcor_gaps : ∃ m_ax δ_v : ℝ, 0 < m_ax ∧ 0 < δ_v ∧
      ∀ q ∈ P_cor,
        m_ax ≤ max (max (r2bThetaAbsAlphaClamped q.1.1.1) (r2bThetaAbsAlphaClamped q.1.2.1)) |q.2 1| ∧
        δ_v ≤ |q.2 0 - r2bVWall (q.2 1)| ∧ δ_v ≤ |q.2 0 + r2bVWall (q.2 1)| := by
    by_cases hne : P_cor.Nonempty
    · have hax_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 =>
          max (max (r2bThetaAbsAlphaClamped q.1.1.1) (r2bThetaAbsAlphaClamped q.1.2.1)) |q.2 1|) :=
        (((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
            (continuous_fst.comp continuous_fst)).max
          ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
            (continuous_snd.comp continuous_fst))).max
        ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).abs
      obtain ⟨q₁, hq₁P, hq₁_min⟩ := hPcor_cpt.exists_isMinOn hne hax_c.continuousOn
      have hmax_pos : 0 < max (max (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1)) |q₁.2 1| := by
        refine lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_right _ _)) fun h0 => ?_
        have h0' : max (max (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1)) |q₁.2 1| = 0 := h0.symm
        have h1 : r2bThetaAbsAlphaClamped q₁.1.1.1 = 0 := le_antisymm
          (by linarith [le_max_left (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1),
            le_max_left (max (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1)) |q₁.2 1|])
          (by unfold r2bThetaAbsAlphaClamped; split_ifs; exact le_min (by norm_num) (abs_nonneg _); norm_num)
        have h2 : r2bThetaAbsAlphaClamped q₁.1.2.1 = 0 := le_antisymm
          (by linarith [le_max_right (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1),
            le_max_left (max (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1)) |q₁.2 1|])
          (by unfold r2bThetaAbsAlphaClamped; split_ifs; exact le_min (by norm_num) (abs_nonneg _); norm_num)
        have hy0 : q₁.2 1 = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [le_max_right (max (r2bThetaAbsAlphaClamped q₁.1.1.1) (r2bThetaAbsAlphaClamped q₁.1.2.1)) |q₁.2 1|])
          (abs_nonneg _))
        have hθe : q₁.1.1 = θ_anti := by
          obtain ⟨_, hab, hr⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := q₁.1.1) (by linarith : α₀' < 1 / 2) (by rw [h1]; linarith)
          have hr0 : r2bThetaRawAlpha q₁.1.1.1 = 0 := by
            have := (r2b_absAlpha_of_rotAnti (θ := q₁.1.1) (by linarith) hr).2; rw [h1] at this; exact abs_eq_zero.mp this.symm
          rw [hr0, ← hθanti_eq] at hr; exact Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective hr)
        have hφe : q₁.1.2 = θ_anti := by
          obtain ⟨_, hab, hr⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := q₁.1.2) (by linarith : α₀' < 1 / 2) (by rw [h2]; linarith)
          have hr0 : r2bThetaRawAlpha q₁.1.2.1 = 0 := by
            have := (r2b_absAlpha_of_rotAnti (θ := q₁.1.2) (by linarith) hr).2; rw [h2] at this; exact abs_eq_zero.mp this.symm
          rw [hr0, ← hθanti_eq] at hr; exact Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective hr)
        have hv_eq : q₁.2 = WithLp.toLp 2 ![q₁.2 0, 0] := by ext i; fin_cases i; rfl; exact hy0
        have hv0_le : |q₁.2 0| ≤ 1 + (7 / 4 : ℝ) * ε :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₁.2 0).trans hq₁P.2.2.1).trans (by linarith)
        have hmem := hq₁P.2.2.2; dsimp only [mkT] at hmem; rw [hθe, hφe, hv_eq] at hmem
        exact hf₀_miss_axis (q₁.2 0) hv0_le hmem
      have hvw_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 =>
          min |q.2 0 - r2bVWall (q.2 1)| |q.2 0 + r2bVWall (q.2 1)|) :=
        (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).sub
          (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).abs.min
        (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).add
          (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).abs
      obtain ⟨q₂, hq₂P, hq₂_min⟩ := hPcor_cpt.exists_isMinOn hne hvw_c.continuousOn
      have hdv_pos : 0 < min |q₂.2 0 - r2bVWall (q₂.2 1)| |q₂.2 0 + r2bVWall (q₂.2 1)| := by
        refine lt_min (abs_pos.mpr (sub_ne_zero.mpr fun hvw => ?_)) (abs_pos.mpr fun hvw => ?_)
        · have hv54 : ∀ i : Fin 2, |q₂.2 i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₂.2 i).trans hq₂P.2.2.1).trans_lt (by linarith)
          obtain ⟨_, hab, hr⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := q₂.1.1) (by linarith) hq₂P.1
          have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
          have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.1.1)| ≤ 1 / 9 := by
            rw [abs_le]; constructor
            · have := hsm (abs_le.mp hab).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
            · exact (hsm (abs_le.mp hab).2).trans_eq hval0'
          have hβ := s32c_sub24_beta_lt sgn hα0 hα200 hρ0 hρ8 hε32 (hq₂P.2.2.1.trans (by linarith))
          have hsb : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.1.1)) ^ 2 +
              (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₂.2) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            have h1 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.1.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.1.1))]
            have h2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₂.2) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₂.2) 1))]
            linarith
          have hKbB : G (mkT q₂) ∈ v6StepDKbB Qv := by
            dsimp only [G, mkT]
            rw [(hExt_eq q₂.1.1 q₂.1.2 q₂.2 (hQ_gt_cor q₂.1.1 q₂.1.2 (hq₂P.1.trans hα₀'lt.le)) (by linarith [hq₂P.2.2.1])).2]
            rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 q₂.1.1 q₂.1.2 (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.1.1), hsb,
              by rw [hr, s32c_sub24_pinch_rotAnti (by linarith)], hvw⟩
          exact Set.disjoint_left.mp hf₀_avoid hq₂P.2.2.2 (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inr hKbB))
        · have hv54 : ∀ i : Fin 2, |q₂.2 i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₂.2 i).trans hq₂P.2.2.1).trans_lt (by linarith)
          obtain ⟨_, hab, hr⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := q₂.1.2) (by linarith) hq₂P.2.1
          have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
          have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.2.1)| ≤ 1 / 9 := by
            rw [abs_le]; constructor
            · have := hsm (abs_le.mp hab).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
            · exact (hsm (abs_le.mp hab).2).trans_eq hval0'
          have hβ := s32c_sub24_beta_lt sgn hα0 hα200 hρ0 hρ8 hε32 (hq₂P.2.2.1.trans (by linarith))
          have hsb : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.2.1)) ^ 2 +
              (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₂.2) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            have h1 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.2.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.2.1))]
            have h2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₂.2) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₂.2) 1))]
            linarith
          have hKbA : G (mkT q₂) ∈ s24cKbA Qv := by
            dsimp only [G, mkT]
            rw [(hExt_eq q₂.1.1 q₂.1.2 q₂.2 (hQ_gt_cor q₂.1.1 q₂.1.2 (hq₂P.1.trans hα₀'lt.le)) (by linarith [hq₂P.2.2.1])).2]
            rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 q₂.1.1 q₂.1.2 (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₂.1.2.1), hsb,
              by rw [hr, s32c_sub24_pinch_rotAnti (by linarith)], by linarith⟩
          exact Set.disjoint_left.mp hf₀_avoid hq₂P.2.2.2 (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inl hKbA))
      exact ⟨_, _, hmax_pos, hdv_pos, fun q hq =>
        ⟨hq₁_min hq, (hq₂_min hq).trans (min_le_left _ _), (hq₂_min hq).trans (min_le_right _ _)⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨α₀, 1, hα₀0, one_pos, fun q hq => False.elim (by rw [hne] at hq; exact hq)⟩
  obtain ⟨m_ax, δ_v, hmax0, hδv0, hPcor_gap⟩ := hPcor_gaps
  let α_c : ℝ := min (α₀ / 2) (m_ax / 3)
  let δ_y : ℝ := m_ax / 2
  have hαc0 : 0 < α_c := lt_min (half_pos hα₀0) (by positivity)
  have hαc_2 : 2 * α_c ≤ α₀ := by have : α_c ≤ α₀ / 2 := min_le_left _ _; linarith
  have hαc_ax : 3 * α_c ≤ m_ax := by have : α_c ≤ m_ax / 3 := min_le_right _ _; linarith
  have hδy0 : 0 < δ_y := half_pos hmax0
  -- Step 1A: `s24cCornerVPush` on `K_cor`, clearing `{max α_θ α_φ ≤ α_c ∧ ‖v‖ < 1 + ε}`!
  let lam1A : Euc4 → ℝ := fun z =>
    Real.smoothTransition ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
      (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2))
  let Ψ₁A : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (s24cCornerVPush ε δ_v δ_y (lam1A z) (r2bTorusUnpackV z))
  let V₁A : Set Euc4 := {z ∈ r2bTorusUnpackDom |
    max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) < α₀' ∧
    ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε}
  have hlam1A_01 : ∀ z, 0 ≤ lam1A z ∧ lam1A z ≤ 1 := fun z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      have ha0 := Real.smoothTransition.nonneg ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c)
      have ha1 := Real.smoothTransition.le_one ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c)
      have hb0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2))
      have hb1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2))
      dsimp only [lam1A]; nlinarith⟩
  have hΨ₁A_c : ContinuousOn Ψ₁A K_cor := by
    have hα1_c : ContinuousOn (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) r2bTorusUnpackDom :=
      continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackTheta
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).1
    have hα2_c : ContinuousOn (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) r2bTorusUnpackDom :=
      continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackPhi
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).2
    have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
    have hl_c : ContinuousOn lam1A r2bTorusUnpackDom :=
      (Real.smoothTransition.continuous.comp_continuousOn
        ((continuousOn_const.sub ((continuous_fst.max continuous_snd).comp_continuousOn (hα1_c.prodMk hα2_c))).div_const _)).mul
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub hv_c.norm).div_const _))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((s32c_sub24_continuousOn_unpackTheta.prodMk s32c_sub24_continuousOn_unpackPhi).prodMk
        ((continuous_s24cCornerVPush hε0 hδv0 hδy0).comp_continuousOn (hl_c.prodMk hv_c)))).mono hKcor_dom
  have hΨ₁A_maps : ∀ z ∈ K_cor, Ψ₁A z ∈ K_cor := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    have hp := (s24cCornerVPush_props hε0 hδv0 hδy0
      (hlam1A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam1A_01 (torusThickMap θ.1 φ.1 v)).2 v).1
    exact ⟨((θ, φ), s24cCornerVPush ε δ_v δ_y (lam1A (torusThickMap θ.1 φ.1 v)) v),
      ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr (hp.trans (max_le hv_le (by linarith)))⟩,
      by dsimp only [Ψ₁A]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₁A_id : ∀ z ∈ K_cor, z ∉ V₁A → Ψ₁A z = z := fun z hz hnot => by
    have hzd := hKcor_dom hz
    have hlam0 : lam1A z = 0 := by
      have hor : α₀' ≤ max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) ∨ 1 + (7 / 4 : ℝ) * ε ≤ ‖r2bTorusUnpackV z‖ := by
        by_contra h; push Not at h; exact hnot ⟨hzd, h.1, h.2⟩
      dsimp only [lam1A]
      rcases hor with ha | hv
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hαc0.le), zero_mul]
      · have hz2 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz2, mul_zero]
    dsimp only [Ψ₁A]; rw [hlam0, s24cCornerVPush_zero, r2bTorusUnpack_reconstruct hzd]
  obtain ⟨f_1A, hf1A_cont, hf1A_on, hf1A_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKcor_cpt hKcor_sub
      (hOpen_cor α₀' (1 + (7 / 4) * ε))
      (fun z hz => hunpack_cor z hz.1 (by linarith [hz.2.1]) (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKcor_inj hΨ₁A_c hΨ₁A_maps hΨ₁A_id hf₀_cont
  have hf1A_bdry : ∀ p ∈ parabLensBdry2D, f_1A p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p hp => by
    rw [hf1A_out p fun ⟨z, hzV, hzeq⟩ => by
      rcases hunpack_cor z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]) with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
      have hcol : Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D :=
        ⟨_, Metric.self_subset_thickening hρ'0 _ ⟨by simp, by simp, hp.1, hp.2⟩, rfl⟩
      rw [← hf₀_bdry p hp, ← hzeq] at hcol
      exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hcol), hf₀_bdry p hp]
  have hf1A_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_1A p)) < c * η_r (r p₀) := fun p hp => by
    by_cases hfp : f₀ p ∈ G '' K_cor
    · rcases hfp with ⟨z, hz, hzeq⟩
      rw [hf1A_on p z hz hzeq.symm]
      rcases hΨ₁A_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, hEq⟩
      rw [← hEq]; exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).1
    · rw [hf1A_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_cor z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩]
      exact hf₀_shell p hp
  have hf1A_avoid : Disjoint (f_1A '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfp : f₀ p ∈ G '' K_cor
    · rcases hfp with ⟨z, hz, hzeq⟩
      rw [hf1A_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · rcases hΨ₁A_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, hEq⟩
        rw [← hEq] at hKa; exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
        by_cases hact : max (r2bThetaAbsAlphaClamped θ.1) (r2bThetaAbsAlphaClamped φ.1) ≤ 2 * α_c ∧
            ‖v‖ ≤ 1 + (3 / 2 : ℝ) * ε
        · have hqP : ((θ, φ), v) ∈ P_cor := ⟨(le_max_left _ _).trans (hact.1.trans (by linarith)),
            (le_max_right _ _).trans (hact.1.trans (by linarith)), hact.2, p, hp, hzeq.symm⟩
          have hgap := hPcor_gap ((θ, φ), v) hqP
          have hvne : v 0 ≠ r2bVWall (v 1) ∧ v 0 ≠ -r2bVWall (v 1) :=
            ⟨fun h => by rw [h, sub_self, abs_zero] at hgap; linarith [hgap.2.1],
             fun h => by rw [h, neg_add_cancel, abs_zero] at hgap; linarith [hgap.2.2]⟩
          set v' := s24cCornerVPush ε δ_v δ_y (lam1A (torusThickMap θ.1 φ.1 v)) v
          have hv'ne := (s24cCornerVPush_props hε0 hδv0 hδy0
            (hlam1A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam1A_01 (torusThickMap θ.1 φ.1 v)).2 v).2.2.1 hvne
          have hv'le : ‖v'‖ ≤ 1 + 2 * ε :=
            ((s24cCornerVPush_props hε0 hδv0 hδy0
              (hlam1A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam1A_01 (torusThickMap θ.1 φ.1 v)).2 v).1).trans (max_le hv_le (by linarith))
          have hΨeq : Ψ₁A (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
            dsimp only [Ψ₁A, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
          rw [hΨeq, (hExt_eq θ φ v' (hQ_gt_cor θ φ hθ) (by linarith)).2, s24c_v0AllCapBdy_eq_union] at hKb
          have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by linarith)
          rcases hKb with hA | hB
          · obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hA
            exact hv'ne.2 hvw'
          · obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hB
            exact hv'ne.1 hvw'
        · have hl0 : lam1A (torusThickMap θ.1 φ.1 v) = 0 := by
            have hor : 2 * α_c ≤ max (r2bThetaAbsAlphaClamped θ.1) (r2bThetaAbsAlphaClamped φ.1) ∨
                1 + (3 / 2 : ℝ) * ε ≤ ‖v‖ := by
              by_contra h; push Not at h; exact hact ⟨h.1.le, h.2.le⟩
            dsimp only [lam1A]; rw [hu.2.2.1, hu.2.2.2, hu.2.1]
            rcases hor with ha | hv'
            · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hαc0.le), zero_mul]
            · have hz2 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖v‖) / (ε / 2)) = 0 :=
                Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
              rw [hz2, mul_zero]
          have hΨeq : Ψ₁A (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v := by
            dsimp only [Ψ₁A]; rw [hl0, s24cCornerVPush_zero, r2bTorusUnpack_reconstruct hu.1]
          rw [hΨeq] at hKb; change G (mkT ((θ, φ), v)) ∈ v0AllCapBdy Qv at hKb; rw [hzeq] at hKb
          exact Set.disjoint_left.mp hf₀_avoid ⟨p, hp, rfl⟩ (Or.inr hKb)
    · rw [hf1A_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_cor z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf₀_avoid ⟨p, hp, rfl⟩ hmem
  have hf1A_clear : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_c → r2bThetaAbsAlphaClamped φ.1 ≤ α_c → ‖v‖ < 1 + ε →
      f_1A p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hθ hφ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_cor :=
      ⟨((θ, φ), v), ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfp : f₀ p ∈ G '' K_cor
    · rcases hfp with ⟨z₀, hz₀, hz₀eq⟩
      rw [hf1A_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKcor_inj (hΨ₁A_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
      have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      set v' := s24cCornerVPush ε δ_v δ_y (lam1A (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε :=
        ((s24cCornerVPush_props hε0 hδv0 hδy0
          (hlam1A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam1A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1).trans (max_le hv₀_le (by linarith))
      have hΨeq : Ψ₁A (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ₁A, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have huv' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv'_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.le.trans (by linarith))
      have hθeq : θ₀.1 = θ.1 := by rw [← huv'.2.2.1, hze, huv.2.2.1]
      have hφeq : φ₀.1 = φ.1 := by rw [← huv'.2.2.2, hze, huv.2.2.2]
      have hveq : v' = v := by rw [← huv'.2.1, hze, huv.2.1]
      by_cases hv₀R : 1 + ε ≤ ‖v₀‖
      · have hge := (s24cCornerVPush_props hε0 hδv0 hδy0
          (hlam1A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam1A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.1 hv₀R
        change 1 + ε ≤ ‖v'‖ at hge; rw [hveq] at hge; linarith
      · push Not at hv₀R
        have hl1 : lam1A (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
          dsimp only [lam1A]; rw [hu₀.2.2.1, hu₀.2.2.2, hu₀.2.1, hθeq, hφeq]
          rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hαc0]; linarith [max_le hθ hφ]),
              Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one]
        have hqP : ((θ₀, φ₀), v₀) ∈ P_cor := ⟨by rw [hθeq]; linarith, by rw [hφeq]; linarith, by linarith, p, hp, hz₀eq.symm⟩
        have hgap := hPcor_gap ((θ₀, φ₀), v₀) hqP
        have hdy : δ_y ≤ |v₀ 1| := by
          have hm : max (r2bThetaAbsAlphaClamped θ₀.1) (r2bThetaAbsAlphaClamped φ₀.1) ≤ α_c := by
            rw [hθeq, hφeq]; exact max_le hθ hφ
          have hax := hgap.1
          have hlt : max (r2bThetaAbsAlphaClamped θ₀.1) (r2bThetaAbsAlphaClamped φ₀.1) < m_ax := by linarith
          have : m_ax ≤ |v₀ 1| := by
            rcases le_total (max (r2bThetaAbsAlphaClamped θ₀.1) (r2bThetaAbsAlphaClamped φ₀.1)) |v₀ 1| with h | h
            · rwa [max_eq_right h] at hax
            · rw [max_eq_left h] at hax; linarith
          dsimp only [δ_y]; linarith
        have heq_n := (s24cCornerVPush_props hε0 hδv0 hδy0
          (hlam1A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam1A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.2.2
          hl1 hv₀R.le hgap.2.1 hgap.2.2 hdy
        change ‖v'‖ = 1 + ε at heq_n; rw [hveq] at heq_n; linarith
    · rw [hf1A_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_cor z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hfp ⟨_, hzt, hEq.symm⟩
  exact ⟨α_c, f_1A, hαc0, by linarith, hf1A_cont, hf1A_bdry, hf1A_avoid, hf1A_shell, hf1A_clear⟩

set_option maxHeartbeats 1600000 in
/-- **Step 1B (`s32c_sub24_clear_corner_step1B`)**:
Applies `s24cCornerAlphaScale` with `ε_1B := (3/4)*ε`, upgrading `{α_θ ≤ α_c ∧ α_φ ≤ α_c} × ball 0 (1 + ε)`
clearance to full `{α_θ < α₂ ∧ α_φ < α₂} × closedBall 0 (1 + 3ε/4)` clearance while avoiding
`K_avoid ∪ v0AllCapBdy Qv`! -/
private theorem s32c_sub24_clear_corner_step1B
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α_c α₂ ε ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hαc0 : 0 < α_c) (hαc_lt2 : α_c < α₂) (hα₂lt : α₂ < 1 / 4)
    (hval2 : swarmNarrowPinchAngle ρ α₂ = 1256 / 10000)
    (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32) (hε_ext : 2 * ε < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {η_r : ControlRadius} {c : ℝ} {p₀ : M} {K_avoid : Set M}
    {ρ' : ℝ} (hρ'0 : 0 < ρ') {Φ_col : Euc4 → M}
    (hKcor_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
          r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆
        (S1.t k).torusOpenDom j)
    (hKcor_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
          r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hKcor_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α₂ → r2bThetaAbsAlphaClamped φ.1 ≤ α₂ → ‖v‖ ≤ 1 + 2 * ε →
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v))) < c * η_r (r p₀) ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉
        K_avoid ∪ Φ_col '' Metric.thickening ρ' parabLensBdry4D)
    {f_1A : Euc 2 → M} (hf1A_cont : ContinuousOn f_1A parabLens2D)
    (hf1A_bdry : ∀ p ∈ parabLensBdry2D, f_1A p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf1A_avoid : Disjoint (f_1A '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf1A_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_1A p)) < c * η_r (r p₀))
    (hf1A_clear : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_c → r2bThetaAbsAlphaClamped φ.1 ≤ α_c → ‖v‖ < 1 + ε →
      f_1A p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f_1B : Euc 2 → M,
      ContinuousOn f_1B parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_1B p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_1B '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_1B p)) < c * η_r (r p₀)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α₂ → r2bThetaAbsAlphaClamped φ.1 < α₂ →
        ‖v‖ ≤ 1 + (3 / 4 : ℝ) * ε →
        f_1B p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let CorSet : Set (BoundaryS1 × BoundaryS1) :=
    {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂}
  have hCor_cpt : IsCompact CorSet :=
    ((isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_fst) continuous_const).inter
     (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_snd) continuous_const)).isCompact
  let K_cor : Set Euc4 := mkT '' (CorSet ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKcor_cpt : IsCompact K_cor := (hCor_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε))).image hmkT_c
  have hKcor_dom : K_cor ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    exact (s32c_sub24_unpack_of_norm_le ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).1
  have hQ_gt_cor : ∀ θ φ : BoundaryS1, r2bThetaAbsAlphaClamped θ.1 ≤ α₂ →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ h => by
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) h
    nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
  have hOpen_cor : ∀ a rad : ℝ, IsOpen {z ∈ r2bTorusUnpackDom |
      max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have hα1_c : ContinuousOn (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) r2bTorusUnpackDom :=
      continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackTheta
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).1
    have hα2_c : ContinuousOn (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) r2bTorusUnpackDom :=
      continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackPhi
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).2
    have h1 : IsOpen (r2bTorusUnpackDom ∩ (fun z => max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) ⁻¹' Set.Iio a) :=
      ((continuous_fst.max continuous_snd).comp_continuousOn (hα1_c.prodMk hα2_c)).isOpen_inter_preimage
        r2bTorusUnpackDom_isOpen isOpen_Iio
    have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) :=
      contDiffOn_r2bTorusUnpackV.continuousOn.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have heq : (r2bTorusUnpackDom ∩ (fun z => max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) =
        {z ∈ r2bTorusUnpackDom | max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := by
      ext z; simp [and_left_comm, and_assoc]
    rw [← heq]; exact h1.inter h2
  have hunpack_cor : ∀ z ∈ r2bTorusUnpackDom,
      max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) ≤ α₂ →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε → z ∈ K_cor := fun z hz ha hv =>
    ⟨((⟨_, (s32c_sub24_unpack_sphere_mem hz).1⟩, ⟨_, (s32c_sub24_unpack_sphere_mem hz).2⟩),
      r2bTorusUnpackV z), ⟨⟨le_trans (le_max_left _ _) ha, le_trans (le_max_right _ _) ha⟩,
      mem_closedBall_zero_iff.mpr hv⟩, r2bTorusUnpack_reconstruct hz⟩
  let ε_1B : ℝ := (3 / 4 : ℝ) * ε
  have hε1B0 : 0 < ε_1B := by dsimp only [ε_1B]; linarith
  let Ψ₁B : Euc4 → Euc4 := fun z =>
    let a := r2bThetaRawAlpha (r2bTorusUnpackTheta z)
    let b := r2bThetaRawAlpha (r2bTorusUnpackPhi z)
    let s := s24cCornerAlphaScale α_c α₂ ε_1B ‖r2bTorusUnpackV z‖ a b
    torusThickMap (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a) torusAntiE0))
      (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b) torusAntiE0)) (r2bTorusUnpackV z)
  let V₁B : Set Euc4 := {z ∈ r2bTorusUnpackDom |
    max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) < α₂ ∧
    ‖r2bTorusUnpackV z‖ < 1 + ε}
  have hΨ₁B_c : ContinuousOn Ψ₁B K_cor := by
    have ha_c : ContinuousOn (fun z => r2bThetaRawAlpha (r2bTorusUnpackTheta z)) r2bTorusUnpackDom :=
      s32c_sub24_continuous_rawAlpha.comp_continuousOn s32c_sub24_continuousOn_unpackTheta
    have hb_c : ContinuousOn (fun z => r2bThetaRawAlpha (r2bTorusUnpackPhi z)) r2bTorusUnpackDom :=
      s32c_sub24_continuous_rawAlpha.comp_continuousOn s32c_sub24_continuousOn_unpackPhi
    have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
    have htriple_c : ContinuousOn (fun z : Euc4 =>
        (‖r2bTorusUnpackV z‖, (r2bThetaRawAlpha (r2bTorusUnpackTheta z),
          r2bThetaRawAlpha (r2bTorusUnpackPhi z)))) r2bTorusUnpackDom :=
      hv_c.norm.prodMk (ha_c.prodMk hb_c)
    have hs_c : ContinuousOn (fun z => s24cCornerAlphaScale α_c α₂ ε_1B ‖r2bTorusUnpackV z‖
        (r2bThetaRawAlpha (r2bTorusUnpackTheta z)) (r2bThetaRawAlpha (r2bTorusUnpackPhi z))) r2bTorusUnpackDom := by
      have h := (continuous_s24cCornerAlphaScale (α_c := α_c) (α₂ := α₂) (ε := ε_1B) hαc0).comp_continuousOn htriple_c
      exact h
    have h1_c := (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp s32c_sub24_continuous_rotAnti).comp_continuousOn (hs_c.mul ha_c)
    have h2_c := (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp s32c_sub24_continuous_rotAnti).comp_continuousOn (hs_c.mul hb_c)
    exact (s32c_torusThickMap_continuous.comp_continuousOn ((h1_c.prodMk h2_c).prodMk hv_c)).mono hKcor_dom
  have hΨ₁B_maps : ∀ z ∈ K_cor, Ψ₁B z ∈ K_cor := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    obtain ⟨_, hab_θ, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    obtain ⟨_, hab_φ, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    set a := r2bThetaRawAlpha θ.1; set b := r2bThetaRawAlpha φ.1
    set s := s24cCornerAlphaScale α_c α₂ ε_1B ‖v‖ a b
    have hpr := s24cCornerAlphaScale_props (r := ‖v‖) (a := a) (b := b) hαc0 hαc_lt2 hε1B0
    have hmax_le : max |s * a| |s * b| ≤ α₂ := hpr.2.1.trans (max_le (max_le hab_θ hab_φ) le_rfl)
    let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a) torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b) torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hθ'a := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith [le_max_left |s * a| |s * b|]) (Equiv.apply_symm_apply _ _)).2
    have hφ'a := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith [le_max_right |s * a| |s * b|]) (Equiv.apply_symm_apply _ _)).2
    exact ⟨((θ', φ'), v), ⟨⟨by rw [hθ'a]; exact (le_max_left _ _).trans hmax_le,
      by rw [hφ'a]; exact (le_max_right _ _).trans hmax_le⟩, hv⟩,
      by dsimp only [Ψ₁B, θ', φ', s, a, b]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₁B_id : ∀ z ∈ K_cor, z ∉ V₁B → Ψ₁B z = z := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩ hnot
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    obtain ⟨_, hab_θ, heq_θ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    obtain ⟨_, hab_φ, heq_φ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    have hcl_θ := (r2b_absAlpha_of_rotAnti (by linarith) heq_θ).2
    have hcl_φ := (r2b_absAlpha_of_rotAnti (by linarith) heq_φ).2
    have hor : α₂ ≤ max |r2bThetaRawAlpha θ.1| |r2bThetaRawAlpha φ.1| ∨ 1 + (5 / 4 : ℝ) * ε_1B ≤ ‖v‖ := by
      have hc' : α₂ ≤ max (r2bThetaAbsAlphaClamped θ.1) (r2bThetaAbsAlphaClamped φ.1) ∨ 1 + ε ≤ ‖v‖ := by
        by_contra h; push Not at h; exact hnot ⟨hu.1, by rw [hu.2.2.1, hu.2.2.2]; exact h.1, by rw [hu.2.1]; exact h.2⟩
      rcases hc' with ha | hr
      · left; rwa [← hcl_θ, ← hcl_φ]
      · right; dsimp only [ε_1B]; linarith
    have hs1 : s24cCornerAlphaScale α_c α₂ ε_1B ‖v‖ (r2bThetaRawAlpha θ.1) (r2bThetaRawAlpha φ.1) = 1 :=
      (s24cCornerAlphaScale_props hαc0 hαc_lt2 hε1B0).2.2.1 hor
    dsimp only [Ψ₁B]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hs1, one_mul, one_mul, ← heq_θ, ← heq_φ,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨f_1B, hf1B_cont, hf1B_on, hf1B_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKcor_cpt hKcor_sub
      (hOpen_cor α₂ (1 + ε))
      (fun z hz => hunpack_cor z hz.1 hz.2.1.le (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKcor_inj hΨ₁B_c hΨ₁B_maps hΨ₁B_id hf1A_cont
  refine ⟨f_1B, hf1B_cont, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hf1B_out p fun ⟨z, hzV, hzeq⟩ => by
      rcases hunpack_cor z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]) with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
      have hcol : Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D :=
        ⟨_, Metric.self_subset_thickening hρ'0 _ ⟨by simp, by simp, hp.1, hp.2⟩, rfl⟩
      rw [← hf1A_bdry p hp, ← hzeq] at hcol
      exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hcol), hf1A_bdry p hp]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfa : f_1A p ∈ G '' K_cor
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hf1B_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · rcases hΨ₁B_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, hEq⟩
        rw [← hEq] at hKa; exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
        obtain ⟨_, hab_θ, heq_θ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
        obtain ⟨_, hab_φ, heq_φ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
        set a := r2bThetaRawAlpha θ.1; set b := r2bThetaRawAlpha φ.1
        set s := s24cCornerAlphaScale α_c α₂ ε_1B ‖v‖ a b
        have hpr := s24cCornerAlphaScale_props (r := ‖v‖) (a := a) (b := b) hαc0 hαc_lt2 hε1B0
        have hs1 : 1 ≤ s := hpr.1
        have hmax_le : max |s * a| |s * b| ≤ α₂ := hpr.2.1.trans (max_le (max_le hab_θ hab_φ) le_rfl)
        let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a) torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b) torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hθ'eq : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D (s * a) torusAntiE0 := Equiv.apply_symm_apply _ _
        have hφ'eq : swarmPuncDiskDiffeo2D.toEquiv φ'.1 = rotAngle2D (s * b) torusAntiE0 := Equiv.apply_symm_apply _ _
        have hθ'a : r2bThetaAbsAlphaClamped θ'.1 ≤ α₂ := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith [le_max_left |s * a| |s * b|]) hθ'eq).2]; exact (le_max_left _ _).trans hmax_le
        have hΨeq : Ψ₁B (torusThickMap θ.1 φ.1 v) = torusThickMap θ'.1 φ'.1 v := by
          dsimp only [Ψ₁B, θ', φ', s, a, b]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, (hExt_eq θ' φ' v (hQ_gt_cor θ' φ' hθ'a) (by linarith)).2, s24c_v0AllCapBdy_eq_union] at hKb
        have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by linarith)
        have hval_q : swarmNarrowPinchAngle ρ α₂ ≤ 1 / 4 := by linarith [hval2]
        rcases hKb with hA | hB
        · obtain ⟨s', hs'b, hφ's, hvw⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ' φ' (hv54 0) (hv54 1)).mp hA
          rw [hφ'eq, s32c_sub24_pinch_rotAnti (by linarith [le_max_right |s * a| |s * b|])] at hφ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hs'_eq := s32c_sub24_pinch_rotAnti_eq_val hρ0 hρ1 ((le_max_right _ _).trans hmax_le)
            hval_q hs'abs hφ's
          have hsn_le := s32c_sub24_pinch_abs_mono hρ0 hρ1
            (show |b| ≤ |s * b| by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s)]; nlinarith [abs_nonneg b])
          have hsb : (swarmNarrowPinchAngle ρ b) ^ 2 + (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            have hsq : (swarmNarrowPinchAngle ρ b) ^ 2 ≤ s' ^ 2 := by
              rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ (s * b))]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ b)]
            linarith
          have hKbA : f_1A p ∈ s24cKbA Qv := by
            rw [← hzeq]; dsimp only [G, mkT]; rw [(hExt_eq θ φ v (hQ_gt_cor θ φ hθ) (by linarith)).2]
            rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ b, hsb, by rw [heq_φ, s32c_sub24_pinch_rotAnti (by linarith)], hvw⟩
          exact Set.disjoint_left.mp hf1A_avoid ⟨p, hp, rfl⟩ (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inl hKbA))
        · obtain ⟨s', hs'b, hθ's, hvw⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ' φ' (hv54 0) (hv54 1)).mp hB
          rw [hθ'eq, s32c_sub24_pinch_rotAnti (by linarith [le_max_left |s * a| |s * b|])] at hθ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hs'_eq := s32c_sub24_pinch_rotAnti_eq_val hρ0 hρ1 ((le_max_left _ _).trans hmax_le)
            hval_q hs'abs hθ's
          have hsn_le := s32c_sub24_pinch_abs_mono hρ0 hρ1
            (show |a| ≤ |s * a| by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s)]; nlinarith [abs_nonneg a])
          have hsb : (swarmNarrowPinchAngle ρ a) ^ 2 + (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            have hsq : (swarmNarrowPinchAngle ρ a) ^ 2 ≤ s' ^ 2 := by
              rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ (s * a))]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ a)]
            linarith
          have hKbB : f_1A p ∈ v6StepDKbB Qv := by
            rw [← hzeq]; dsimp only [G, mkT]; rw [(hExt_eq θ φ v (hQ_gt_cor θ φ hθ) (by linarith)).2]
            rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ a, hsb, by rw [heq_θ, s32c_sub24_pinch_rotAnti (by linarith)], hvw⟩
          exact Set.disjoint_left.mp hf1A_avoid ⟨p, hp, rfl⟩ (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inr hKbB))
    · rw [hf1B_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_cor z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf1A_avoid ⟨p, hp, rfl⟩ hmem
  · intro p hp
    by_cases hfa : f_1A p ∈ G '' K_cor
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hf1B_on p z hz hzeq.symm]
      rcases hΨ₁B_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, hEq⟩
      rw [← hEq]; exact (hKcor_ok θ φ v hθ hφ (mem_closedBall_zero_iff.mp hv)).1
    · rw [hf1B_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_cor z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩]
      exact hf1A_shell p hp
  · intro p hp θ φ v hθ hφ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_cor :=
      ⟨((θ, φ), v), ⟨⟨hθ.le, hφ.le⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfa : f_1A p ∈ G '' K_cor
    · rcases hfa with ⟨z₀, hz₀, hz₀eq⟩
      rw [hf1B_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKcor_inj (hΨ₁B_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
      have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      obtain ⟨_, hab_θ₀, heq_θ₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ₀
      obtain ⟨_, hab_φ₀, heq_φ₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ₀
      set a₀ := r2bThetaRawAlpha θ₀.1; set b₀ := r2bThetaRawAlpha φ₀.1
      set s := s24cCornerAlphaScale α_c α₂ ε_1B ‖v₀‖ a₀ b₀
      have hpr := s24cCornerAlphaScale_props (r := ‖v₀‖) (a := a₀) (b := b₀) hαc0 hαc_lt2 hε1B0
      have hmax_le : max |s * a₀| |s * b₀| ≤ α₂ := hpr.2.1.trans (max_le (max_le hab_θ₀ hab_φ₀) le_rfl)
      let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a₀) torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b₀) torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hΨeq : Ψ₁B (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ'.1 φ'.1 v₀ := by
        dsimp only [Ψ₁B, θ', φ', s, a₀, b₀]; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have hu' := s32c_sub24_unpack_of_norm_le (θ := θ') (φ := φ') (hv₀_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.trans (by linarith))
      have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
      have hθeq : θ'.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
      have hφeq : φ'.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
      have hαc_le : α_c ≤ max |a₀| |b₀| := by
        by_contra hlt; push Not at hlt
        have hcl_θ := (r2b_absAlpha_of_rotAnti (by linarith) heq_θ₀).2
        have hcl_φ := (r2b_absAlpha_of_rotAnti (by linarith) heq_φ₀).2
        exact hf1A_clear p hp θ₀ φ₀ v₀ (by rw [hcl_θ]; exact (le_max_left _ _).trans hlt.le)
          (by rw [hcl_φ]; exact (le_max_right _ _).trans hlt.le) (by rw [hveq]; linarith) hz₀eq.symm
      have hmax_eq : max |s * a₀| |s * b₀| = α₂ :=
        hpr.2.2.2 (by rw [hveq]; exact hv) hαc_le (max_le hab_θ₀ hab_φ₀)
      have hθ'c := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith [le_max_left |s * a₀| |s * b₀|])
        (Equiv.apply_symm_apply _ _)).2
      have hφ'c := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith [le_max_right |s * a₀| |s * b₀|])
        (Equiv.apply_symm_apply _ _)).2
      rw [hθeq] at hθ'c; rw [hφeq] at hφ'c
      have : max (r2bThetaAbsAlphaClamped θ.1) (r2bThetaAbsAlphaClamped φ.1) = α₂ := by rw [hθ'c, hφ'c]; exact hmax_eq
      linarith [max_lt hθ hφ]
    · rw [hf1B_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_cor z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hfa ⟨_, hzt, hEq.symm⟩

/-- **Steps 0 + 1A + 1B (`s32c_sub24_clear_corner_bAbB_free`)**:
Composes `s32c_sub24_clear_corner_step0_1A` and `s32c_sub24_clear_corner_step1B`. -/
private theorem s32c_sub24_clear_corner_bAbB_free
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α₀ α₀' α₂ ε ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hα₀0 : 0 < α₀) (hα₀lt : α₀ < α₀') (hα₀'lt : α₀' < α₂) (hα₂lt : α₂ < 1 / 4)
    (hval0' : swarmNarrowPinchAngle ρ α₀' = 1 / 9)
    (hval2 : swarmNarrowPinchAngle ρ α₂ = 1256 / 10000)
    (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32) (hε_ext : 2 * ε < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {η_r : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r x - η_r y| ≤ L * dist x y)
    {p₀ : M} {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ' parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ' parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) (K_avoid ∪ v0AllCapBdy Qv))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r (r p₀))
    (hKcor_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
          r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆
        (S1.t k).torusOpenDom j)
    (hKcor_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
          r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hKcor_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α₂ → r2bThetaAbsAlphaClamped φ.1 ≤ α₂ → ‖v‖ ≤ 1 + 2 * ε →
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v))) < c * η_r (r p₀) ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉
        K_avoid ∪ Φ_col '' Metric.thickening ρ' parabLensBdry4D)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r (r p₀)) :
    ∃ f_1B : Euc 2 → M,
      ContinuousOn f_1B parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_1B p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_1B '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_1B p)) < c * η_r (r p₀)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α₂ → r2bThetaAbsAlphaClamped φ.1 < α₂ →
        ‖v‖ ≤ 1 + (3 / 4 : ℝ) * ε →
        f_1B p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  obtain ⟨α_c, f_1A, hαc0, hαc_lt, hf1A_c, hf1A_b, hf1A_a, hf1A_s, hf1A_cl⟩ :=
    s32c_sub24_clear_corner_step0_1A Qv hLift hCorner_pw S1 k j m sgn
      hα0 hα200 hρ0 hρ8 hα₀0 hα₀lt hα₀'lt hα₂lt hval0' hval2 hε0 hε32 hε_ext hExt_eq
      hc hL hcL hη_lip hK_cl hρ'0 hρ'1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hKcor_sub hKcor_inj hKcor_ok hf_cont hf_bdry hf_avoid hf_shell
  exact s32c_sub24_clear_corner_step1B Qv hLift hCorner_pw S1 k j m sgn
    hα0 hα200 hρ0 hρ8 hαc0 (by linarith) hα₂lt hval2 hε0 hε32 hε_ext hExt_eq
    hρ'0 hKcor_sub hKcor_inj hKcor_ok hf1A_c hf1A_b hf1A_a hf1A_s hf1A_cl

end CornerClear

/-! ## Section 3: Steps 2 & 3 — Single-Strip Clearances (`b_B` Strip then `b_A` Strip) -/

section StripClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2400000 in
/-- **Step 2 (`s32c_sub24_clear_stripB_bAbB_free`)**:
Given `f` already clearing `{α_θ < α₂ ∧ α_φ < α₂} × closedBall 0 (1 + 2*ε₁)`, clears
`{α_θ < α_s} × S¹ × closedBall 0 (1 + ε₁/2)` while keeping `φ` fixed (hence preserving `α₂ ≤ α_φ`
and `s24cKbA Qv`-avoidance) and avoiding `K_avoid ∪ v0AllCapBdy Qv`! -/
private theorem s32c_sub24_clear_stripB_bAbB_free
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α₀ α₀' α₁ α_s α₂ ε₁ ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hα₀0 : 0 < α₀) (hα₀lt : α₀ < α₀') (hα₀'lt : α₀' < α₁) (hα₁lt : α₁ < α_s) (hαslt : α_s < α₂) (hα₂lt : α₂ < 1 / 4)
    (hval0' : swarmNarrowPinchAngle ρ α₀' = 1 / 9)
    (hval1 : swarmNarrowPinchAngle ρ α₁ = 1252 / 10000)
    (hvals : swarmNarrowPinchAngle ρ α_s = 1254 / 10000)
    (hε10 : 0 < ε₁) (hε1_32 : ε₁ ≤ 1 / 32) (hε1_ext : 2 * ε₁ < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {K_avoid U_shell : Set M}
    (hKstrip_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁))) ⊆ (S1.t k).torusOpenDom j)
    (hKstrip_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁))))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hKstrip_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_s → ‖v‖ ≤ 1 + 2 * ε₁ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ U_shell ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ K_avoid ∪ f '' parabLensBdry2D)
    (hf_noCor : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 < α₂ → r2bThetaAbsAlphaClamped φ.1 < α₂ →
      ‖v‖ ≤ 1 + 2 * ε₁ → f p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = f p) ∧
      Disjoint (f₂ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      f₂ '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + ε₁ / 2 →
        f₂ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let BandB : Set (BoundaryS1 × BoundaryS1) := {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s}
  have hBandB_cpt : IsCompact BandB :=
    (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_fst) continuous_const).isCompact
  let K_sB : Set Euc4 := mkT '' (BandB ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁))
  have hKsB_cpt : IsCompact K_sB := (hBandB_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε₁))).image hmkT_c
  have hKsB_dom : K_sB ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    exact (s32c_sub24_unpack_of_norm_le ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).1
  have hQ_gt_B : ∀ θ φ : BoundaryS1, r2bThetaAbsAlphaClamped θ.1 ≤ α_s →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ h => by
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) h
    nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
  have hNot_KbA_of_ge : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_s → α₁ ≤ r2bThetaAbsAlphaClamped φ.1 → ‖v‖ ≤ 1 + 2 * ε₁ →
      G (torusThickMap θ.1 φ.1 v) ∉ s24cKbA Qv := fun θ φ v hθ hφ hv hA => by
    dsimp only [G] at hA
    rw [(hExt_eq θ φ v (hQ_gt_B θ φ hθ) (by linarith)).2] at hA
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    obtain ⟨s, hsb, hφs, _⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
      θ φ (hv54 0) (hv54 1)).mp hA
    have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
    exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hφ hs hφs
  have hOpen_B : ∀ a rad : ℝ, IsOpen {z ∈ r2bTorusUnpackDom |
      r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have h1 : IsOpen (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio a) :=
      (continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackTheta
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).1).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) :=
      contDiffOn_r2bTorusUnpackV.continuousOn.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) =
        {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
          ‖r2bTorusUnpackV z‖ < rad} := by ext z; simp [and_left_comm, and_assoc]
    rw [← heq]; exact h1.inter h2
  have hunpack_B : ∀ z ∈ r2bTorusUnpackDom, r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ≤ α_s →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε₁ → z ∈ K_sB := fun z hz ha hv =>
    ⟨((⟨_, (s32c_sub24_unpack_sphere_mem hz).1⟩, ⟨_, (s32c_sub24_unpack_sphere_mem hz).2⟩),
      r2bTorusUnpackV z), ⟨ha, mem_closedBall_zero_iff.mpr hv⟩, r2bTorusUnpack_reconstruct hz⟩
  -- Compactness gap `δ_v > 0` for `|v 0 - r2bVWall (v 1)|` on `{α_θ ≤ α₀'} × S¹ × closedBall 0 (1 + 2ε₁)`:
  have hex_δv : ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α₀' → ‖v‖ ≤ 1 + 2 * ε₁ → f p = G (torusThickMap θ.1 φ.1 v) →
      δ_v ≤ |v 0 - r2bVWall (v 1)| := by
    let P_hit : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      {q | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε₁ ∧ G (mkT q) ∈ f '' parabLens2D}
    have hf_cl : IsClosed (f '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
    have hP_cpt : IsCompact P_hit := by
      let B := BandB ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁)
      have hB_cpt : IsCompact B := hBandB_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε₁))
      have hGm_c : ContinuousOn (G ∘ mkT) B :=
        (((S1.t k).htor_cd j).continuousOn.mono hKstrip_sub).comp hmkT_c.continuousOn fun q hq => ⟨q, hq, rfl⟩
      have h1_cl : IsClosed {q : (BoundaryS1 × BoundaryS1) × Euc 2 |
          r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε₁} :=
        (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
          (continuous_fst.comp continuous_fst)) continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const)
      have hPeq : P_hit = (B ∩ (G ∘ mkT) ⁻¹' (f '' parabLens2D)) ∩
          {q | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε₁} := by
        ext q; constructor
        · intro h; exact ⟨⟨⟨h.1.trans (by linarith), mem_closedBall_zero_iff.mpr h.2.1⟩, h.2.2⟩, h.1, h.2.1⟩
        · rintro ⟨⟨_, h3⟩, h1, h2⟩; exact ⟨h1, h2, h3⟩
      rw [hPeq]
      exact (hB_cpt.inter_right h1_cl).of_isClosed_subset
        ((hGm_c.preimage_isClosed_of_isClosed hB_cpt.isClosed hf_cl).inter h1_cl) fun q hq => ⟨hq.1.1, hq.2⟩
    by_cases hne : P_hit.Nonempty
    · have hgap_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => |q.2 0 - r2bVWall (q.2 1)|) :=
        (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).sub
          (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).abs
      obtain ⟨q₀, hq₀P, hq₀_min⟩ := hP_cpt.exists_isMinOn hne hgap_c.continuousOn
      have hpos : 0 < |q₀.2 0 - r2bVWall (q₀.2 1)| := by
        rw [abs_pos, sub_ne_zero]; intro hvw
        have hv54 : ∀ i : Fin 2, |q₀.2 i| < 5 / 4 := fun i =>
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₀.2 i).trans hq₀P.2.1).trans_lt (by linarith)
        obtain ⟨_, hab, hr⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := q₀.1.1) (by linarith) hq₀P.1
        have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
        have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1)| ≤ 1 / 9 := by
          rw [abs_le]; constructor
          · have := hsm (abs_le.mp hab).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
          · exact (hsm (abs_le.mp hab).2).trans_eq hval0'
        have hβ := s32c_sub24_beta_lt sgn hα0 hα200 hρ0 hρ8 hε1_32 hq₀P.2.1
        have hsb : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1)) ^ 2 +
            (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have h1 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1))]
          have h2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1))]
          linarith
        have hKbB : G (mkT q₀) ∈ v6StepDKbB Qv := by
          dsimp only [G, mkT]
          rw [(hExt_eq q₀.1.1 q₀.1.2 q₀.2 (hQ_gt_B q₀.1.1 q₀.1.2 (hq₀P.1.trans (by linarith))) (by linarith [hq₀P.2.1])).2]
          rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 q₀.1.1 q₀.1.2 (hv54 0) (hv54 1)]
          exact ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.1.1), hsb,
            by rw [hr, s32c_sub24_pinch_rotAnti (by linarith)], hvw⟩
        exact Set.disjoint_left.mp hf_avoid hq₀P.2.2 (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inr hKbB))
      exact ⟨|q₀.2 0 - r2bVWall (q₀.2 1)|, hpos, fun p hp θ φ v hθ hv hfp => by
        have hmem : ((θ, φ), v) ∈ P_hit := ⟨hθ, hv, p, hp, hfp⟩
        exact hq₀_min hmem⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun p hp θ φ v hθ hv hfp => False.elim (by
        have : ((θ, φ), v) ∈ P_hit := ⟨hθ, hv, p, hp, hfp⟩; rw [hne] at this; exact this)⟩
  obtain ⟨δ_v, hδv0, hδv_gap⟩ := hex_δv
  -- Sub-step 2A: `r2bVWallPush` on `K_sB` holding `θ, φ` fixed!
  let lam2A : Euc4 → ℝ := fun z =>
    Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀)) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2))
  let Ψ₂A : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (r2bVWallPush ε₁ δ_v (lam2A z) (r2bTorusUnpackV z))
  let V₂A : Set Euc4 := {z ∈ r2bTorusUnpackDom |
    r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α₁ ∧ ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε₁}
  have hlam2A_01 : ∀ z, 0 ≤ lam2A z ∧ lam2A z ≤ 1 := fun z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      have ha0 := Real.smoothTransition.nonneg ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀))
      have ha1 := Real.smoothTransition.le_one ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀))
      have hb0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2))
      have hb1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2))
      dsimp only [lam2A]; nlinarith⟩
  have hΨ₂A_c : ContinuousOn Ψ₂A K_sB := by
    have hv_c := contDiffOn_r2bTorusUnpackV.continuousOn
    have hl_c : ContinuousOn lam2A r2bTorusUnpackDom :=
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub
        (continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackTheta
          fun z hz => (s32c_sub24_unpack_sphere_mem hz).1)).div_const _)).mul
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub hv_c.norm).div_const _))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((s32c_sub24_continuousOn_unpackTheta.prodMk s32c_sub24_continuousOn_unpackPhi).prodMk
        ((continuous_r2bVWallPush hε10 hδv0).comp_continuousOn (hl_c.prodMk hv_c)))).mono hKsB_dom
  have hΨ₂A_maps : ∀ z ∈ K_sB, Ψ₂A z ∈ K_sB := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    have hp := (r2bVWallPush_props hε10 hδv0
      (hlam2A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam2A_01 (torusThickMap θ.1 φ.1 v)).2 v).1
    exact ⟨((θ, φ), r2bVWallPush ε₁ δ_v (lam2A (torusThickMap θ.1 φ.1 v)) v),
      ⟨hθ, mem_closedBall_zero_iff.mpr (hp.trans (max_le hv_le (by linarith)))⟩,
      by dsimp only [Ψ₂A]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₂A_id : ∀ z ∈ K_sB, z ∉ V₂A → Ψ₂A z = z := fun z hz hnot => by
    have hzd := hKsB_dom hz
    have hlam0 : lam2A z = 0 := by
      have hor : α₁ ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∨ 1 + (7 / 4 : ℝ) * ε₁ ≤ ‖r2bTorusUnpackV z‖ := by
        by_contra h; push Not at h; exact hnot ⟨hzd, h.1, h.2⟩
      dsimp only [lam2A]
      rcases hor with ha | hv
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
      · have hz2 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₁ - ‖r2bTorusUnpackV z‖) / (ε₁ / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz2, mul_zero]
    dsimp only [Ψ₂A]; rw [hlam0, r2bVWallPush_zero, r2bTorusUnpack_reconstruct hzd]
  obtain ⟨f_a, hfa_cont, hfa_on, hfa_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKsB_cpt hKstrip_sub
      (hOpen_B α₁ (1 + (7 / 4) * ε₁))
      (fun z hz => hunpack_B z hz.1 (by linarith [hz.2.1]) (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKstrip_inj hΨ₂A_c hΨ₂A_maps hΨ₂A_id hf_cont
  have hfa_bdry : ∀ p ∈ parabLensBdry2D, f_a p = f p := fun p hp =>
    hfa_out p fun ⟨z, hzV, hzeq⟩ => by
      rcases hunpack_B z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]) with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
      exact (hKstrip_ok θ φ v hθ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr ⟨p, hp, hzeq.symm⟩)
  have hfa_noCor : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_s → r2bThetaAbsAlphaClamped φ.1 < α₂ →
      ‖v‖ ≤ 1 + 2 * ε₁ → f_a p ≠ G (torusThickMap θ.1 φ.1 v) := fun p hp θ φ v hθ hφ hv hEq => by
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_sB := ⟨((θ, φ), v), ⟨hθ, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    by_cases hfp : f p ∈ G '' K_sB
    · rcases hfp with ⟨z₀, hz₀, hz₀eq⟩
      rw [hfa_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKstrip_inj (hΨ₂A_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hθ₀, hv₀⟩, rfl⟩
      have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε₁ := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      set v' := r2bVWallPush ε₁ δ_v (lam2A (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε₁ :=
        ((r2bVWallPush_props hε10 hδv0
          (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1).trans (max_le hv₀_le (by linarith))
      have hΨeq : Ψ₂A (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ₂A, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have hu' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv'_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.trans (by linarith))
      have hφeq : φ₀.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
      exact hf_noCor p hp θ₀ φ₀ v₀ (lt_of_le_of_lt hθ₀ hαslt) (by rw [hφeq]; exact hφ) hv₀_le hz₀eq.symm
    · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_B z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hfp ⟨_, hzt, hEq.symm⟩
  have hfa_avoid : Disjoint (f_a '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfp : f p ∈ G '' K_sB
    · rcases hfp with ⟨z, hz, hzeq⟩
      rw [hfa_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · rcases hΨ₂A_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, hEq⟩
        rw [← hEq] at hKa; exact (hKstrip_ok θ φ v hθ (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
        have hφ2 : α₂ ≤ r2bThetaAbsAlphaClamped φ.1 := by
          by_contra hlt; push Not at hlt; exact hf_noCor p hp θ φ v (lt_of_le_of_lt hθ hαslt) hlt hv_le hzeq.symm
        set v' := r2bVWallPush ε₁ δ_v (lam2A (torusThickMap θ.1 φ.1 v)) v
        have hv'le : ‖v'‖ ≤ 1 + 2 * ε₁ :=
          ((r2bVWallPush_props hε10 hδv0
            (hlam2A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam2A_01 (torusThickMap θ.1 φ.1 v)).2 v).1).trans (max_le hv_le (by linarith))
        have hΨeq : Ψ₂A (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
          dsimp only [Ψ₂A, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        rcases hKb with hA | hB
        · exact hNot_KbA_of_ge θ φ v' hθ (by linarith) hv'le hA
        · by_cases hθ0' : r2bThetaAbsAlphaClamped θ.1 ≤ α₀'
          · have hvne : v 0 ≠ r2bVWall (v 1) := by
              have := hδv_gap p hp θ φ v hθ0' hv_le hzeq.symm
              intro heq; rw [heq, sub_self, abs_zero] at this; linarith
            have hv'ne := (r2bVWallPush_props hε10 hδv0
              (hlam2A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam2A_01 (torusThickMap θ.1 φ.1 v)).2 v).2.2.1 hvne
            rw [(hExt_eq θ φ v' (hQ_gt_B θ φ hθ) (by linarith)).2] at hB
            have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by linarith)
            obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hB
            exact hv'ne hvw'
          · push Not at hθ0'
            have hl0 : lam2A (torusThickMap θ.1 φ.1 v) = 0 := by
              dsimp only [lam2A]; rw [hu.2.2.1, Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
            have hveq : v' = v := by dsimp only [v']; rw [hl0, r2bVWallPush_zero]
            rw [hveq] at hB; change G (mkT ((θ, φ), v)) ∈ v6StepDKbB Qv at hB; rw [hzeq] at hB
            exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inr hB))
    · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_B z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ hmem
  have hfa_clear_α₀ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α₀ → ‖v‖ < 1 + ε₁ → f_a p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hθ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_sB :=
      ⟨((θ, φ), v), ⟨show r2bThetaAbsAlphaClamped θ.1 ≤ α_s by linarith, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfp : f p ∈ G '' K_sB
    · rcases hfp with ⟨z₀, hz₀, hz₀eq⟩
      rw [hfa_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKstrip_inj (hΨ₂A_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hθ₀, hv₀⟩, rfl⟩
      have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε₁ := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      set v' := r2bVWallPush ε₁ δ_v (lam2A (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε₁ :=
        ((r2bVWallPush_props hε10 hδv0
          (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1).trans (max_le hv₀_le (by linarith))
      have hΨeq : Ψ₂A (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ₂A, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have huv' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv'_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.le.trans (by linarith))
      have hθeq : θ₀.1 = θ.1 := by rw [← huv'.2.2.1, hze, huv.2.2.1]
      have hveq : v' = v := by rw [← huv'.2.1, hze, huv.2.1]
      by_cases hv₀R : 1 + ε₁ ≤ ‖v₀‖
      · have hge := (r2bVWallPush_props hε10 hδv0
          (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.1 hv₀R
        change 1 + ε₁ ≤ ‖v'‖ at hge; rw [hveq] at hge; linarith
      · push Not at hv₀R
        have hl1 : lam2A (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
          dsimp only [lam2A]; rw [hu₀.2.2.1, hu₀.2.1, hθeq]
          rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
              Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one]
        have hgap := hδv_gap p hp θ₀ φ₀ v₀ (by rw [hθeq]; linarith) hv₀_le hz₀eq.symm
        have heq_n := (r2bVWallPush_props hε10 hδv0
          (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam2A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.2.2 hl1 hv₀R.le hgap
        change ‖v'‖ = 1 + ε₁ at heq_n; rw [hveq] at heq_n; linarith
    · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_B z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hfp ⟨_, hzt, hEq.symm⟩
  -- Sub-step 2B: `s32cPushAlpha` on `θ`, holding `φ` and `v` fixed!
  let pushAlpha : ℝ → ℝ → ℝ := s32cPushAlpha ε₁ α₀ α_s
  have hpushAlpha_c : Continuous (fun p : ℝ × ℝ => pushAlpha p.1 p.2) := continuous_s32cPushAlpha
  have hpa_bounds : ∀ r α : ℝ, |α| ≤ α_s →
      |α| ≤ |pushAlpha r α| ∧ |pushAlpha r α| ≤ α_s ∧
      ((|α| = α_s ∨ 1 + (5 / 8 : ℝ) * ε₁ ≤ r) → pushAlpha r α = α) ∧
      (r ≤ 1 + ε₁ / 2 → α₀ ≤ |α| → |pushAlpha r α| = α_s) := fun r α hα_le =>
    s32cPushAlpha_props hε10 hα₀0 hα_le
  let Ψ₂B : Euc4 → Euc4 := fun z =>
    let α' := pushAlpha ‖r2bTorusUnpackV z‖ (r2bThetaRawAlpha (r2bTorusUnpackTheta z))
    torusThickMap (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0))
      (r2bTorusUnpackPhi z) (r2bTorusUnpackV z)
  let V₂B : Set Euc4 := {z ∈ r2bTorusUnpackDom |
    r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α_s ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 4 : ℝ) * ε₁}
  have hΨ₂B_c : ContinuousOn Ψ₂B K_sB := by
    have hv_c := contDiffOn_r2bTorusUnpackV.continuousOn
    have hpa_c := hpushAlpha_c.comp_continuousOn
      (hv_c.norm.prodMk (s32c_sub24_continuous_rawAlpha.comp_continuousOn s32c_sub24_continuousOn_unpackTheta))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp s32c_sub24_continuous_rotAnti).comp_continuousOn hpa_c).prodMk
        s32c_sub24_continuousOn_unpackPhi).prodMk hv_c)).mono hKsB_dom
  have hΨ₂B_maps : ∀ z ∈ K_sB, Ψ₂B z ∈ K_sB := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    obtain ⟨_, habs, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    set α' := pushAlpha ‖v‖ (r2bThetaRawAlpha θ.1)
    have hα'_le : |α'| ≤ α_s := (hpa_bounds ‖v‖ _ habs).2.1
    let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hθ'a := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith) (Equiv.apply_symm_apply _ _)).2
    exact ⟨((θ', φ), v), ⟨show r2bThetaAbsAlphaClamped θ'.1 ≤ α_s by rw [hθ'a]; exact hα'_le, hv⟩,
      by dsimp only [Ψ₂B, θ', α']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₂B_id : ∀ z ∈ K_sB, z ∉ V₂B → Ψ₂B z = z := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩ hnot
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    have hor : |r2bThetaRawAlpha θ.1| = α_s ∨ 1 + (5 / 8 : ℝ) * ε₁ ≤ ‖v‖ := by
      have hc' : α_s ≤ r2bThetaAbsAlphaClamped θ.1 ∨ 1 + (3 / 4 : ℝ) * ε₁ ≤ ‖v‖ := by
        by_contra h; push Not at h; exact hnot ⟨hu.1, by rw [hu.2.2.1]; exact h.1, by rw [hu.2.1]; exact h.2⟩
      rcases hc' with ha | hr
      · left; have := (r2b_absAlpha_of_rotAnti (by linarith) heq).2; linarith
      · right; linarith
    have hpa := (hpa_bounds ‖v‖ _ habs).2.2.1 hor
    dsimp only [Ψ₂B]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hpa, ← heq, Equiv.symm_apply_apply]
  obtain ⟨f₂, hf₂_cont, hf₂_on, hf₂_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKsB_cpt hKstrip_sub
      (hOpen_B α_s (1 + (3 / 4) * ε₁))
      (fun z hz => hunpack_B z hz.1 hz.2.1.le (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKstrip_inj hΨ₂B_c hΨ₂B_maps hΨ₂B_id hfa_cont
  refine ⟨f₂, hf₂_cont, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hf₂_out p fun ⟨z, hzV, hzeq⟩ => by
      rw [hfa_bdry p hp] at hzeq
      rcases hunpack_B z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]) with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
      exact (hKstrip_ok θ φ v hθ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr ⟨p, hp, hzeq.symm⟩), hfa_bdry p hp]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfa : f_a p ∈ G '' K_sB
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hf₂_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · rcases hΨ₂B_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, hEq⟩
        rw [← hEq] at hKa; exact (hKstrip_ok θ φ v hθ (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
        have hφ2 : α₂ ≤ r2bThetaAbsAlphaClamped φ.1 := by
          by_contra hlt; push Not at hlt; exact hfa_noCor p hp θ φ v hθ hlt hv_le hzeq.symm
        obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
        set α := r2bThetaRawAlpha θ.1; set α' := pushAlpha ‖v‖ α
        have hpa := hpa_bounds ‖v‖ α habs
        let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hθ'eq : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D α' torusAntiE0 := Equiv.apply_symm_apply _ _
        have hθ'a : r2bThetaAbsAlphaClamped θ'.1 ≤ α_s := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) hθ'eq).2]; exact hpa.2.1
        have hΨeq : Ψ₂B (torusThickMap θ.1 φ.1 v) = torusThickMap θ'.1 φ.1 v := by
          dsimp only [Ψ₂B, θ', α', α]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        rcases hKb with hA | hB
        · exact hNot_KbA_of_ge θ' φ v hθ'a (by linarith) hv_le hA
        · rw [(hExt_eq θ' φ v (hQ_gt_B θ' φ hθ'a) (by linarith)).2] at hB
          have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by linarith)
          obtain ⟨s', hs'b, hθ's, hvw⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ' φ (hv54 0) (hv54 1)).mp hB
          rw [hθ'eq, s32c_sub24_pinch_rotAnti (by linarith)] at hθ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hval_q : swarmNarrowPinchAngle ρ α_s ≤ 1 / 4 := by linarith [hvals]
          have hs'_eq := s32c_sub24_pinch_rotAnti_eq_val hρ0 hρ1 hpa.2.1 hval_q hs'abs hθ's
          have hsn_le := s32c_sub24_pinch_abs_mono hρ0 hρ1 hpa.1
          have hsb : (swarmNarrowPinchAngle ρ α) ^ 2 + (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            have hsq : (swarmNarrowPinchAngle ρ α) ^ 2 ≤ s' ^ 2 := by
              rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ α')]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ α)]
            linarith
          have hKbB : f_a p ∈ v6StepDKbB Qv := by
            rw [← hzeq]; dsimp only [G, mkT]; rw [(hExt_eq θ φ v (hQ_gt_B θ φ hθ) (by linarith)).2]
            rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ α, hsb, by rw [heq, s32c_sub24_pinch_rotAnti (by linarith)], hvw⟩
          exact Set.disjoint_left.mp hfa_avoid ⟨p, hp, rfl⟩ (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inr hKbB))
    · rw [hf₂_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_B z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hfa_avoid ⟨p, hp, rfl⟩ hmem
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hfa : f_a p ∈ G '' K_sB
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hf₂_on p z hz hzeq.symm]
      rcases hΨ₂B_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, hEq⟩
      rw [← hEq]; exact (hKstrip_ok θ φ v hθ (mem_closedBall_zero_iff.mp hv)).1
    · rw [hf₂_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_B z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩]
      by_cases hfp : f p ∈ G '' K_sB
      · rcases hfp with ⟨z, hz, hzeq⟩
        rw [hfa_on p z hz hzeq.symm]
        rcases hΨ₂A_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, hEq⟩
        rw [← hEq]; exact (hKstrip_ok θ φ v hθ (mem_closedBall_zero_iff.mp hv)).1
      · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_B z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩]
        exact hf_shell ⟨p, hp, rfl⟩
  · intro p hp θ φ v hθ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_sB := ⟨((θ, φ), v), ⟨hθ.le, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfa : f_a p ∈ G '' K_sB
    · rcases hfa with ⟨z₀, hz₀, hz₀eq⟩
      rw [hf₂_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKstrip_inj (hΨ₂B_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hθ₀, hv₀⟩, rfl⟩
      have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε₁ := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      obtain ⟨_, habs₀, heq₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ₀
      set α' := pushAlpha ‖v₀‖ (r2bThetaRawAlpha θ₀.1)
      let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hΨeq : Ψ₂B (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ'.1 φ₀.1 v₀ := by
        dsimp only [Ψ₂B, θ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have hu' := s32c_sub24_unpack_of_norm_le (θ := θ') (φ := φ₀) (hv₀_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.trans (by linarith))
      have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
      have hθeq : θ'.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
      have hα₀_le : α₀ ≤ |r2bThetaRawAlpha θ₀.1| := by
        by_contra hlt; push Not at hlt
        have hcl : r2bThetaAbsAlphaClamped θ₀.1 ≤ α₀ := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) heq₀).2]; exact hlt.le
        exact hfa_clear_α₀ p hp θ₀ φ₀ v₀ hcl (by rw [hveq]; linarith) hz₀eq.symm
      have hα'_eq : |α'| = α_s := (hpa_bounds ‖v₀‖ _ habs₀).2.2.2 (by rw [hveq]; exact hv) hα₀_le
      have hθ'c := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith) (Equiv.apply_symm_apply _ _)).2
      rw [hθeq, hα'_eq] at hθ'c; linarith
    · rw [hf₂_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_B z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hfa ⟨_, hzt, hEq.symm⟩

set_option maxHeartbeats 1600000 in
/-- **Step 3A (`s32c_sub24_clear_stripA_step3A`)**:
Reflected `v`-wall push on `φ`-strip, clearing `{α_φ ≤ α₀} × ball 0 (1 + ε₂)` while preserving
`{α_θ < α_s} × closedBall 0 (1 + 2*ε₂)` clearance and avoiding `K_avoid ∪ v0AllCapBdy Qv`. -/
private theorem s32c_sub24_clear_stripA_step3A
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α₀ α₀' α₁ α_s ε₂ ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hα₀0 : 0 < α₀) (hα₀lt : α₀ < α₀') (hα₀'lt : α₀' < α₁) (hα₁lt : α₁ < α_s) (hαslt : α_s < 1 / 4)
    (hval0' : swarmNarrowPinchAngle ρ α₀' = 1 / 9)
    (hval1 : swarmNarrowPinchAngle ρ α₁ = 1252 / 10000)
    (hvals : swarmNarrowPinchAngle ρ α_s = 1254 / 10000)
    (hε20 : 0 < ε₂) (hε2_32 : ε₂ ≤ 1 / 32) (hε2_ext : 2 * ε₂ < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {K_avoid U_shell : Set M}
    (hKunion_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨
          r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))) ⊆
        (S1.t k).torusOpenDom j)
    (hKunion_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨
          r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hKstripA_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ U_shell ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ K_avoid ∪ f '' parabLensBdry2D)
    (hf_noStripB : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      f p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f_a : Euc 2 → M,
      ContinuousOn f_a parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_a p = f p) ∧
      Disjoint (f_a '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      f_a '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
        f_a p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped φ.1 ≤ α₀ → ‖v‖ < 1 + ε₂ →
        f_a p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let BandA : Set (BoundaryS1 × BoundaryS1) := {q | r2bThetaAbsAlphaClamped q.2.1 ≤ α_s}
  have hBandA_cpt : IsCompact BandA :=
    (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_snd) continuous_const).isCompact
  let K_sA : Set Euc4 := mkT '' (BandA ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))
  let K_u : Set Euc4 := mkT '' ({q : BoundaryS1 × BoundaryS1 |
    r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ
    Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))
  have hKsA_sub_Ku : K_sA ⊆ K_u := fun _ ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, ⟨Or.inr h1, h2⟩, h3⟩
  have hKsA_sub : K_sA ⊆ (S1.t k).torusOpenDom j := hKsA_sub_Ku.trans hKunion_sub
  have hKsA_inj : Set.InjOn G K_sA := hKunion_inj.mono hKsA_sub_Ku
  have hKsA_cpt : IsCompact K_sA := (hBandA_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε₂))).image hmkT_c
  have hKsA_dom : K_sA ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    exact (s32c_sub24_unpack_of_norm_le ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).1
  have hQ_gt_A : ∀ θ φ : BoundaryS1, r2bThetaAbsAlphaClamped φ.1 ≤ α_s →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ h => by
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) h
    nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
  have hNot_KbB_of_ge : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α_s → α₁ ≤ r2bThetaAbsAlphaClamped θ.1 → ‖v‖ ≤ 1 + 2 * ε₂ →
      G (torusThickMap θ.1 φ.1 v) ∉ v6StepDKbB Qv := fun θ φ v hφ hθ hv hB => by
    dsimp only [G] at hB
    rw [(hExt_eq θ φ v (hQ_gt_A θ φ hφ) (by linarith)).2] at hB
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    obtain ⟨s, hsb, hθs, _⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
      θ φ (hv54 0) (hv54 1)).mp hB
    have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
    exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hθ hs hθs
  have hOpen_A : ∀ a rad : ℝ, IsOpen {z ∈ r2bTorusUnpackDom |
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have h1 : IsOpen (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio a) :=
      (continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackPhi
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).2).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) :=
      contDiffOn_r2bTorusUnpackV.continuousOn.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) =
        {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧
          ‖r2bTorusUnpackV z‖ < rad} := by ext z; simp [and_left_comm, and_assoc]
    rw [← heq]; exact h1.inter h2
  have hunpack_A : ∀ z ∈ r2bTorusUnpackDom, r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ≤ α_s →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε₂ → z ∈ K_sA := fun z hz ha hv =>
    ⟨((⟨_, (s32c_sub24_unpack_sphere_mem hz).1⟩, ⟨_, (s32c_sub24_unpack_sphere_mem hz).2⟩),
      r2bTorusUnpackV z), ⟨ha, mem_closedBall_zero_iff.mpr hv⟩, r2bTorusUnpack_reconstruct hz⟩
  -- Reflected `v`-wall push for `v 0 = -r2bVWall (v 1)`:
  let reflPush : ℝ → ℝ → Euc 2 → Euc 2 := s32cReflVWallPush ε₂
  have hreflPush_zero : ∀ δ_v v, reflPush δ_v 0 v = v := s32cReflVWallPush_zero ε₂
  have hreflPush_props : ∀ {δ_v lam : ℝ}, 0 < δ_v → 0 ≤ lam → lam ≤ 1 → ∀ v : Euc 2,
      let v' := reflPush δ_v lam v
      ‖v'‖ ≤ max ‖v‖ (1 + ε₂) ∧ (1 + ε₂ ≤ ‖v‖ → 1 + ε₂ ≤ ‖v'‖) ∧
      (v 0 ≠ -r2bVWall (v 1) → v' 0 ≠ -r2bVWall (v' 1)) ∧
      (lam = 1 → ‖v‖ ≤ 1 + ε₂ → δ_v ≤ |v 0 + r2bVWall (v 1)| → ‖v'‖ = 1 + ε₂) :=
    fun hδ0 hl0 hl1 v => s32cReflVWallPush_props hε20 hδ0 hl0 hl1 v
  -- Compactness gap `δ_v > 0` for `|v 0 + r2bVWall (v 1)|` on `{α_φ ≤ α₀'} × closedBall 0 (1 + 2ε₂)`:
  have hex_δv : ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α₀' → ‖v‖ ≤ 1 + 2 * ε₂ → f p = G (torusThickMap θ.1 φ.1 v) →
      δ_v ≤ |v 0 + r2bVWall (v 1)| := by
    let P_hit : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      {q | r2bThetaAbsAlphaClamped q.1.2.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε₂ ∧ G (mkT q) ∈ f '' parabLens2D}
    have hf_cl : IsClosed (f '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
    have hP_cpt : IsCompact P_hit := by
      let B := BandA ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂)
      have hB_cpt : IsCompact B := hBandA_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε₂))
      have hGm_c : ContinuousOn (G ∘ mkT) B :=
        (((S1.t k).htor_cd j).continuousOn.mono hKsA_sub).comp hmkT_c.continuousOn fun q hq => ⟨q, hq, rfl⟩
      have h1_cl : IsClosed {q : (BoundaryS1 × BoundaryS1) × Euc 2 |
          r2bThetaAbsAlphaClamped q.1.2.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε₂} :=
        (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
          (continuous_snd.comp continuous_fst)) continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const)
      have hPeq : P_hit = (B ∩ (G ∘ mkT) ⁻¹' (f '' parabLens2D)) ∩
          {q | r2bThetaAbsAlphaClamped q.1.2.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε₂} := by
        ext q; constructor
        · intro h; exact ⟨⟨⟨h.1.trans (by linarith), mem_closedBall_zero_iff.mpr h.2.1⟩, h.2.2⟩, h.1, h.2.1⟩
        · rintro ⟨⟨_, h3⟩, h1, h2⟩; exact ⟨h1, h2, h3⟩
      rw [hPeq]
      exact (hB_cpt.inter_right h1_cl).of_isClosed_subset
        ((hGm_c.preimage_isClosed_of_isClosed hB_cpt.isClosed hf_cl).inter h1_cl) fun q hq => ⟨hq.1.1, hq.2⟩
    by_cases hne : P_hit.Nonempty
    · have hgap_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => |q.2 0 + r2bVWall (q.2 1)|) :=
        (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).add
          (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).abs
      obtain ⟨q₀, hq₀P, hq₀_min⟩ := hP_cpt.exists_isMinOn hne hgap_c.continuousOn
      have hpos : 0 < |q₀.2 0 + r2bVWall (q₀.2 1)| := by
        rw [abs_pos]; intro hvw
        have hv54 : ∀ i : Fin 2, |q₀.2 i| < 5 / 4 := fun i =>
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₀.2 i).trans hq₀P.2.1).trans_lt (by linarith)
        obtain ⟨_, hab, hr⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := q₀.1.2) (by linarith) hq₀P.1
        have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
        have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1)| ≤ 1 / 9 := by
          rw [abs_le]; constructor
          · have := hsm (abs_le.mp hab).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
          · exact (hsm (abs_le.mp hab).2).trans_eq hval0'
        have hβ := s32c_sub24_beta_lt sgn hα0 hα200 hρ0 hρ8 hε2_32 hq₀P.2.1
        have hsb : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1)) ^ 2 +
            (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have h1 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1))]
          have h2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn q₀.2) 1))]
          linarith
        have hKbA : G (mkT q₀) ∈ s24cKbA Qv := by
          dsimp only [G, mkT]
          rw [(hExt_eq q₀.1.1 q₀.1.2 q₀.2 (hQ_gt_A q₀.1.1 q₀.1.2 (hq₀P.1.trans (by linarith))) (by linarith [hq₀P.2.1])).2]
          rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 q₀.1.1 q₀.1.2 (hv54 0) (hv54 1)]
          exact ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha q₀.1.2.1), hsb,
            by rw [hr, s32c_sub24_pinch_rotAnti (by linarith)], by linarith⟩
        exact Set.disjoint_left.mp hf_avoid hq₀P.2.2 (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inl hKbA))
      exact ⟨|q₀.2 0 + r2bVWall (q₀.2 1)|, hpos, fun p hp θ φ v hφ hv hfp => by
        have hmem : ((θ, φ), v) ∈ P_hit := ⟨hφ, hv, p, hp, hfp⟩
        exact hq₀_min hmem⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun p hp θ φ v hφ hv hfp => False.elim (by
        have : ((θ, φ), v) ∈ P_hit := ⟨hφ, hv, p, hp, hfp⟩; rw [hne] at this; exact this)⟩
  obtain ⟨δ_v, hδv0, hδv_gap⟩ := hex_δv
  -- Sub-step 3A: `reflPush` on `K_sA`, holding `θ, φ` fixed!
  let lam3A : Euc4 → ℝ := fun z =>
    Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀)) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2))
  let Ψ₃A : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (reflPush δ_v (lam3A z) (r2bTorusUnpackV z))
  let V₃A : Set Euc4 := {z ∈ r2bTorusUnpackDom |
    r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α₁ ∧ ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε₂}
  have hlam3A_01 : ∀ z, 0 ≤ lam3A z ∧ lam3A z ≤ 1 := fun z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      have ha0 := Real.smoothTransition.nonneg ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀))
      have ha1 := Real.smoothTransition.le_one ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) / (α₀' - α₀))
      have hb0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2))
      have hb1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2))
      dsimp only [lam3A]; nlinarith⟩
  have hΨ₃A_c : ContinuousOn Ψ₃A K_sA := by
    have hv_c := contDiffOn_r2bTorusUnpackV.continuousOn
    have hl_c : ContinuousOn lam3A r2bTorusUnpackDom :=
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub
        (continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackPhi
          fun z hz => (s32c_sub24_unpack_sphere_mem hz).2)).div_const _)).mul
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub hv_c.norm).div_const _))
    have hpair_c : ContinuousOn (fun z : Euc4 => (lam3A z, r2bTorusUnpackV z)) r2bTorusUnpackDom :=
      hl_c.prodMk hv_c
    have hrp_c : ContinuousOn (fun z => reflPush δ_v (lam3A z) (r2bTorusUnpackV z)) r2bTorusUnpackDom := by
      have h := (continuous_s32cReflVWallPush (ε := ε₂) (δ_v := δ_v) hε20 hδv0).comp_continuousOn hpair_c
      exact h
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((s32c_sub24_continuousOn_unpackTheta.prodMk s32c_sub24_continuousOn_unpackPhi).prodMk hrp_c)).mono hKsA_dom
  have hΨ₃A_maps : ∀ z ∈ K_sA, Ψ₃A z ∈ K_sA := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    have hp := (hreflPush_props hδv0
      (hlam3A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam3A_01 (torusThickMap θ.1 φ.1 v)).2 v).1
    exact ⟨((θ, φ), reflPush δ_v (lam3A (torusThickMap θ.1 φ.1 v)) v),
      ⟨hφ, mem_closedBall_zero_iff.mpr (hp.trans (max_le hv_le (by linarith)))⟩,
      by dsimp only [Ψ₃A]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₃A_id : ∀ z ∈ K_sA, z ∉ V₃A → Ψ₃A z = z := fun z hz hnot => by
    have hzd := hKsA_dom hz
    have hlam0 : lam3A z = 0 := by
      have hor : α₁ ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ∨ 1 + (7 / 4 : ℝ) * ε₂ ≤ ‖r2bTorusUnpackV z‖ := by
        by_contra h; push Not at h; exact hnot ⟨hzd, h.1, h.2⟩
      dsimp only [lam3A]
      rcases hor with ha | hv
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
      · have hz2 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε₂ - ‖r2bTorusUnpackV z‖) / (ε₂ / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz2, mul_zero]
    dsimp only [Ψ₃A]; rw [hlam0, hreflPush_zero, r2bTorusUnpack_reconstruct hzd]
  obtain ⟨f_a, hfa_cont, hfa_on, hfa_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKsA_cpt hKsA_sub
      (hOpen_A α₁ (1 + (7 / 4) * ε₂))
      (fun z hz => hunpack_A z hz.1 (by linarith [hz.2.1]) (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKsA_inj hΨ₃A_c hΨ₃A_maps hΨ₃A_id hf_cont
  have hfa_bdry : ∀ p ∈ parabLensBdry2D, f_a p = f p := fun p hp =>
    hfa_out p fun ⟨z, hzV, hzeq⟩ => by
      rcases hunpack_A z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]) with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩
      exact (hKstripA_ok θ φ v hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr ⟨p, hp, hzeq.symm⟩)
  have hfa_noStripB : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + 2 * ε₂ → f_a p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hθ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_u := ⟨((θ, φ), v), ⟨Or.inl hθ.le, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    by_cases hfp : f p ∈ G '' K_sA
    · rcases hfp with ⟨z₀, hz₀, hz₀eq⟩
      rw [hfa_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKunion_inj (hKsA_sub_Ku (hΨ₃A_maps z₀ hz₀)) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hφ₀, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      set v' := reflPush δ_v (lam3A (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε₂ :=
        ((hreflPush_props hδv0
          (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1).trans (max_le hv₀_le (by linarith))
      have hΨeq : Ψ₃A (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ₃A, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have hu' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv'_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.trans (by linarith))
      have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
      exact hf_noStripB p hp θ₀ φ₀ v₀ (by rw [hθeq]; exact hθ) hv₀_le hz₀eq.symm
    · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_A z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hf_noStripB p hp θ φ v hθ hv hEq
  have hfa_avoid : Disjoint (f_a '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfp : f p ∈ G '' K_sA
    · rcases hfp with ⟨z, hz, hzeq⟩
      rw [hfa_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · rcases hΨ₃A_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, hEq⟩
        rw [← hEq] at hKa; exact (hKstripA_ok θ φ v hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
        have hθs : α_s ≤ r2bThetaAbsAlphaClamped θ.1 := by
          by_contra hlt; push Not at hlt; exact hf_noStripB p hp θ φ v hlt hv_le hzeq.symm
        set v' := reflPush δ_v (lam3A (torusThickMap θ.1 φ.1 v)) v
        have hv'le : ‖v'‖ ≤ 1 + 2 * ε₂ :=
          ((hreflPush_props hδv0
            (hlam3A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam3A_01 (torusThickMap θ.1 φ.1 v)).2 v).1).trans (max_le hv_le (by linarith))
        have hΨeq : Ψ₃A (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
          dsimp only [Ψ₃A, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        rcases hKb with hA | hB
        · by_cases hφ0' : r2bThetaAbsAlphaClamped φ.1 ≤ α₀'
          · have hvne : v 0 ≠ -r2bVWall (v 1) := by
              have := hδv_gap p hp θ φ v hφ0' hv_le hzeq.symm
              intro heq; rw [heq, neg_add_cancel, abs_zero] at this; linarith
            have hv'ne := (hreflPush_props hδv0
              (hlam3A_01 (torusThickMap θ.1 φ.1 v)).1 (hlam3A_01 (torusThickMap θ.1 φ.1 v)).2 v).2.2.1 hvne
            rw [(hExt_eq θ φ v' (hQ_gt_A θ φ hφ) (by linarith)).2] at hA
            have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by linarith)
            obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hA
            exact hv'ne hvw'
          · push Not at hφ0'
            have hl0 : lam3A (torusThickMap θ.1 φ.1 v) = 0 := by
              dsimp only [lam3A]; rw [hu.2.2.2, Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
            have hveq : v' = v := by dsimp only [v']; rw [hl0, hreflPush_zero]
            rw [hveq] at hA; change G (mkT ((θ, φ), v)) ∈ s24cKbA Qv at hA; rw [hzeq] at hA
            exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inl hA))
        · exact hNot_KbB_of_ge θ φ v' hφ (by linarith) hv'le hB
    · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_A z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ hmem
  have hfa_clear_α₀ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α₀ → ‖v‖ < 1 + ε₂ → f_a p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hφ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_sA :=
      ⟨((θ, φ), v), ⟨show r2bThetaAbsAlphaClamped φ.1 ≤ α_s by linarith, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfp : f p ∈ G '' K_sA
    · rcases hfp with ⟨z₀, hz₀, hz₀eq⟩
      rw [hfa_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKsA_inj (hΨ₃A_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hφ₀, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
      set v' := reflPush δ_v (lam3A (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε₂ :=
        ((hreflPush_props hδv0
          (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).1).trans (max_le hv₀_le (by linarith))
      have hΨeq : Ψ₃A (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ₃A, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have huv' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv'_le.trans (by linarith))
      have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.le.trans (by linarith))
      have hφeq : φ₀.1 = φ.1 := by rw [← huv'.2.2.2, hze, huv.2.2.2]
      have hveq : v' = v := by rw [← huv'.2.1, hze, huv.2.1]
      by_cases hv₀R : 1 + ε₂ ≤ ‖v₀‖
      · have hge := (hreflPush_props hδv0
          (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.1 hv₀R
        change 1 + ε₂ ≤ ‖v'‖ at hge; rw [hveq] at hge; linarith
      · push Not at hv₀R
        have hl1 : lam3A (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
          dsimp only [lam3A]; rw [hu₀.2.2.2, hu₀.2.1, hφeq]
          rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
              Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one]
        have hgap := hδv_gap p hp θ₀ φ₀ v₀ (by rw [hφeq]; linarith) hv₀_le hz₀eq.symm
        have heq_n := (hreflPush_props hδv0
          (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlam3A_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.2.2 hl1 hv₀R.le hgap
        change ‖v'‖ = 1 + ε₂ at heq_n; rw [hveq] at heq_n; linarith
    · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_A z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩] at hEq
      exact hfp ⟨_, hzt, hEq.symm⟩
  refine ⟨f_a, hfa_cont, hfa_bdry, hfa_avoid, ?_, hfa_noStripB, hfa_clear_α₀⟩
  rintro _ ⟨p, hp, rfl⟩
  by_cases hfp : f p ∈ G '' K_sA
  · rcases hfp with ⟨z, hz, hzeq⟩
    rw [hfa_on p z hz hzeq.symm]
    rcases hΨ₃A_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, hEq⟩
    rw [← hEq]; exact (hKstripA_ok θ φ v hφ (mem_closedBall_zero_iff.mp hv)).1
  · rw [hfa_out p fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_A z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩]
    exact hf_shell ⟨p, hp, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Step 3B (`s32c_sub24_clear_stripA_step3B`)**:
Applies `s32cPushAlpha` on `φ` (holding `θ` and `v` fixed) to clear `{α_φ < α_s} × closedBall 0 (1 + ε₂/2)`
while preserving `{α_θ < α_s}` clearance and avoiding `K_avoid ∪ v0AllCapBdy Qv`. -/
private theorem s32c_sub24_clear_stripA_step3B
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α₀ α₁ α_s ε₂ ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hα₀0 : 0 < α₀) (hα₁0 : 0 < α₁) (hα₁lt : α₁ < α_s) (hαslt : α_s < 1 / 4)
    (hval1 : swarmNarrowPinchAngle ρ α₁ = 1252 / 10000)
    (hvals : swarmNarrowPinchAngle ρ α_s = 1254 / 10000)
    (hε20 : 0 < ε₂) (hε2_32 : ε₂ ≤ 1 / 32) (hε2_ext : 2 * ε₂ < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {K_avoid U_shell : Set M}
    (hKunion_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨
          r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))) ⊆
        (S1.t k).torusOpenDom j)
    (hKunion_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨
          r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))))
    {f_a : Euc 2 → M} (hfa_cont : ContinuousOn f_a parabLens2D)
    (hfa_avoid : Disjoint (f_a '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hfa_shell : f_a '' parabLens2D ⊆ U_shell)
    (hKstripA_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ U_shell ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ K_avoid ∪ f_a '' parabLensBdry2D)
    (hfa_noStripB : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      f_a p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v))
    (hfa_clear_α₀ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α₀ → ‖v‖ < 1 + ε₂ →
      f_a p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f₃ : Euc 2 → M,
      ContinuousOn f₃ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₃ p = f_a p) ∧
      Disjoint (f₃ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      f₃ '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        (r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s) →
        ‖v‖ ≤ 1 + ε₂ / 2 → f₃ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let BandA : Set (BoundaryS1 × BoundaryS1) := {q | r2bThetaAbsAlphaClamped q.2.1 ≤ α_s}
  have hBandA_cpt : IsCompact BandA :=
    (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_snd) continuous_const).isCompact
  let K_sA : Set Euc4 := mkT '' (BandA ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))
  let K_u : Set Euc4 := mkT '' ({q : BoundaryS1 × BoundaryS1 |
    r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ
    Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))
  have hKsA_sub_Ku : K_sA ⊆ K_u := fun _ ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, ⟨Or.inr h1, h2⟩, h3⟩
  have hKsA_sub : K_sA ⊆ (S1.t k).torusOpenDom j := hKsA_sub_Ku.trans hKunion_sub
  have hKsA_inj : Set.InjOn G K_sA := hKunion_inj.mono hKsA_sub_Ku
  have hKsA_cpt : IsCompact K_sA := (hBandA_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε₂))).image hmkT_c
  have hKsA_dom : K_sA ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    exact (s32c_sub24_unpack_of_norm_le ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).1
  have hQ_gt_A : ∀ θ φ : BoundaryS1, r2bThetaAbsAlphaClamped φ.1 ≤ α_s →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ h => by
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) h
    nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
  have hNot_KbB_of_ge : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α_s → α₁ ≤ r2bThetaAbsAlphaClamped θ.1 → ‖v‖ ≤ 1 + 2 * ε₂ →
      G (torusThickMap θ.1 φ.1 v) ∉ v6StepDKbB Qv := fun θ φ v hφ hθ hv hB => by
    dsimp only [G] at hB
    rw [(hExt_eq θ φ v (hQ_gt_A θ φ hφ) (by linarith)).2] at hB
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    obtain ⟨s, hsb, hθs, _⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
      θ φ (hv54 0) (hv54 1)).mp hB
    have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
    exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hθ hs hθs
  have hOpen_A : ∀ a rad : ℝ, IsOpen {z ∈ r2bTorusUnpackDom |
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have h1 : IsOpen (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio a) :=
      (continuousOn_r2bThetaAbsAlphaClamped.comp s32c_sub24_continuousOn_unpackPhi
        fun z hz => (s32c_sub24_unpack_sphere_mem hz).2).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) :=
      contDiffOn_r2bTorusUnpackV.continuousOn.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) =
        {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧
          ‖r2bTorusUnpackV z‖ < rad} := by ext z; simp [and_left_comm, and_assoc]
    rw [← heq]; exact h1.inter h2
  have hunpack_A : ∀ z ∈ r2bTorusUnpackDom, r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ≤ α_s →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε₂ → z ∈ K_sA := fun z hz ha hv =>
    ⟨((⟨_, (s32c_sub24_unpack_sphere_mem hz).1⟩, ⟨_, (s32c_sub24_unpack_sphere_mem hz).2⟩),
      r2bTorusUnpackV z), ⟨ha, mem_closedBall_zero_iff.mpr hv⟩, r2bTorusUnpack_reconstruct hz⟩
  let pushAlpha : ℝ → ℝ → ℝ := s32cPushAlpha ε₂ α₀ α_s
  have hpushAlpha_c : Continuous (fun p : ℝ × ℝ => pushAlpha p.1 p.2) := continuous_s32cPushAlpha
  have hpa_bounds : ∀ r α : ℝ, |α| ≤ α_s →
      |α| ≤ |pushAlpha r α| ∧ |pushAlpha r α| ≤ α_s ∧
      ((|α| = α_s ∨ 1 + (5 / 8 : ℝ) * ε₂ ≤ r) → pushAlpha r α = α) ∧
      (r ≤ 1 + ε₂ / 2 → α₀ ≤ |α| → |pushAlpha r α| = α_s) := fun r α hα_le =>
    s32cPushAlpha_props hε20 hα₀0 hα_le
  let Ψ₃B : Euc4 → Euc4 := fun z =>
    let α' := pushAlpha ‖r2bTorusUnpackV z‖ (r2bThetaRawAlpha (r2bTorusUnpackPhi z))
    torusThickMap (r2bTorusUnpackTheta z)
      (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0)) (r2bTorusUnpackV z)
  let V₃B : Set Euc4 := {z ∈ r2bTorusUnpackDom |
    r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α_s ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 4 : ℝ) * ε₂}
  have hΨ₃B_c : ContinuousOn Ψ₃B K_sA := by
    have hv_c := contDiffOn_r2bTorusUnpackV.continuousOn
    have hpa_c := hpushAlpha_c.comp_continuousOn
      (hv_c.norm.prodMk (s32c_sub24_continuous_rawAlpha.comp_continuousOn s32c_sub24_continuousOn_unpackPhi))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((s32c_sub24_continuousOn_unpackTheta.prodMk
        ((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp s32c_sub24_continuous_rotAnti).comp_continuousOn hpa_c)).prodMk hv_c)).mono hKsA_dom
  have hΨ₃B_maps : ∀ z ∈ K_sA, Ψ₃B z ∈ K_sA := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    obtain ⟨_, habs, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    set α' := pushAlpha ‖v‖ (r2bThetaRawAlpha φ.1)
    have hα'_le : |α'| ≤ α_s := (hpa_bounds ‖v‖ _ habs).2.1
    let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hφ'a := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith) (Equiv.apply_symm_apply _ _)).2
    exact ⟨((θ, φ'), v), ⟨show r2bThetaAbsAlphaClamped φ'.1 ≤ α_s by rw [hφ'a]; exact hα'_le, hv⟩,
      by dsimp only [Ψ₃B, φ', α']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₃B_id : ∀ z ∈ K_sA, z ∉ V₃B → Ψ₃B z = z := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩ hnot
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    have hor : |r2bThetaRawAlpha φ.1| = α_s ∨ 1 + (5 / 8 : ℝ) * ε₂ ≤ ‖v‖ := by
      have hc' : α_s ≤ r2bThetaAbsAlphaClamped φ.1 ∨ 1 + (3 / 4 : ℝ) * ε₂ ≤ ‖v‖ := by
        by_contra h; push Not at h; exact hnot ⟨hu.1, by rw [hu.2.2.2]; exact h.1, by rw [hu.2.1]; exact h.2⟩
      rcases hc' with ha | hr
      · left; have := (r2b_absAlpha_of_rotAnti (by linarith) heq).2; linarith
      · right; linarith
    have hpa := (hpa_bounds ‖v‖ _ habs).2.2.1 hor
    dsimp only [Ψ₃B]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hpa, ← heq, Equiv.symm_apply_apply]
  obtain ⟨f₃, hf₃_cont, hf₃_on, hf₃_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKsA_cpt hKsA_sub
      (hOpen_A α_s (1 + (3 / 4) * ε₂))
      (fun z hz => hunpack_A z hz.1 hz.2.1.le (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKsA_inj hΨ₃B_c hΨ₃B_maps hΨ₃B_id hfa_cont
  refine ⟨f₃, hf₃_cont, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hf₃_out p fun ⟨z, hzV, hzeq⟩ => by
      rcases hunpack_A z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]) with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩
      exact (hKstripA_ok θ φ v hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inr ⟨p, hp, hzeq.symm⟩)
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfa : f_a p ∈ G '' K_sA
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hf₃_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · rcases hΨ₃B_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, hEq⟩
        rw [← hEq] at hKa; exact (hKstripA_ok θ φ v hφ (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv_le.trans (by linarith))
        have hθs : α_s ≤ r2bThetaAbsAlphaClamped θ.1 := by
          by_contra hlt; push Not at hlt; exact hfa_noStripB p hp θ φ v hlt hv_le hzeq.symm
        obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
        set α := r2bThetaRawAlpha φ.1; set α' := pushAlpha ‖v‖ α
        have hpa := hpa_bounds ‖v‖ α habs
        let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hφ'eq : swarmPuncDiskDiffeo2D.toEquiv φ'.1 = rotAngle2D α' torusAntiE0 := Equiv.apply_symm_apply _ _
        have hφ'a : r2bThetaAbsAlphaClamped φ'.1 ≤ α_s := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) hφ'eq).2]; exact hpa.2.1
        have hΨeq : Ψ₃B (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ'.1 v := by
          dsimp only [Ψ₃B, φ', α', α]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        rcases hKb with hA | hB
        · rw [(hExt_eq θ φ' v (hQ_gt_A θ φ' hφ'a) (by linarith)).2] at hA
          have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by linarith)
          obtain ⟨s', hs'b, hφ's, hvw⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ φ' (hv54 0) (hv54 1)).mp hA
          rw [hφ'eq, s32c_sub24_pinch_rotAnti (by linarith)] at hφ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hval_q : swarmNarrowPinchAngle ρ α_s ≤ 1 / 4 := by linarith [hvals]
          have hs'_eq := s32c_sub24_pinch_rotAnti_eq_val hρ0 hρ1 hpa.2.1 hval_q hs'abs hφ's
          have hsn_le := s32c_sub24_pinch_abs_mono hρ0 hρ1 hpa.1
          have hsb : (swarmNarrowPinchAngle ρ α) ^ 2 + (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            have hsq : (swarmNarrowPinchAngle ρ α) ^ 2 ≤ s' ^ 2 := by
              rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ α')]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ α)]
            linarith
          have hKbA : f_a p ∈ s24cKbA Qv := by
            rw [← hzeq]; dsimp only [G, mkT]; rw [(hExt_eq θ φ v (hQ_gt_A θ φ hφ) (by linarith)).2]
            rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
            exact ⟨swarmNarrowPinchAngle ρ α, hsb, by rw [heq, s32c_sub24_pinch_rotAnti (by linarith)], hvw⟩
          exact Set.disjoint_left.mp hfa_avoid ⟨p, hp, rfl⟩ (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inl hKbA))
        · exact hNot_KbB_of_ge θ φ' v hφ'a (by linarith) hv_le hB
    · rw [hf₃_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_A z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hfa_avoid ⟨p, hp, rfl⟩ hmem
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hfa : f_a p ∈ G '' K_sA
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hf₃_on p z hz hzeq.symm]
      rcases hΨ₃B_maps z hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hφ, hv⟩, hEq⟩
      rw [← hEq]; exact (hKstripA_ok θ φ v hφ (mem_closedBall_zero_iff.mp hv)).1
    · rw [hf₃_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_A z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩]
      exact hfa_shell ⟨p, hp, rfl⟩
  · intro p hp θ φ v hor hv hEq
    rcases hor with hθ | hφ
    · -- Preserved `α_θ < α_s` clearance using `K_u` injectivity!
      have hzt : torusThickMap θ.1 φ.1 v ∈ K_u := ⟨((θ, φ), v), ⟨Or.inl hθ.le, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      by_cases hfa : f_a p ∈ G '' K_sA
      · rcases hfa with ⟨z₀, hz₀, hz₀eq⟩
        rw [hf₃_on p z₀ hz₀ hz₀eq.symm] at hEq
        have hze := hKunion_inj (hKsA_sub_Ku (hΨ₃B_maps z₀ hz₀)) hzt hEq
        rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hφ₀, hv₀⟩, rfl⟩
        have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε₂ := mem_closedBall_zero_iff.mp hv₀
        have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
        set α' := pushAlpha ‖v₀‖ (r2bThetaRawAlpha φ₀.1)
        let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hΨeq : Ψ₃B (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ'.1 v₀ := by
          dsimp only [Ψ₃B, φ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
        rw [hΨeq] at hze
        have hu' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ') (hv₀_le.trans (by linarith))
        have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.trans (by linarith))
        have hθeq : θ₀.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
        exact hfa_noStripB p hp θ₀ φ₀ v₀ (by rw [hθeq]; exact hθ) hv₀_le hz₀eq.symm
      · rw [hf₃_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_A z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hEq
        exact hfa_noStripB p hp θ φ v hθ (by linarith) hEq
    · -- New `α_φ < α_s` clearance!
      have hzt : torusThickMap θ.1 φ.1 v ∈ K_sA := ⟨((θ, φ), v), ⟨hφ.le, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      by_cases hfa : f_a p ∈ G '' K_sA
      · rcases hfa with ⟨z₀, hz₀, hz₀eq⟩
        rw [hf₃_on p z₀ hz₀ hz₀eq.symm] at hEq
        have hze := hKsA_inj (hΨ₃B_maps z₀ hz₀) hzt hEq
        rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hφ₀, hv₀⟩, rfl⟩
        have hv₀_le : ‖v₀‖ ≤ 1 + 2 * ε₂ := mem_closedBall_zero_iff.mp hv₀
        have hu₀ := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ₀) (hv₀_le.trans (by linarith))
        obtain ⟨_, habs₀, heq₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ₀
        set α' := pushAlpha ‖v₀‖ (r2bThetaRawAlpha φ₀.1)
        let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s32c_sub24_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hΨeq : Ψ₃B (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ'.1 v₀ := by
          dsimp only [Ψ₃B, φ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
        rw [hΨeq] at hze
        have hu' := s32c_sub24_unpack_of_norm_le (θ := θ₀) (φ := φ') (hv₀_le.trans (by linarith))
        have huv := s32c_sub24_unpack_of_norm_le (θ := θ) (φ := φ) (hv.trans (by linarith))
        have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
        have hφeq : φ'.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
        have hα₀_le : α₀ ≤ |r2bThetaRawAlpha φ₀.1| := by
          by_contra hlt; push Not at hlt
          have hcl : r2bThetaAbsAlphaClamped φ₀.1 ≤ α₀ := by
            rw [(r2b_absAlpha_of_rotAnti (by linarith) heq₀).2]; exact hlt.le
          exact hfa_clear_α₀ p hp θ₀ φ₀ v₀ hcl (by rw [hveq]; linarith) hz₀eq.symm
        have hα'_eq : |α'| = α_s := (hpa_bounds ‖v₀‖ _ habs₀).2.2.2 (by rw [hveq]; exact hv) hα₀_le
        have hφ'c := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith) (Equiv.apply_symm_apply _ _)).2
        rw [hφeq, hα'_eq] at hφ'c; linarith
      · rw [hf₃_out p fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_A z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩] at hEq
        exact hfa ⟨_, hzt, hEq.symm⟩

/-- **Step 3 (`s32c_sub24_clear_stripA_bAbB_free`)**:
Composes `s32c_sub24_clear_stripA_step3A` and `s32c_sub24_clear_stripA_step3B`. -/
private theorem s32c_sub24_clear_stripA_bAbB_free
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α_par ρ α₀ α₀' α₁ α_s ε₂ ε_ext : ℝ}
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    (hα₀0 : 0 < α₀) (hα₀lt : α₀ < α₀') (hα₀'lt : α₀' < α₁) (hα₁lt : α₁ < α_s) (hαslt : α_s < 1 / 4)
    (hval0' : swarmNarrowPinchAngle ρ α₀' = 1 / 9)
    (hval1 : swarmNarrowPinchAngle ρ α₁ = 1252 / 10000)
    (hvals : swarmNarrowPinchAngle ρ α_s = 1254 / 10000)
    (hε20 : 0 < ε₂) (hε2_32 : ε₂ ≤ 1 / 32) (hε2_ext : 2 * ε₂ < ε_ext)
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + ε_ext →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    {K_avoid U_shell : Set M}
    (hKunion_sub : ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨
          r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))) ⊆
        (S1.t k).torusOpenDom j)
    (hKunion_inj : Set.InjOn ((S1.t k).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨
          r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hKstripA_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ U_shell ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ K_avoid ∪ f '' parabLensBdry2D)
    (hf_noStripB : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      f p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f₃ : Euc 2 → M,
      ContinuousOn f₃ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₃ p = f p) ∧
      Disjoint (f₃ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      f₃ '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        (r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s) →
        ‖v‖ ≤ 1 + ε₂ / 2 → f₃ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  obtain ⟨f_a, hfa_c, hfa_b, hfa_a, hfa_s, hfa_noB, hfa_cl⟩ :=
    s32c_sub24_clear_stripA_step3A Qv hLift hCorner_pw S1 k j m sgn
      hα0 hα200 hρ0 hρ8 hα₀0 hα₀lt hα₀'lt hα₁lt hαslt hval0' hval1 hvals
      hε20 hε2_32 hε2_ext hExt_eq hKunion_sub hKunion_inj hf_cont hf_avoid hf_shell
      hKstripA_ok hf_noStripB
  have hKstripA_ok' : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped φ.1 ≤ α_s → ‖v‖ ≤ 1 + 2 * ε₂ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ U_shell ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ K_avoid ∪ f_a '' parabLensBdry2D := by
    intro θ φ v hφ hv
    have hok := hKstripA_ok θ φ v hφ hv
    refine ⟨hok.1, ?_⟩
    rintro (hKa | ⟨p, hp, hEq⟩)
    · exact hok.2 (Or.inl hKa)
    · rw [hfa_b p hp] at hEq; exact hok.2 (Or.inr ⟨p, hp, hEq⟩)
  obtain ⟨f₃, hf₃_c, hf₃_b, hf₃_a, hf₃_s, hf₃_no⟩ :=
    s32c_sub24_clear_stripA_step3B Qv hLift hCorner_pw S1 k j m sgn
      hα0 hα200 hρ0 hρ8 hα₀0 (by linarith) hα₁lt hαslt hval1 hvals hε20 hε2_32 hε2_ext hExt_eq
      hKunion_sub hKunion_inj hfa_c hfa_a hfa_s hKstripA_ok' hfa_noB hfa_cl
  exact ⟨f₃, hf₃_c, fun p hp => (hf₃_b p hp).trans (hfa_b p hp), hf₃_a, hf₃_s, hf₃_no⟩

end StripClear

/-! ## Section 4: Main Two-Wall Parallel-Torus Clearance Theorem -/

section MainTwoWallClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Unconditional Two-Wall (`v0AllCapBdy Qv`-Free) Parallel-Torus Clearance (`s32c_sub24_clear_twoWalls_bAbB_free`)**:
For any `.parallelTorus m` puncture `(k, j)`, pushes a continuous disc `f : parabLens2D → M`
(avoiding `K_avoid ∪ v0AllCapBdy Qv`, matching `Φ_col` on `parabLensBdry2D`, inside `< c * η_r (r p₀)`)
completely off BOTH wall bands `{α_θ < α_s}` AND `{α_φ < α_s}` on `closedBall 0 (1 + ε_w)`,
introducing **ZERO** `v0AllCapBdy Qv` hits, preserving `K_avoid`-disjointness and `< c * η_r (r p₀)`,
and fixing `Φ_col` on `parabLensBdry2D`! -/
theorem s32c_sub24_clear_twoWalls_bAbB_free
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α_par ρ : ℝ)
    (hα : |α_par| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB)
    (hkind_eq : S1.kind k j = .parallelTorus m sgn α_par ρ hα hρ0 hρ hA hB)
    {η_r : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r x - η_r y| ≤ L * dist x y)
    {p₀ : M} {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_avoid ∪ v0AllCapBdy Qv))
    (hΦ_disj_tor : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r (r p₀))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r (r p₀))
    (hBand_avoid : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid ∧
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1))) < c * η_r (r p₀)) :
    ∃ (α₁ α_s ε_w : ℝ),
      0 < α₁ ∧ α₁ < α_s ∧ α_s < 1 / 4 ∧ 0 < ε_w ∧ ε_w ≤ 1 / 32 ∧
      (∀ θ φ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 → α₁ ≤ r2bThetaAbsAlphaClamped φ.1 →
        (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_w →
          torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
          (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ v0AllCapBdy Qv) ∧
      ∃ f' : Euc 2 → M,
        ContinuousOn f' parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f' '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r (r p₀)) ∧
        (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
          (r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s) →
          ‖v‖ ≤ 1 + ε_w →
          f' p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hk_kind := hKind k j; have hk_ext := hExt k j
  rw [hkind_eq] at hk_kind hk_ext
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨α₀, α₀', α₁, α_s, α₂, hα₀0, hα₀lt, hα₀'lt, hα₁lt, hαslt, hα₂lt,
      _, hval0', hval1, hvals, hval2⟩ := s24c_exists_pinch_thresholds_ext hρ0 hρ1
  obtain ⟨ε_in, hεin0, hin⟩ :=
    r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt k j
  let G := (S1.t k).torusMap j
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < c * η_r (r p₀)}
  have hU_open : IsOpen U_shell := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let ρ' : ℝ := ρ_c / 2
  have hρ'0 : 0 < ρ' := half_pos hρc0
  have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
  have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
    Metric.thickening_subset_cthickening ρ' parabLensBdry4D
  let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
  have hKcol_cl : IsClosed K_col :=
    (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
  have hKcol_disj_tor : Disjoint K_col (G '' modelPuncturedTorus4D) :=
    hΦ_disj_tor.mono_left (Set.image_mono hcth_sub)
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let UnionSet : Set (BoundaryS1 × BoundaryS1) :=
    {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂}
  have hUnion_cpt : IsCompact UnionSet :=
    ((isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_fst) continuous_const).union
     (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
      continuous_snd) continuous_const)).isCompact
  have hQ_gt_union : ∀ θ φ : BoundaryS1,
      (r2bThetaAbsAlphaClamped θ.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α₂) →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
    intro θ φ hor; rcases hor with hθ | hφ
    · have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hθ
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    · have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hφ
      nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
  let K_b0 : Set Euc4 := mkT '' (UnionSet ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKb0_cpt : IsCompact K_b0 := (hUnion_cpt.prod (isCompact_closedBall 0 1)).image hmkT_c
  let U_b0 : Set Euc4 :=
    Metric.thickening r_inj modelPuncturedTorus4D ∩ G ⁻¹' (U_shell ∩ (K_avoid ∪ K_col)ᶜ)
  have hUb0_open : IsOpen U_b0 :=
    (((S1.t k).htor_cd j).continuousOn.mono hrinj_sub).isOpen_inter_preimage
      Metric.isOpen_thickening (hU_open.inter (hK_cl.union hKcol_cl).isOpen_compl)
  have hKb0_sub : K_b0 ⊆ U_b0 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hU, hv⟩, rfl⟩
    have hQ := hQ_gt_union θ φ hU
    have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), ⟨v, hv⟩), ⟨by change (1 / 16 : ℝ) ≤ _; linarith, trivial⟩, rfl⟩
    have hba := hBand_avoid θ φ ⟨v, hv⟩ hQ
    refine ⟨Metric.self_subset_thickening hrinj0 _ hmod, hba.2, ?_⟩
    rintro (hKa | hKc)
    · exact hba.1 hKa
    · exact Set.disjoint_left.mp hKcol_disj_tor hKc ⟨_, hmod, rfl⟩
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKb0_cpt.exists_thickening_subset_open hUb0_open hKb0_sub
  let ε : ℝ := min (min (1 / 32 : ℝ) (ε_ext / 4)) (min (r_b / 2) (ε_in / 2))
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hε32 : ε ≤ 1 / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ext : 2 * ε < ε_ext := by have : ε ≤ ε_ext / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hε_rb : 2 * ε ≤ r_b := by have : ε ≤ r_b / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hε_in : ε ≤ ε_in := by have : ε ≤ ε_in / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let K_union : Set Euc4 := mkT '' (UnionSet ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKunion_sub_Ub0 : K_union ⊆ U_b0 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hU, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hKb0_sub ⟨((θ, φ), v), ⟨hU, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      let vp : Euc 2 := ‖v‖⁻¹ • v
      have hvpn : ‖vp‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hvd : ‖v - vp‖ = ‖v‖ - 1 := by
        have : v - vp = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      refine hrb_sub (Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 vp,
        ⟨((θ, φ), vp), ⟨hU, mem_closedBall_zero_iff.mpr hvpn.le⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hnv := s32c_sub24_torusThickMap_v_lip θ φ v vp
      linarith
  have hKunion_UG : K_union ⊆ (S1.t k).torusOpenDom j := fun z hz => hrinj_sub (hKunion_sub_Ub0 hz).1
  have hKunion_inj : Set.InjOn G K_union := hrinj.mono fun z hz => (hKunion_sub_Ub0 hz).1
  have hKunion_ok : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      (r2bThetaAbsAlphaClamped θ.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α₂) → ‖v‖ ≤ 1 + 2 * ε →
      dist (r p₀) (r (G (torusThickMap θ.1 φ.1 v))) < c * η_r (r p₀) ∧
      G (torusThickMap θ.1 φ.1 v) ∉ K_avoid ∪ K_col := fun θ φ v hU hv =>
    (hKunion_sub_Ub0 ⟨((θ, φ), v), ⟨hU, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩).2
  -- Execute Step 0 + 1A + 1B (Corner):
  have hKcor_sub_Ku : (mkT '' ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧
      r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ K_union :=
    fun _ ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, ⟨Or.inl h1.1, h2⟩, h3⟩
  obtain ⟨f_1B, hf1B_cont, hf1B_bdry, hf1B_avoid, hf1B_shell, hf1B_noCor⟩ :=
    s32c_sub24_clear_corner_bAbB_free Qv hLift hCorner_pw S1 k j m sgn
      hα0 hα200 hρ0 hρ8 hα₀0 hα₀lt (hα₀'lt.trans (hα₁lt.trans hαslt)) hα₂lt hval0' hval2
      hε0 hε32 hε_ext hExt_eq hc hL hcL hη_lip hK_cl hρ'0 hρ'1
      (hΦ_sm.mono (hth'_sub.trans hcth_sub)) (hΦ_inj.mono (hth'_sub.trans hcth_sub))
      (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
      (hΦ_disj_K.mono_left (Set.image_mono (hth'_sub.trans hcth_sub)))
      (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
      (hKcor_sub_Ku.trans hKunion_UG) (hKunion_inj.mono hKcor_sub_Ku)
      (fun θ φ v hθ _ hv =>
        let hok := hKunion_ok θ φ v (Or.inl hθ) hv
        ⟨hok.1, fun h => hok.2 (h.imp_right fun hc' => Set.image_mono hth'_sub hc')⟩)
      hf_cont hf_bdry hf_avoid hf_shell
  -- Execute Step 2 (`b_B` strip at `ε₁ := (3/8)*ε`):
  let ε₁ : ℝ := (3 / 8 : ℝ) * ε
  have hε10 : 0 < ε₁ := by dsimp only [ε₁]; linarith
  have hKsB_sub_Ku : (mkT '' ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁))) ⊆ K_union :=
    fun _ ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, ⟨Or.inl (h1.trans hαslt.le),
      Metric.closedBall_subset_closedBall (by dsimp only [ε₁]; linarith) h2⟩, h3⟩
  obtain ⟨f₂, hf₂_cont, hf₂_bdry, hf₂_avoid, hf₂_shell, hf₂_noStripB⟩ :=
    s32c_sub24_clear_stripB_bAbB_free Qv hLift hCorner_pw S1 k j m sgn
      hα0 hα200 hρ0 hρ8 hα₀0 hα₀lt hα₀'lt hα₁lt hαslt hα₂lt hval0' hval1 hvals
      hε10 (by dsimp only [ε₁]; linarith) (by dsimp only [ε₁]; linarith) hExt_eq
      (U_shell := U_shell) (hKsB_sub_Ku.trans hKunion_UG) (hKunion_inj.mono hKsB_sub_Ku)
      hf1B_cont hf1B_avoid (by rintro _ ⟨p, hp, rfl⟩; exact hf1B_shell p hp)
      (fun θ φ v hθ hv =>
        let hok := hKunion_ok θ φ v (Or.inl (hθ.trans hαslt.le)) (hv.trans (by dsimp only [ε₁]; linarith))
        ⟨hok.1, fun h => hok.2 (h.imp_right fun ⟨p, hpB, hfp⟩ => by
          change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ K_col
          rw [← hfp, hf1B_bdry p hpB]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩)⟩)
      (fun p hp θ φ v hθ hφ hv => hf1B_noCor p hp θ φ v hθ hφ (by dsimp only [ε₁] at hv; linarith))
  -- Execute Step 3 (`b_A` strip at `ε₂ := ε₁ / 4 = (3/32)*ε`):
  let ε₂ : ℝ := ε₁ / 4
  have hε20 : 0 < ε₂ := by dsimp only [ε₂]; linarith
  have hKu2_sub_Ku : (mkT '' ({q : BoundaryS1 × BoundaryS1 |
      r2bThetaAbsAlphaClamped q.1.1 ≤ α_s ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α_s} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε₂))) ⊆ K_union :=
    fun _ ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, ⟨h1.imp (fun h => h.trans hαslt.le) (fun h => h.trans hαslt.le),
      Metric.closedBall_subset_closedBall (by dsimp only [ε₂, ε₁]; linarith) h2⟩, h3⟩
  obtain ⟨f₃, hf₃_cont, hf₃_bdry, hf₃_avoid, hf₃_shell, hf₃_noBoth⟩ :=
    s32c_sub24_clear_stripA_bAbB_free Qv hLift hCorner_pw S1 k j m sgn
      hα0 hα200 hρ0 hρ8 hα₀0 hα₀lt hα₀'lt hα₁lt (hαslt.trans hα₂lt) hval0' hval1 hvals
      hε20 (by dsimp only [ε₂, ε₁]; linarith) (by dsimp only [ε₂, ε₁]; linarith) hExt_eq
      (U_shell := U_shell) (hKu2_sub_Ku.trans hKunion_UG) (hKunion_inj.mono hKu2_sub_Ku)
      hf₂_cont hf₂_avoid hf₂_shell
      (fun θ φ v hφ hv =>
        let hok := hKunion_ok θ φ v (Or.inr (hφ.trans hαslt.le)) (hv.trans (by dsimp only [ε₂, ε₁]; linarith))
        ⟨hok.1, fun h => hok.2 (h.imp_right fun ⟨p, hpB, hfp⟩ => by
          change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ K_col
          rw [← hfp, hf₂_bdry p hpB, hf1B_bdry p hpB]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩)⟩)
      (fun p hp θ φ v hθ hv => hf₂_noStripB p hp θ φ v hθ (by dsimp only [ε₂] at hv; linarith))
  -- Package final two-wall output with `ε_w := ε₂ / 2 = (3/64)*ε`!
  let ε_w : ℝ := ε₂ / 2
  refine ⟨α₁, α_s, ε_w, by linarith, hα₁lt, hαslt.trans hα₂lt, half_pos hε20,
    by dsimp only [ε_w, ε₂, ε₁]; linarith, ?_, f₃, hf₃_cont,
    fun p hp => (hf₃_bdry p hp).trans ((hf₂_bdry p hp).trans (hf1B_bdry p hp)),
    hf₃_avoid, fun p hp => hf₃_shell ⟨p, hp, rfl⟩, hf₃_noBoth⟩
  -- Exterior `v0AllCapBdy Qv`-freeness on `{α₁ ≤ α_θ ∧ α₁ ≤ α_φ} × closedBall 0 (1 + ε_w)`:
  intro θ φ hθ hφ hq v hv
  by_cases hQ : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2
  · exact hin (θ, φ) v hq hQ (by dsimp only [ε_w, ε₂, ε₁] at hv; linarith)
  · push Not at hQ
    obtain ⟨hdom, heq⟩ := hExt_eq θ φ v hQ (by dsimp only [ε_w, ε₂, ε₁] at hv; linarith)
    refine ⟨hdom, fun hb => ?_⟩
    rw [heq, s24c_v0AllCapBdy_eq_union] at hb
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by dsimp only [ε_w, ε₂, ε₁]; linarith)
    rcases hb with hA | hB
    · obtain ⟨s, hsb, hφs, _⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        θ φ (hv54 0) (hv54 1)).mp hA
      have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
      exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hφ hs hφs
    · obtain ⟨s, hsb, hθs, _⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        θ φ (hv54 0) (hv54 1)).mp hB
      have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
      exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hθ hs hθs

end MainTwoWallClear

#print axioms s32c_sub24_resmooth_miss_1d_curve
#print axioms s32c_sub24_clear_twoWalls_bAbB_free

end Poincare4DModern.Core
