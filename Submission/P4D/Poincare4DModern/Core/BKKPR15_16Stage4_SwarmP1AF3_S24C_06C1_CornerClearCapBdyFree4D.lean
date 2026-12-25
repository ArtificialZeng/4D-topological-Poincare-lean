import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B1_Round1StepCPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1_ParTorusTwoWallPrims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1B_CornerPushMaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module 06C1: Fast Modular Two-Wall Corner Clearing (`v0AllCapBdy`-Free)
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C1_CornerClearCapBdyFree4D`)

Modular, low-context implementation of Steps 1–3 of the unconditional `b_A ∪ b_B`-free
(`v0AllCapBdy Qv`-free) Stage-1 `.parallelTorus` corner-clearing algorithm:

1. **`s24c_06c1_resmooth_miss_curve`**: resmooths a continuous lens fill via `03D1B` inside a
   `(c, L)`-shell to avoid closed `K_full` AND a compact 1D curve image `curve '' K_c`.
2. **`s24c_06c1_step2_box_clear`**: builds compactness gaps `δ_v, α_c, δ_y > 0` and applies
   `s24cCornerVPush` (`S24C_06A1B`) inside `K_cor` to clear `{max α_θ α_φ ≤ α_c} × ball 0 (1 + 5ε/4)`
   while avoiding `K_avoid ∪ v0AllCapBdy Qv`.
3. **`s24c_06c1_step3_corner_expand`**: applies `s24cCornerAlphaScale` (`S24C_06A1B`) inside `K_cor`
   to expand the cleared box to `{α_θ < α₂ ∧ α_φ < α₂} × closedBall 0 (1 + ε)` while preserving
   `v0AllCapBdy Qv`-avoidance via pinch-angle monotonicity.
4. **`s24c_06c1_parTorus_clear_corner_capBdy_free`**: complete Steps 1–3 theorem exporting the
   `K_band` injectivity/shell/avoidance package for `S24C_06C2`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Low-Level Helpers -/

section CornerHelpers

lemma s24c_06c1_pinch_rotAnti {lam α : ℝ} (hα : |α| ≤ 1) :
    swarmNarrowPinchMap lam (rotAngle2D α torusAntiE0) =
      rotAngle2D (swarmNarrowPinchAngle lam α) torusAntiE0 := by
  have ha : rotAngle2D α torusAntiE0 = rotAngle2D (Real.pi + α) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  rw [ha]; exact r2b_swarmNarrowPinchMap_rotAnti hα

lemma s24c_06c1_torusThickMap_v_lip (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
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

lemma s24c_06c1_mono_pinch_sq {ρ α₂ a a' s' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα₂_val : swarmNarrowPinchAngle ρ α₂ ≤ 1 / 4) (hle : |a| ≤ |a'|) (ha'2 : |a'| ≤ α₂)
    (hs' : |s'| ≤ 1 / 8) (hEq : rotAngle2D (swarmNarrowPinchAngle ρ a') torusAntiE0 = rotAngle2D s' torusAntiE0) :
    (swarmNarrowPinchAngle ρ a) ^ 2 ≤ s' ^ 2 := by
  have hpi := Real.pi_gt_three
  have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
  have hsn_b : |swarmNarrowPinchAngle ρ a'| ≤ 1 / 4 := by
    rw [abs_le]; constructor
    · have := hsm (show (-α₂) ≤ a' by linarith [(abs_le.mp ha'2).1])
      rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
    · exact (hsm (abs_le.mp ha'2).2).trans hα₂_val
  have ha : ∀ x : ℝ, rotAngle2D x torusAntiE0 = rotAngle2D (Real.pi + x) torusBaseE0 := fun x => by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  have hEq' : rotAngle2D (Real.pi + swarmNarrowPinchAngle ρ a') torusBaseE0 =
      rotAngle2D (Real.pi + s') torusBaseE0 := by rw [← ha, ← ha]; exact hEq
  have hs'_eq : swarmNarrowPinchAngle ρ a' = s' := by
    have := r2b_rotAngle2D_base_eq_of_abs_sub_lt (by rw [abs_lt]; constructor <;>
      linarith [(abs_le.mp hsn_b).1, (abs_le.mp hsn_b).2, (abs_le.mp hs').1, (abs_le.mp hs').2]) hEq'
    linarith
  have hab : ∀ x : ℝ, |swarmNarrowPinchAngle ρ x| = swarmNarrowPinchAngle ρ |x| := fun x => by
    have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [hsm h])]
    · rw [abs_of_nonpos h, r2b_swarmNarrowPinchAngle_neg, abs_of_nonpos (by linarith [hsm h])]
  have h1 : |swarmNarrowPinchAngle ρ a| ≤ |swarmNarrowPinchAngle ρ a'| := by rw [hab, hab]; exact hsm hle
  rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ a')]
  nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ a)]

lemma s24c_06c1_beta_lt {α_par ρ ε : ℝ} (sgn : Bool) (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200)
    (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8) (hε32 : ε ≤ 1 / 32) {v : Euc 2} (hv : ‖v‖ ≤ 1 + 2 * ε) :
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
    _ = α_par + ρ * |stripAngle ((swarmParFlipV1 sgn v) 1)| := by rw [abs_of_pos hα0, abs_mul, abs_of_pos hρ0]
    _ < 1 / 100 := by nlinarith

lemma s24c_06c1_symm_norm (u : Euc 2) (hu : ‖u‖ = 1) :
    ‖swarmPuncDiskDiffeo2D.toEquiv.symm u‖ = 1 := by
  have := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u)
  rw [Equiv.apply_symm_apply] at this; linarith

lemma s24c_06c1_continuous_rotAnti : Continuous (fun a : ℝ => rotAngle2D a torusAntiE0) := by
  have hEq : (fun a : ℝ => rotAngle2D a torusAntiE0) = fun a => WithLp.toLp 2 ![-Real.cos a, -Real.sin a] := by
    funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0]
  rw [hEq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · dsimp; exact Real.continuous_cos.neg
    · dsimp; exact Real.continuous_sin.neg)

lemma s24c_06c1_continuous_rawAlpha : Continuous r2bThetaRawAlpha :=
  Real.continuous_arcsin.comp (((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous)).neg)

/-- Resmooth a continuous fill `f` via `03D1B` inside a `(c, L)`-shell to avoid closed `K_full`
AND a compact 1D curve image `curve '' K_c` disjoint from `Φ_col '' thickening ρ_c parabLensBdry4D`. -/
theorem s24c_06c1_resmooth_miss_curve
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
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
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    ∃ f₀ : Euc 2 → M,
      ContinuousOn f₀ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₀ '' parabLens2D) (K_full ∪ curve '' K_c) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₀ p)) < c * η_r2W (r p₀)) := by
  have hQ_cl : IsClosed (curve '' K_c) := (hKc_cpt.image hcurve_sm.continuous).isClosed
  have hQ_col : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ curve '' K_c :=
    fun p _ hth => Set.disjoint_left.mp hΦ_disj_C ⟨_, hth, rfl⟩
  obtain ⟨W, τ, hW_sh, _, _, _, _, _, _, hInner_c, hBand_Q, hOut_th, _⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip
      hK_full hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hf_cont hf_bdry hf_disj hf_shell zero_lt_one
      hQ_cl hQ_col
      (B_pr := 0) (surf := Fin.elim0) (fun j => Fin.elim0 j)
      Set.finite_empty
      (C_pr := 1) (K_c := fun _ => K_c) (curve := fun _ => curve)
      (fun _ => hKc_cpt) (fun _ => hcurve_sm)
  have hLens_cont : Continuous (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun k => by
      fin_cases k
      · exact continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact continuous_const
  have hMem_th : ∀ p ∈ parabLens2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening W.r_W parabLens4D :=
    fun p hp => Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hp⟩
  refine ⟨W.wCore, W.contMDiffOn_Ψ.continuousOn.comp hLens_cont.continuousOn hMem_th,
    fun p hp => s24c_wCore_eq_bdry W hp, ?_,
    fun p hp => hW_sh (W.wCore p) ⟨_, hMem_th p hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hK | hC)
  · exact Set.disjoint_left.mp W.disj_K ⟨_, hMem_th p hp, rfl⟩ hK
  · by_cases h1 : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · rcases hC with ⟨s, hs, hse⟩
      exact hInner_c 0 p h1 s hs hse.symm
    · by_cases h2 : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · exact hBand_Q p h2 h1 hC
      · have hEq := W.core_outer_eq_collarTwist p hp h2
        change W.Ψ_W _ ∈ curve '' K_c at hC; rw [hEq] at hC
        exact Set.disjoint_left.mp hΦ_disj_C ⟨_, hOut_th p hp h2, rfl⟩ hC

end CornerHelpers

/-! ## Section 2: Modular Step 2 & Step 3 Corner Pushes -/

section CornerSteps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 800000 in
/-- Modular Step 2: given `f₁` missing the curve `γ_mid`, builds compactness gaps `δ_v, α_c, δ_y > 0`
and applies `s24cCornerVPush` inside `K_cor`, clearing `{max α_θ α_φ ≤ α_c} × ball 0 (1 + 5ε/4)`
while avoiding `K_avoid ∪ v0AllCapBdy Qv`. -/
private lemma s24c_06c1_step2_box_clear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α_par ρ : ℝ)
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    {α₀ α₀' α₂ ε : ℝ}
    (hα₀0 : 0 < α₀) (hα₀lt : α₀ < α₀') (hα₀'lt : α₀' < α₂) (hα₂lt : α₂ < 1 / 4)
    (hval0' : swarmNarrowPinchAngle ρ α₀' = 1 / 9)
    (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32)
    {η_r2W : ControlRadius} {c : ℝ} {p₀ : M} {K_avoid : Set M} {Φ_col : Euc4 → M}
    (hKcor_UG :
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ (S1.t k).torusOpenDom j)
    (hKcor_inj : Set.InjOn ((S1.t k).torusMap j)
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hKcor_shell : ∀ y ∈ (S1.t k).torusMap j ''
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))),
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hKcor_disj_K : Disjoint ((S1.t k).torusMap j ''
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hBdry_miss_cor : ∀ p ∈ parabLensBdry2D,
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ (S1.t k).torusMap j ''
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hExt_eq : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    (hQ_gt : ∀ θ φ : BoundaryS1,
      (r2bThetaAbsAlphaClamped θ.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α₂) →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    {f₁ : Euc 2 → M}
    (hf1_cont : ContinuousOn f₁ parabLens2D)
    (hf1_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf1_avoid : Disjoint (f₁ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf1_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < c * η_r2W (r p₀))
    (θ_w : BoundaryS1) (hθw_val : θ_w.1 = swarmPuncDiskDiffeo2D.toEquiv.symm torusAntiE0)
    (hf1_miss_mid : ∀ p ∈ parabLens2D, ∀ t : ℝ, |t| ≤ 1 + (7 / 4 : ℝ) * ε →
      f₁ p ≠ (S1.t k).torusMap j (torusThickMap θ_w.1 θ_w.1 (WithLp.toLp 2 ![t, 0]))) :
    ∃ (α_c : ℝ) (f₂ : Euc 2 → M),
      0 < α_c ∧ 2 * α_c < α₀ ∧
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α_c → r2bThetaAbsAlphaClamped φ.1 ≤ α_c →
        ‖v‖ < 1 + (5 / 4 : ℝ) * ε → f₂ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hCl1 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst
  have hCl2 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.2.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_snd
  let S_cor : Set (BoundaryS1 × BoundaryS1) :=
    {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂}
  have hScor_cpt : IsCompact S_cor :=
    ((isClosed_le hCl1 continuous_const).inter (isClosed_le hCl2 continuous_const)).isCompact
  let K_cor : Set Euc4 := mkT '' (S_cor ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKcor_cpt : IsCompact K_cor := (hScor_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε))).image hmkT_c
  have hKcor_dom : K_cor ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by linarith)
    exact (r2bTorusUnpack_torusThickMap
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])).1
  have hth_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
    (euc4FstCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.1)).smul euc4FstCLM.continuous.continuousOn
  have hph_c : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
    (euc4SndCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.2)).smul euc4SndCLM.continuous.continuousOn
  have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
  have hth_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have hph_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackPhi z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.2)]
  have hunpack_mem_cor : ∀ z ∈ r2bTorusUnpackDom,
      r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ≤ α₂ →
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ≤ α₂ →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε → z ∈ K_cor := fun z hz hθ hφ hv =>
    ⟨((⟨_, hth_sph z hz⟩, ⟨_, hph_sph z hz⟩), r2bTorusUnpackV z), ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr hv⟩,
      r2bTorusUnpack_reconstruct hz⟩
  have hOpen_cor : ∀ (a rad : ℝ),
      IsOpen {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
        r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := fun a rad => by
    have h1 := (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen (isOpen_Iio (a := a))
    have h2 := (continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen (isOpen_Iio (a := a))
    have h3 := hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Iio (a := rad))
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio a) ∩
        ((r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad)) =
        {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
          r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < a ∧ ‖r2bTorusUnpackV z‖ < rad} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Function.comp_apply, Set.mem_ofPred_eq]
      tauto
    rw [← heq]; exact h1.inter (h2.inter h3)
  have hHit_bB : ∀ θ φ : BoundaryS1, ∀ v : Euc 2, r2bThetaAbsAlphaClamped θ.1 ≤ α₀' → ‖v‖ ≤ 1 + 2 * ε →
      v 0 = r2bVWall (v 1) → G (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv := fun θ φ v hθ hv hvw => by
    dsimp only [G]; rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inl (by linarith))) hv).2]
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv
    rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    refine ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1), ?_, by rw [heq, s24c_06c1_pinch_rotAnti (by linarith)], hvw⟩
    have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
    have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1)| ≤ 1 / 9 := by
      rw [abs_le]; constructor
      · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
      · exact (hsm (abs_le.mp habs).2).trans_eq hval0'
    have hs2 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1))]
    have hβ2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]
      nlinarith [s24c_06c1_beta_lt sgn hα0 hα200 hρ0 hρ8 hε32 hv, abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]
    linarith
  have hHit_bA : ∀ θ φ : BoundaryS1, ∀ v : Euc 2, r2bThetaAbsAlphaClamped φ.1 ≤ α₀' → ‖v‖ ≤ 1 + 2 * ε →
      v 0 = -r2bVWall (v 1) → G (torusThickMap θ.1 φ.1 v) ∈ s24cKbA Qv := fun θ φ v hφ hv hvw => by
    dsimp only [G]; rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inr (by linarith))) hv).2]
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ s24cKbA Qv
    rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    refine ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha φ.1), ?_, by rw [heq, s24c_06c1_pinch_rotAnti (by linarith)], hvw⟩
    have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
    have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha φ.1)| ≤ 1 / 9 := by
      rw [abs_le]; constructor
      · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
      · exact (hsm (abs_le.mp habs).2).trans_eq hval0'
    have hs2 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha φ.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha φ.1))]
    have hβ2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]
      nlinarith [s24c_06c1_beta_lt sgn hα0 hα200 hρ0 hρ8 hε32 hv, abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]
    linarith
  let B_hit : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
    ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₀' ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₀'}) ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + (7 / 4 : ℝ) * ε)
  have hBhit_cpt : IsCompact B_hit :=
    (((isClosed_le hCl1 continuous_const).inter (isClosed_le hCl2 continuous_const)).isCompact).prod
      (isCompact_closedBall _ _)
  have hBhit_sub : mkT '' B_hit ⊆ K_cor := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    exact ⟨((θ, φ), v), ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans (by linarith))⟩, rfl⟩
  have hGm_hit_c : ContinuousOn (G ∘ mkT) B_hit :=
    (((S1.t k).htor_cd j).continuousOn.mono hKcor_UG).comp hmkT_c.continuousOn fun q hq => hBhit_sub ⟨q, hq, rfl⟩
  let P_hit : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := B_hit ∩ (G ∘ mkT) ⁻¹' (f₁ '' parabLens2D)
  have hPhit_cpt : IsCompact P_hit :=
    hBhit_cpt.of_isClosed_subset
      (hGm_hit_c.preimage_isClosed_of_isClosed hBhit_cpt.isClosed (isCompact_parabLens2D.image_of_continuousOn hf1_cont).isClosed)
      (fun _ h => h.1)
  have hv0_p : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => q.2 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)
  have hv1_p : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => q.2 1) :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)
  have hgapV_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 =>
      min |q.2 0 - r2bVWall (q.2 1)| |q.2 0 + r2bVWall (q.2 1)|) :=
    ((hv0_p.sub (continuous_r2bVWall.comp hv1_p)).abs).min ((hv0_p.add (continuous_r2bVWall.comp hv1_p)).abs)
  have hex_δv : ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ q ∈ P_hit,
      δ_v ≤ |q.2 0 - r2bVWall (q.2 1)| ∧ δ_v ≤ |q.2 0 + r2bVWall (q.2 1)| := by
    by_cases hne : P_hit.Nonempty
    · obtain ⟨q₀, hq₀P, hq₀_min⟩ := hPhit_cpt.exists_isMinOn hne hgapV_c.continuousOn
      have hpos : 0 < min |q₀.2 0 - r2bVWall (q₀.2 1)| |q₀.2 0 + r2bVWall (q₀.2 1)| := by
        refine lt_min (abs_pos.mpr (sub_ne_zero.mpr fun heq => ?_)) (abs_pos.mpr fun heq => ?_)
        · exact Set.disjoint_left.mp hf1_avoid hq₀P.2
            (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inr (hHit_bB q₀.1.1 q₀.1.2 q₀.2 hq₀P.1.1.1
              ((mem_closedBall_zero_iff.mp hq₀P.1.2).trans (by linarith)) heq)))
        · exact Set.disjoint_left.mp hf1_avoid hq₀P.2
            (Or.inr (by rw [s24c_v0AllCapBdy_eq_union]; exact Or.inl (hHit_bA q₀.1.1 q₀.1.2 q₀.2 hq₀P.1.1.2
              ((mem_closedBall_zero_iff.mp hq₀P.1.2).trans (by linarith)) (by linarith))))
      exact ⟨_, hpos, fun q hq => ⟨(hq₀_min hq).trans (min_le_left _ _), (hq₀_min hq).trans (min_le_right _ _)⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun q hq => by rw [hne] at hq; exact False.elim hq⟩
  obtain ⟨δ_v, hδv0, hδv_gap⟩ := hex_δv
  let P_mid : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := P_hit ∩ {q | q.2 1 = 0}
  have hPmid_cpt : IsCompact P_mid :=
    hPhit_cpt.of_isClosed_subset (hPhit_cpt.isClosed.inter (isClosed_eq hv1_p continuous_const)) (fun _ h => h.1)
  have hmaxA_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 =>
      max (r2bThetaAbsAlphaClamped q.1.1.1) (r2bThetaAbsAlphaClamped q.1.2.1)) :=
    (hCl1.comp continuous_fst).max (hCl2.comp continuous_fst)
  have hex_αc : ∃ α_c : ℝ, 0 < α_c ∧ 2 * α_c < α₀ ∧ ∀ q ∈ P_hit,
      max (r2bThetaAbsAlphaClamped q.1.1.1) (r2bThetaAbsAlphaClamped q.1.2.1) ≤ 2 * α_c → q.2 1 ≠ 0 := by
    by_cases hne : P_mid.Nonempty
    · obtain ⟨q₀, hq₀M, hq₀_min⟩ := hPmid_cpt.exists_isMinOn hne hmaxA_c.continuousOn
      have hpos : 0 < max (r2bThetaAbsAlphaClamped q₀.1.1.1) (r2bThetaAbsAlphaClamped q₀.1.2.1) := by
        by_contra hle; push Not at hle
        have h1_0 : r2bThetaAbsAlphaClamped q₀.1.1.1 = 0 :=
          le_antisymm ((le_max_left _ _).trans hle) (by
            unfold r2bThetaAbsAlphaClamped; split_ifs
            · exact le_min (by norm_num) (abs_nonneg _)
            · norm_num)
        have h2_0 : r2bThetaAbsAlphaClamped q₀.1.2.1 = 0 :=
          le_antisymm ((le_max_right _ _).trans hle) (by
            unfold r2bThetaAbsAlphaClamped; split_ifs
            · exact le_min (by norm_num) (abs_nonneg _)
            · norm_num)
        have hq1_eq : q₀.1.1 = θ_w := by
          obtain ⟨_, habs, hrot⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by norm_num) h1_0.le
          have hr0 : r2bThetaRawAlpha q₀.1.1.1 = 0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
          rw [hr0, rotAngle2D_zero] at hrot
          exact Subtype.ext (by
            have := congrArg swarmPuncDiskDiffeo2D.toEquiv.symm hrot
            rw [Equiv.symm_apply_apply] at this; exact this.trans hθw_val.symm)
        have hq2_eq : q₀.1.2 = θ_w := by
          obtain ⟨_, habs, hrot⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by norm_num) h2_0.le
          have hr0 : r2bThetaRawAlpha q₀.1.2.1 = 0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
          rw [hr0, rotAngle2D_zero] at hrot
          exact Subtype.ext (by
            have := congrArg swarmPuncDiskDiffeo2D.toEquiv.symm hrot
            rw [Equiv.symm_apply_apply] at this; exact this.trans hθw_val.symm)
        have hv_eq : q₀.2 = WithLp.toLp 2 ![q₀.2 0, 0] := by
          ext i; fin_cases i
          · rfl
          · change q₀.2 1 = 0; exact hq₀M.2
        rcases hq₀M.1.2 with ⟨p, hp, hfp⟩
        have h0_le : |q₀.2 0| ≤ 1 + (7 / 4 : ℝ) * ε :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₀.2 0).trans (mem_closedBall_zero_iff.mp hq₀M.1.1.2)
        refine hf1_miss_mid p hp (q₀.2 0) h0_le ?_
        rw [hfp]; dsimp only [Function.comp_apply, mkT]; rw [hq1_eq, hq2_eq, ← hv_eq]
      let α_c := min (α₀ / 4) (max (r2bThetaAbsAlphaClamped q₀.1.1.1) (r2bThetaAbsAlphaClamped q₀.1.2.1) / 4)
      refine ⟨α_c, lt_min (by linarith) (by linarith), by have : α_c ≤ α₀ / 4 := min_le_left _ _; linarith,
        fun q hq hle hy0 => ?_⟩
      have hmin : max (r2bThetaAbsAlphaClamped q₀.1.1.1) (r2bThetaAbsAlphaClamped q₀.1.2.1) ≤
          max (r2bThetaAbsAlphaClamped q.1.1.1) (r2bThetaAbsAlphaClamped q.1.2.1) := hq₀_min ⟨hq, hy0⟩
      have hle2 : α_c ≤ max (r2bThetaAbsAlphaClamped q₀.1.1.1) (r2bThetaAbsAlphaClamped q₀.1.2.1) / 4 := min_le_right _ _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨α₀ / 4, by linarith, by linarith, fun q hq _ hy0 => by
        have : q ∈ P_mid := ⟨hq, hy0⟩; rw [hne] at this; exact False.elim this⟩
  obtain ⟨α_c, hαc0, h2αc_lt, hαc_ny0⟩ := hex_αc
  let P_box : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
    P_hit ∩ {q | max (r2bThetaAbsAlphaClamped q.1.1.1) (r2bThetaAbsAlphaClamped q.1.2.1) ≤ 2 * α_c}
  have hPbox_cpt : IsCompact P_box :=
    hPhit_cpt.of_isClosed_subset (hPhit_cpt.isClosed.inter (isClosed_le hmaxA_c continuous_const)) (fun _ h => h.1)
  have hex_δy : ∃ δ_y : ℝ, 0 < δ_y ∧ ∀ q ∈ P_box, δ_y ≤ |q.2 1| := by
    by_cases hne : P_box.Nonempty
    · obtain ⟨q₀, hq₀B, hq₀_min⟩ := hPbox_cpt.exists_isMinOn hne hv1_p.abs.continuousOn
      exact ⟨|q₀.2 1|, abs_pos.mpr (hαc_ny0 q₀ hq₀B.1 hq₀B.2), fun q hq => hq₀_min hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun q hq => by rw [hne] at hq; exact False.elim hq⟩
  obtain ⟨δ_y, hδy0, hδy_gap⟩ := hex_δy
  let ε_v : ℝ := (5 / 4 : ℝ) * ε
  have hεv0 : 0 < ε_v := by dsimp only [ε_v]; linarith
  let lam_c : Euc4 → ℝ := fun z =>
    Real.smoothTransition ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
      (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 4))
  let Ψ_c1 : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (s24cCornerVPush ε_v δ_v δ_y (lam_c z) (r2bTorusUnpackV z))
  let V_c1 : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < 2 * α_c ∧
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < 2 * α_c ∧ ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε}
  have hlamc_01 : ∀ z, 0 ≤ lam_c z ∧ lam_c z ≤ 1 := fun z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      have ha0 := Real.smoothTransition.nonneg ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c)
      have ha1 := Real.smoothTransition.le_one ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
        (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c)
      have hb0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 4))
      have hb1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 4))
      dsimp only [lam_c]; nlinarith⟩
  have hΨc1_c : ContinuousOn Ψ_c1 K_cor := by
    have hlc_c : ContinuousOn lam_c r2bTorusUnpackDom :=
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub
        (continuous_max.comp_continuousOn ((continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).prodMk
         (continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph)))).div_const _)).mul
      (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.sub hv_c.norm).div_const _))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((hth_c.prodMk hph_c).prodMk ((continuous_s24cCornerVPush hεv0 hδv0 hδy0).comp_continuousOn
        (hlc_c.prodMk hv_c)))).mono hKcor_dom
  have hΨc1_maps : ∀ z ∈ K_cor, Ψ_c1 z ∈ K_cor := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
    have hp := (s24cCornerVPush_props hεv0 hδv0 hδy0
      (hlamc_01 (torusThickMap θ.1 φ.1 v)).1 (hlamc_01 (torusThickMap θ.1 φ.1 v)).2 v).1
    exact ⟨((θ, φ), s24cCornerVPush ε_v δ_v δ_y (lam_c (torusThickMap θ.1 φ.1 v)) v),
      ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr (hp.trans (max_le hv_le (by dsimp only [ε_v]; linarith)))⟩,
      by dsimp only [Ψ_c1]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨc1_id : ∀ z ∈ K_cor, z ∉ V_c1 → Ψ_c1 z = z := by
    intro z hz hnot
    have hzd := hKcor_dom hz
    have hlam0 : lam_c z = 0 := by
      have hor : 2 * α_c ≤ max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
          (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z)) ∨ 1 + (7 / 4 : ℝ) * ε ≤ ‖r2bTorusUnpackV z‖ := by
        by_contra h; push Not at h
        exact hnot ⟨hzd, (max_lt_iff.mp h.1).1, (max_lt_iff.mp h.1).2, h.2⟩
      dsimp only [lam_c]
      rcases hor with ha | hv
      · have hz1 : Real.smoothTransition ((2 * α_c - max (r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z))
            (r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z))) / α_c) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hαc0.le)
        rw [hz1, zero_mul]
      · have hz2 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 4)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz2, mul_zero]
    dsimp only [Ψ_c1]; rw [hlam0, s24cCornerVPush_zero, r2bTorusUnpack_reconstruct hzd]
  obtain ⟨f₂, hf2_cont, hf2_on, hf2_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKcor_cpt hKcor_UG
      (hOpen_cor (2 * α_c) (1 + (7 / 4 : ℝ) * ε))
      (fun z hz => hunpack_mem_cor z hz.1 (by linarith [hz.2.1]) (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKcor_inj hΨc1_c hΨc1_maps hΨc1_id hf1_cont
  refine ⟨α_c, f₂, hαc0, h2αc_lt, hf2_cont, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hf2_out p fun ⟨z, hzV, hzeq⟩ => by
      have hzK : z ∈ K_cor := hunpack_mem_cor z hzV.1 (by linarith [hzV.2.1])
        (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2])
      rw [hf1_bdry p hp] at hzeq
      exact hBdry_miss_cor p hp ⟨z, hzK, hzeq⟩, hf1_bdry p hp]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hf1m : f₁ p ∈ G '' K_cor
    · rcases hf1m with ⟨z, hz, hzeq⟩
      rw [hf2_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · exact Set.disjoint_left.mp hKcor_disj_K ⟨_, hΨc1_maps z hz, rfl⟩ hKa
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
        by_cases hbox : max (r2bThetaAbsAlphaClamped θ.1) (r2bThetaAbsAlphaClamped φ.1) ≤ 2 * α_c ∧ ‖v‖ ≤ 1 + (7 / 4 : ℝ) * ε
        · have hqP : ((θ, φ), v) ∈ P_hit :=
            ⟨⟨⟨(le_max_left _ _).trans (hbox.1.trans (by linarith)),
               (le_max_right _ _).trans (hbox.1.trans (by linarith))⟩, mem_closedBall_zero_iff.mpr hbox.2⟩,
             ⟨p, hp, hzeq.symm⟩⟩
          have hgv := hδv_gap _ hqP
          have hvne : v 0 ≠ r2bVWall (v 1) ∧ v 0 ≠ -r2bVWall (v 1) :=
            ⟨fun h => by rw [h, sub_self, abs_zero] at hgv; linarith [hgv.1],
             fun h => by rw [h, neg_add_cancel, abs_zero] at hgv; linarith [hgv.2]⟩
          set v' := s24cCornerVPush ε_v δ_v δ_y (lam_c (torusThickMap θ.1 φ.1 v)) v
          have hv'p := s24cCornerVPush_props hεv0 hδv0 hδy0
            (hlamc_01 (torusThickMap θ.1 φ.1 v)).1 (hlamc_01 (torusThickMap θ.1 φ.1 v)).2 v
          have hv'ne : v' 0 ≠ r2bVWall (v' 1) ∧ v' 0 ≠ -r2bVWall (v' 1) := hv'p.2.2.1 hvne
          have hv'le : ‖v'‖ ≤ 1 + 2 * ε := hv'p.1.trans (max_le hv_le (by dsimp only [ε_v]; linarith))
          have hΨeq : Ψ_c1 (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
            dsimp only [Ψ_c1, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
          rw [hΨeq] at hKb
          have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by linarith)
          rw [s24c_v0AllCapBdy_eq_union] at hKb
          change G (torusThickMap θ.1 φ.1 v') ∈ s24cKbA Qv ∨ G (torusThickMap θ.1 φ.1 v') ∈ v6StepDKbB Qv at hKb
          dsimp only [G] at hKb
          rw [(hExt_eq θ φ v' (hQ_gt θ φ (Or.inl hθ)) hv'le).2] at hKb
          rcases hKb with hA_hit | hB_hit
          · change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ s24cKbA Qv at hA_hit
            obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hA_hit
            exact hv'ne.2 hvw'
          · change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv at hB_hit
            obtain ⟨_, _, _, hvw'⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
              θ φ (hv'54 0) (hv'54 1)).mp hB_hit
            exact hv'ne.1 hvw'
        · have hnotV : torusThickMap θ.1 φ.1 v ∉ V_c1 := fun hV =>
            hbox ⟨max_le (by rw [← hu.2.2.1]; exact hV.2.1.le) (by rw [← hu.2.2.2]; exact hV.2.2.1.le),
                  by rw [← hu.2.1]; exact hV.2.2.2.le⟩
          rw [hΨc1_id _ ⟨((θ, φ), v), ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩ hnotV] at hKb
          change G (mkT ((θ, φ), v)) ∈ v0AllCapBdy Qv at hKb; rw [hzeq] at hKb
          exact Set.disjoint_left.mp hf1_avoid ⟨p, hp, rfl⟩ (Or.inr hKb)
    · rw [hf2_out p fun ⟨z, hzV, hzeq⟩ => hf1m ⟨z, hunpack_mem_cor z hzV.1 (by linarith [hzV.2.1])
        (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf1_avoid ⟨p, hp, rfl⟩ hmem
  · intro p hp
    by_cases hf1m : f₁ p ∈ G '' K_cor
    · rcases hf1m with ⟨z, hz, hzeq⟩
      rw [hf2_on p z hz hzeq.symm]; exact hKcor_shell _ ⟨_, hΨc1_maps z hz, rfl⟩
    · rw [hf2_out p fun ⟨z, hzV, hzeq⟩ => hf1m ⟨z, hunpack_mem_cor z hzV.1 (by linarith [hzV.2.1])
        (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩]
      exact hf1_shell p hp
  · intro p hp θ φ v hθ hφ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_cor :=
      ⟨((θ, φ), v), ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hf1m : f₁ p ∈ G '' K_cor
    · rcases hf1m with ⟨z₀, hz₀, hz₀eq⟩
      rw [hf2_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKcor_inj (hΨc1_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
      set v' := s24cCornerVPush ε_v δ_v δ_y (lam_c (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'p := s24cCornerVPush_props hεv0 hδv0 hδy0
        (hlamc_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1 (hlamc_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε := hv'p.1.trans (max_le hv₀_le (by dsimp only [ε_v]; linarith))
      have hΨeq : Ψ_c1 (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ_c1, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have huv' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'_le; linarith [(abs_le.mp this).1])
      have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le; linarith [(abs_le.mp this).1])
      have hθeq : θ₀.1 = θ.1 := by rw [← huv'.2.2.1, hze, huv.2.2.1]
      have hφeq : φ₀.1 = φ.1 := by rw [← huv'.2.2.2, hze, huv.2.2.2]
      have hveq : v' = v := by dsimp only [v']; rw [← huv'.2.1, hze, huv.2.1]
      by_cases hv₀R : 1 + ε_v ≤ ‖v₀‖
      · have hge : 1 + ε_v ≤ ‖v'‖ := hv'p.2.1 hv₀R
        rw [hveq] at hge; dsimp only [ε_v] at hge; linarith
      · push Not at hv₀R
        have hl1 : lam_c (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
          dsimp only [lam_c]; rw [hu₀.2.2.1, hu₀.2.2.2, hu₀.2.1, hθeq, hφeq]
          rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hαc0]; linarith [max_le hθ hφ]),
              Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; dsimp only [ε_v] at hv₀R; linarith), mul_one]
        have hqP : ((θ₀, φ₀), v₀) ∈ P_hit :=
          ⟨⟨⟨by rw [hθeq]; linarith, by rw [hφeq]; linarith⟩,
            mem_closedBall_zero_iff.mpr (by dsimp only [ε_v] at hv₀R; linarith)⟩, ⟨p, hp, hz₀eq.symm⟩⟩
        have hqB : ((θ₀, φ₀), v₀) ∈ P_box :=
          ⟨hqP, by show max (r2bThetaAbsAlphaClamped θ₀.1) (r2bThetaAbsAlphaClamped φ₀.1) ≤ 2 * α_c; rw [hθeq, hφeq]; exact (max_le hθ hφ).trans (by linarith)⟩
        have hgv := hδv_gap _ hqP
        have hgy := hδy_gap _ hqB
        have heq_n : ‖v'‖ = 1 + ε_v := hv'p.2.2.2 hl1 hv₀R.le hgv.1 hgv.2 hgy
        rw [hveq] at heq_n; dsimp only [ε_v] at heq_n; linarith
    · rw [hf2_out p fun ⟨z, hzV, hzeq⟩ => hf1m ⟨z, hunpack_mem_cor z hzV.1 (by linarith [hzV.2.1])
        (by linarith [hzV.2.2.1]) (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
      exact hf1m ⟨_, hzt, hEq.symm⟩

set_option maxHeartbeats 800000 in
/-- Modular Step 3: given `f₂` clearing `{max α_θ α_φ ≤ α_c} × ball 0 (1 + 5ε/4)`, applies
`s24cCornerAlphaScale` inside `K_cor` to clear `{α_θ < α₂ ∧ α_φ < α₂} × closedBall 0 (1 + ε)`
while avoiding `K_avoid ∪ v0AllCapBdy Qv`. -/
private lemma s24c_06c1_step3_corner_expand
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α_par ρ : ℝ)
    (hα0 : 0 < α_par) (hα200 : α_par ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α_par / 8)
    {α_c α₂ ε : ℝ}
    (hαc0 : 0 < α_c) (hαclt : α_c < α₂) (hα₂lt : α₂ < 1 / 4)
    (hval2 : swarmNarrowPinchAngle ρ α₂ = 1256 / 10000)
    (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32)
    {η_r2W : ControlRadius} {c : ℝ} {p₀ : M} {K_avoid : Set M} {Φ_col : Euc4 → M}
    (hKcor_UG :
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ (S1.t k).torusOpenDom j)
    (hKcor_inj : Set.InjOn ((S1.t k).torusMap j)
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hKcor_shell : ∀ y ∈ (S1.t k).torusMap j ''
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))),
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hKcor_disj_K : Disjoint ((S1.t k).torusMap j ''
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hBdry_miss_cor : ∀ p ∈ parabLensBdry2D,
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ (S1.t k).torusMap j ''
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    (hExt_eq : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)))
    (hQ_gt : ∀ θ φ : BoundaryS1,
      (r2bThetaAbsAlphaClamped θ.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α₂) →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    {f₂ : Euc 2 → M}
    (hf2_cont : ContinuousOn f₂ parabLens2D)
    (hf2_bdry : ∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf2_avoid : Disjoint (f₂ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf2_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < c * η_r2W (r p₀))
    (hf2_clear_box : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α_c → r2bThetaAbsAlphaClamped φ.1 ≤ α_c →
      ‖v‖ < 1 + (5 / 4 : ℝ) * ε → f₂ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f₃ : Euc 2 → M,
      ContinuousOn f₃ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₃ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₃ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₃ p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 < α₂ → r2bThetaAbsAlphaClamped φ.1 < α₂ →
        ‖v‖ ≤ 1 + ε → f₃ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have hρ1 : ρ ≤ 1 := by linarith
  let G := (S1.t k).torusMap j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hCl1 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst
  have hCl2 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.2.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_snd
  let S_cor : Set (BoundaryS1 × BoundaryS1) :=
    {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂}
  have hScor_cpt : IsCompact S_cor :=
    ((isClosed_le hCl1 continuous_const).inter (isClosed_le hCl2 continuous_const)).isCompact
  let K_cor : Set Euc4 := mkT '' (S_cor ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKcor_cpt : IsCompact K_cor := (hScor_cpt.prod (isCompact_closedBall 0 (1 + 2 * ε))).image hmkT_c
  have hKcor_dom : K_cor ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by linarith)
    exact (r2bTorusUnpack_torusThickMap
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])).1
  have hth_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
    (euc4FstCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.1)).smul euc4FstCLM.continuous.continuousOn
  have hph_c : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
    (euc4SndCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.2)).smul euc4SndCLM.continuous.continuousOn
  have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
  have hth_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have hph_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackPhi z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackPhi]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.2)]
  have hunpack_mem_cor : ∀ z ∈ r2bTorusUnpackDom,
      r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ≤ α₂ →
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) ≤ α₂ →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε → z ∈ K_cor := fun z hz hθ hφ hv =>
    ⟨((⟨_, hth_sph z hz⟩, ⟨_, hph_sph z hz⟩), r2bTorusUnpackV z), ⟨⟨hθ, hφ⟩, mem_closedBall_zero_iff.mpr hv⟩,
      r2bTorusUnpack_reconstruct hz⟩
  have hOpen_cor : IsOpen {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α₂ ∧
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α₂ ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 2 : ℝ) * ε} := by
    have h1 := (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen (isOpen_Iio (a := α₂))
    have h2 := (continuousOn_r2bThetaAbsAlphaClamped.comp hph_c hph_sph).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen (isOpen_Iio (a := α₂))
    have h3 := hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Iio (a := 1 + (3 / 2 : ℝ) * ε))
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio α₂) ∩
        ((r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackPhi) ⁻¹' Set.Iio α₂) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio (1 + (3 / 2 : ℝ) * ε))) =
        {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α₂ ∧
          r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α₂ ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 2 : ℝ) * ε} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Function.comp_apply, Set.mem_ofPred_eq]
      tauto
    rw [← heq]; exact h1.inter (h2.inter h3)
  let Ψ_c2 : Euc4 → Euc4 := fun z =>
    let a := r2bThetaRawAlpha (r2bTorusUnpackTheta z)
    let b := r2bThetaRawAlpha (r2bTorusUnpackPhi z)
    let s := s24cCornerAlphaScale α_c α₂ ε ‖r2bTorusUnpackV z‖ a b
    torusThickMap (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a) torusAntiE0))
      (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b) torusAntiE0)) (r2bTorusUnpackV z)
  let V_c2 : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α₂ ∧
      r2bThetaAbsAlphaClamped (r2bTorusUnpackPhi z) < α₂ ∧ ‖r2bTorusUnpackV z‖ < 1 + (3 / 2 : ℝ) * ε}
  have hΨc2_c : ContinuousOn Ψ_c2 K_cor := by
    have ha_c : ContinuousOn (fun z => r2bThetaRawAlpha (r2bTorusUnpackTheta z)) r2bTorusUnpackDom :=
      s24c_06c1_continuous_rawAlpha.comp_continuousOn hth_c
    have hb_c : ContinuousOn (fun z => r2bThetaRawAlpha (r2bTorusUnpackPhi z)) r2bTorusUnpackDom :=
      s24c_06c1_continuous_rawAlpha.comp_continuousOn hph_c
    have htriple_c : ContinuousOn (fun z : Euc4 =>
        (‖r2bTorusUnpackV z‖, (r2bThetaRawAlpha (r2bTorusUnpackTheta z),
          r2bThetaRawAlpha (r2bTorusUnpackPhi z)))) r2bTorusUnpackDom :=
      hv_c.norm.prodMk (ha_c.prodMk hb_c)
    have hs_c : ContinuousOn (fun z => s24cCornerAlphaScale α_c α₂ ε ‖r2bTorusUnpackV z‖
        (r2bThetaRawAlpha (r2bTorusUnpackTheta z)) (r2bThetaRawAlpha (r2bTorusUnpackPhi z))) r2bTorusUnpackDom := by
      have h := (continuous_s24cCornerAlphaScale (α_c := α_c) (α₂ := α₂) (ε := ε) hαc0).comp_continuousOn htriple_c
      exact h
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp s24c_06c1_continuous_rotAnti).comp_continuousOn (hs_c.mul ha_c)).prodMk
        ((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp s24c_06c1_continuous_rotAnti).comp_continuousOn (hs_c.mul hb_c))).prodMk
        hv_c)).mono hKcor_dom
  have hΨc2_maps : ∀ z ∈ K_cor, Ψ_c2 z ∈ K_cor := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
    obtain ⟨_, habs_θ, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    obtain ⟨_, habs_φ, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    set s := s24cCornerAlphaScale α_c α₂ ε ‖v‖ (r2bThetaRawAlpha θ.1) (r2bThetaRawAlpha φ.1)
    have hsp := s24cCornerAlphaScale_props (α₂ := α₂) hαc0 hαclt hε0
      (r := ‖v‖) (a := r2bThetaRawAlpha θ.1) (b := r2bThetaRawAlpha φ.1)
    have hm_le : max |s * r2bThetaRawAlpha θ.1| |s * r2bThetaRawAlpha φ.1| ≤ α₂ :=
      hsp.2.1.trans (max_le (max_le habs_θ habs_φ) le_rfl)
    let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * r2bThetaRawAlpha θ.1) torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * r2bThetaRawAlpha φ.1) torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hθ'a := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith [(le_max_left _ _).trans hm_le]) (Equiv.apply_symm_apply _ _)).2
    have hφ'a := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith [(le_max_right _ _).trans hm_le]) (Equiv.apply_symm_apply _ _)).2
    exact ⟨((θ', φ'), v), ⟨⟨by rw [hθ'a]; exact (le_max_left _ _).trans hm_le,
      by rw [hφ'a]; exact (le_max_right _ _).trans hm_le⟩, hv⟩,
      by dsimp only [Ψ_c2, θ', φ', s]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨc2_id : ∀ z ∈ K_cor, z ∉ V_c2 → Ψ_c2 z = z := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩ hnot
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
    obtain ⟨_, _, heq_θ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    obtain ⟨_, _, heq_φ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
    have hθa := (r2b_absAlpha_of_rotAnti (by linarith) heq_θ).2
    have hφa := (r2b_absAlpha_of_rotAnti (by linarith) heq_φ).2
    have hor : α₂ ≤ max |r2bThetaRawAlpha θ.1| |r2bThetaRawAlpha φ.1| ∨ 1 + (5 / 4 : ℝ) * ε ≤ ‖v‖ := by
      by_contra h; push Not at h
      exact hnot ⟨hu.1, by rw [hu.2.2.1, hθa]; exact (max_lt_iff.mp h.1).1,
        by rw [hu.2.2.2, hφa]; exact (max_lt_iff.mp h.1).2, by rw [hu.2.1]; linarith [h.2]⟩
    have hs1 := (s24cCornerAlphaScale_props (α₂ := α₂) hαc0 hαclt hε0
      (r := ‖v‖) (a := r2bThetaRawAlpha θ.1) (b := r2bThetaRawAlpha φ.1)).2.2.1 hor
    dsimp only [Ψ_c2]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hs1, one_mul, one_mul, ← heq_θ, ← heq_φ,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨f₃, hf3_cont, hf3_on, hf3_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKcor_cpt hKcor_UG hOpen_cor
      (fun z hz => hunpack_mem_cor z hz.1 hz.2.1.le hz.2.2.1.le (by linarith [hz.2.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKcor_inj hΨc2_c hΨc2_maps hΨc2_id hf2_cont
  refine ⟨f₃, hf3_cont, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hf3_out p fun ⟨z, hzV, hzeq⟩ => by
      have hzK : z ∈ K_cor := hunpack_mem_cor z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2])
      rw [hf2_bdry p hp] at hzeq
      exact hBdry_miss_cor p hp ⟨z, hzK, hzeq⟩, hf2_bdry p hp]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hf2m : f₂ p ∈ G '' K_cor
    · rcases hf2m with ⟨z, hz, hzeq⟩
      rw [hf3_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · exact Set.disjoint_left.mp hKcor_disj_K ⟨_, hΨc2_maps z hz, rfl⟩ hKa
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
        obtain ⟨_, habs_θ, heq_θ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
        obtain ⟨_, habs_φ, heq_φ⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ
        set a := r2bThetaRawAlpha θ.1
        set b := r2bThetaRawAlpha φ.1
        set s := s24cCornerAlphaScale α_c α₂ ε ‖v‖ a b
        have hsp := s24cCornerAlphaScale_props (α₂ := α₂) hαc0 hαclt hε0 (r := ‖v‖) (a := a) (b := b)
        have hm_le : max |s * a| |s * b| ≤ α₂ := hsp.2.1.trans (max_le (max_le habs_θ habs_φ) le_rfl)
        let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a) torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b) torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hθ'eq : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D (s * a) torusAntiE0 := Equiv.apply_symm_apply _ _
        have hφ'eq : swarmPuncDiskDiffeo2D.toEquiv φ'.1 = rotAngle2D (s * b) torusAntiE0 := Equiv.apply_symm_apply _ _
        have hθ'a : r2bThetaAbsAlphaClamped θ'.1 ≤ α₂ := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith [(le_max_left _ _).trans hm_le]) hθ'eq).2]; exact (le_max_left _ _).trans hm_le
        have hΨeq : Ψ_c2 (torusThickMap θ.1 φ.1 v) = torusThickMap θ'.1 φ'.1 v := by
          dsimp only [Ψ_c2, θ', φ', s, a, b]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by linarith)
        rw [hΨeq, s24c_v0AllCapBdy_eq_union] at hKb
        change G (torusThickMap θ'.1 φ'.1 v) ∈ s24cKbA Qv ∨ G (torusThickMap θ'.1 φ'.1 v) ∈ v6StepDKbB Qv at hKb
        dsimp only [G] at hKb
        rw [(hExt_eq θ' φ' v (hQ_gt θ' φ' (Or.inl hθ'a)) hv_le).2] at hKb
        refine Set.disjoint_left.mp hf2_avoid ⟨p, hp, rfl⟩ (Or.inr ?_)
        rw [← hzeq, s24c_v0AllCapBdy_eq_union]
        change G (torusThickMap θ.1 φ.1 v) ∈ s24cKbA Qv ∨ G (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv
        dsimp only [G]
        rw [(hExt_eq θ φ v (hQ_gt θ φ (Or.inl hθ)) hv_le).2]
        rcases hKb with hA_hit | hB_hit
        · left
          change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ s24cKbA Qv at hA_hit
          obtain ⟨s', hs'b, hφ's, hvw⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ' φ' (hv54 0) (hv54 1)).mp hA_hit
          rw [hφ'eq, s24c_06c1_pinch_rotAnti (by linarith [(le_max_right _ _).trans hm_le])] at hφ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hsq := s24c_06c1_mono_pinch_sq (α₂ := α₂) (a := b) (a' := s * b) hρ0 hρ1 (by linarith)
            (show |b| ≤ |s * b| by
              rw [abs_mul, abs_of_pos (show 0 < s by linarith [hsp.1])]
              nlinarith [abs_nonneg b, hsp.1])
            ((le_max_right _ _).trans hm_le) hs'abs hφ's
          change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ s24cKbA Qv
          rw [s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
          exact ⟨swarmNarrowPinchAngle ρ b, by linarith, by rw [heq_φ, s24c_06c1_pinch_rotAnti (by linarith)], hvw⟩
        · right
          change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv at hB_hit
          obtain ⟨s', hs'b, hθ's, hvw⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ' φ' (hv54 0) (hv54 1)).mp hB_hit
          rw [hθ'eq, s24c_06c1_pinch_rotAnti (by linarith [(le_max_left _ _).trans hm_le])] at hθ's
          have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
            (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
          have hsq := s24c_06c1_mono_pinch_sq (α₂ := α₂) (a := a) (a' := s * a) hρ0 hρ1 (by linarith)
            (show |a| ≤ |s * a| by
              rw [abs_mul, abs_of_pos (show 0 < s by linarith [hsp.1])]
              nlinarith [abs_nonneg a, hsp.1])
            ((le_max_left _ _).trans hm_le) hs'abs hθ's
          change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv
          rw [s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
          exact ⟨swarmNarrowPinchAngle ρ a, by linarith, by rw [heq_θ, s24c_06c1_pinch_rotAnti (by linarith)], hvw⟩
    · rw [hf3_out p fun ⟨z, hzV, hzeq⟩ => hf2m ⟨z, hunpack_mem_cor z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hmem
      exact Set.disjoint_left.mp hf2_avoid ⟨p, hp, rfl⟩ hmem
  · intro p hp
    by_cases hf2m : f₂ p ∈ G '' K_cor
    · rcases hf2m with ⟨z, hz, hzeq⟩
      rw [hf3_on p z hz hzeq.symm]; exact hKcor_shell _ ⟨_, hΨc2_maps z hz, rfl⟩
    · rw [hf3_out p fun ⟨z, hzV, hzeq⟩ => hf2m ⟨z, hunpack_mem_cor z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩]
      exact hf2_shell p hp
  · intro p hp θ φ v hθ hφ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_cor :=
      ⟨((θ, φ), v), ⟨⟨hθ.le, hφ.le⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hf2m : f₂ p ∈ G '' K_cor
    · rcases hf2m with ⟨z₀, hz₀, hz₀eq⟩
      rw [hf3_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKcor_inj (hΨc2_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨⟨hθ₀, hφ₀⟩, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
      obtain ⟨_, habs_θ₀, heq_θ₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ₀
      obtain ⟨_, habs_φ₀, heq_φ₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hφ₀
      set a₀ := r2bThetaRawAlpha θ₀.1
      set b₀ := r2bThetaRawAlpha φ₀.1
      set s := s24cCornerAlphaScale α_c α₂ ε ‖v₀‖ a₀ b₀
      have hsp := s24cCornerAlphaScale_props (α₂ := α₂) hαc0 hαclt hε0 (r := ‖v₀‖) (a := a₀) (b := b₀)
      have hm_le : max |s * a₀| |s * b₀| ≤ α₂ := hsp.2.1.trans (max_le (max_le habs_θ₀ habs_φ₀) le_rfl)
      let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * a₀) torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let φ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (s * b₀) torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hΨeq : Ψ_c2 (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ'.1 φ'.1 v₀ := by
        dsimp only [Ψ_c2, θ', φ', s, a₀, b₀]; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have hu' := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (v := v₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
      have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
      have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
      have hθeq : θ'.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
      have hφeq : φ'.1 = φ.1 := by rw [← hu'.2.2.2, hze, huv.2.2.2]
      have hm_ge : α_c ≤ max |a₀| |b₀| := by
        by_contra hlt; push Not at hlt
        have h1 : r2bThetaAbsAlphaClamped θ₀.1 ≤ α_c := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) heq_θ₀).2]; exact (max_lt_iff.mp hlt).1.le
        have h2 : r2bThetaAbsAlphaClamped φ₀.1 ≤ α_c := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) heq_φ₀).2]; exact (max_lt_iff.mp hlt).2.le
        exact hf2_clear_box p hp θ₀ φ₀ v₀ h1 h2 (by rw [hveq]; linarith) hz₀eq.symm
      have hmax_eq : max |s * a₀| |s * b₀| = α₂ := hsp.2.2.2 (by rw [hveq]; exact hv) hm_ge (max_le habs_θ₀ habs_φ₀)
      have hθ'a := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith [(le_max_left _ _).trans hm_le]) (Equiv.apply_symm_apply _ _)).2
      have hφ'a := (r2b_absAlpha_of_rotAnti (θ := φ') (by linarith [(le_max_right _ _).trans hm_le]) (Equiv.apply_symm_apply _ _)).2
      rw [hθeq] at hθ'a; rw [hφeq] at hφ'a
      have : max (r2bThetaAbsAlphaClamped θ.1) (r2bThetaAbsAlphaClamped φ.1) < α₂ := max_lt hθ hφ
      rw [hθ'a, hφ'a, hmax_eq] at this
      exact lt_irrefl _ this
    · rw [hf3_out p fun ⟨z, hzV, hzeq⟩ => hf2m ⟨z, hunpack_mem_cor z hzV.1 hzV.2.1.le hzV.2.2.1.le (by linarith [hzV.2.2.2]), hzeq⟩] at hEq
      exact hf2m ⟨_, hzt, hEq.symm⟩

set_option maxHeartbeats 800000 in
/-- **Complete Two-Wall Corner Clearing (`s24c_06c1_parTorus_clear_corner_capBdy_free`)**:
Clears `{α_θ < α₂ ∧ α_φ < α₂} × closedBall 0 (1 + ε)` for a Stage-1 `.parallelTorus` while strictly
avoiding `K_avoid ∪ v0AllCapBdy Qv`, staying in the `(c, L)`-shell, and fixing `parabLensBdry2D`
(`Φ_col`), AND exports the full `K_band` injectivity/shell/avoidance package for `S24C_06C2`. -/
theorem s24c_06c1_parTorus_clear_corner_capBdy_free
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
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M} {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_avoid ∪ v0AllCapBdy Qv))
    (hΦ_disj_tor : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBand_avoid : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid ∧
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1))) < c * η_r2W (r p₀)) :
    ∃ (α₀ α₀' α₁ α_s α₂ ε : ℝ),
      0 < α₀ ∧ α₀ < α₀' ∧ α₀' < α₁ ∧ α₁ < α_s ∧ α_s < α₂ ∧ α₂ < 1 / 4 ∧
      swarmNarrowPinchAngle ρ α₀ = 1 / 10 ∧
      swarmNarrowPinchAngle ρ α₀' = 1 / 9 ∧
      swarmNarrowPinchAngle ρ α₁ = 1252 / 10000 ∧
      swarmNarrowPinchAngle ρ α_s = 1254 / 10000 ∧
      swarmNarrowPinchAngle ρ α₂ = 1256 / 10000 ∧
      0 < ε ∧ ε ≤ 1 / 32 ∧
      (let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
       let K_band : Set Euc4 :=
         mkT '' ({q : BoundaryS1 × BoundaryS1 |
           r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
           Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
       K_band ⊆ (S1.t k).torusOpenDom j ∧
       Set.InjOn ((S1.t k).torusMap j) K_band ∧
       (∀ y ∈ (S1.t k).torusMap j '' K_band, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
       Disjoint ((S1.t k).torusMap j '' K_band)
         (K_avoid ∪ Φ_col '' Metric.cthickening (ρ_c / 2) parabLensBdry4D)) ∧
      (∀ θ φ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 → α₁ ≤ r2bThetaAbsAlphaClamped φ.1 →
        (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + ε →
          torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
          (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ v0AllCapBdy Qv) ∧
      (∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 + 2 * ε →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v))) ∧
      ∃ f₃ : Euc 2 → M,
        ContinuousOn f₃ parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f₃ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f₃ '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f₃ p)) < c * η_r2W (r p₀)) ∧
        (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
          r2bThetaAbsAlphaClamped θ.1 < α₂ → r2bThetaAbsAlphaClamped φ.1 < α₂ →
          ‖v‖ ≤ 1 + ε → f₃ p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) := by
  classical
  have hk_kind := hKind k j; have hk_ext := hExt k j
  rw [hkind_eq] at hk_kind hk_ext
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨α₀, α₀', α₁, α_s, α₂, hα₀0, hα₀lt, hα₀'lt, hα₁lt, hαslt, hα₂lt,
    hval0, hval0', hval1, hvals, hval2⟩ := s24c_exists_pinch_thresholds_ext hρ0 hρ1
  obtain ⟨ε_in, hεin0, hin⟩ :=
    r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt k j
  let G := (S1.t k).torusMap j
  let UG := (S1.t k).torusOpenDom j
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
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
  have hQ_gt : ∀ θ φ : BoundaryS1,
      (r2bThetaAbsAlphaClamped θ.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α₂) →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ hor => by
    rcases hor with hθ | hφ
    · have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hθ
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    · have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hφ
      nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hCl1 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst
  have hCl2 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.2.1) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_snd
  let S_band : Set (BoundaryS1 × BoundaryS1) :=
    {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂}
  have hSband_cpt : IsCompact S_band :=
    ((isClosed_le hCl1 continuous_const).union (isClosed_le hCl2 continuous_const)).isCompact
  let K_b0 : Set Euc4 := mkT '' (S_band ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKb0_cpt : IsCompact K_b0 := (hSband_cpt.prod (isCompact_closedBall 0 1)).image hmkT_c
  let U_b0 : Set Euc4 :=
    Metric.thickening r_inj modelPuncturedTorus4D ∩ G ⁻¹' (U_shell ∩ (K_avoid ∪ K_col)ᶜ)
  have hUb0_open : IsOpen U_b0 :=
    (((S1.t k).htor_cd j).continuousOn.mono hrinj_sub).isOpen_inter_preimage
      Metric.isOpen_thickening (hU_open.inter (hK_cl.union hKcol_cl).isOpen_compl)
  have hKb0_sub : K_b0 ⊆ U_b0 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hor, hv⟩, rfl⟩
    have hQ := hQ_gt θ φ hor
    have hq_mem : (θ, φ) ∈ torusPunctured2D := by change (1 / 16 : ℝ) ≤ _; linarith
    have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D := ⟨((θ, φ), ⟨v, hv⟩), ⟨hq_mem, trivial⟩, rfl⟩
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
  let K_band : Set Euc4 := mkT '' (S_band ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKband_sub_Ub0 : K_band ⊆ U_b0 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hor, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hKb0_sub ⟨((θ, φ), v), ⟨hor, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      let vp : Euc 2 := ‖v‖⁻¹ • v
      have hvpn : ‖vp‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hvd : ‖v - vp‖ = ‖v‖ - 1 := by
        have : v - vp = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      refine hrb_sub (Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 vp,
        ⟨((θ, φ), vp), ⟨hor, mem_closedBall_zero_iff.mpr hvpn.le⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]; linarith [s24c_06c1_torusThickMap_v_lip θ φ v vp]
  have hKband_UG : K_band ⊆ UG := fun z hz => hrinj_sub (hKband_sub_Ub0 hz).1
  have hKband_inj : Set.InjOn G K_band := hrinj.mono fun z hz => (hKband_sub_Ub0 hz).1
  have hKband_shell : ∀ y ∈ G '' K_band, dist (r p₀) (r y) < c * η_r2W (r p₀) := by
    rintro _ ⟨z, hz, rfl⟩; exact (hKband_sub_Ub0 hz).2.1
  have hKband_disj : Disjoint (G '' K_band) (K_avoid ∪ K_col) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hm; exact (hKband_sub_Ub0 hz).2.2 hm
  let K_cor : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α₂ ∧ r2bThetaAbsAlphaClamped q.2.1 ≤ α₂} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKcor_sub_band : K_cor ⊆ K_band := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, _⟩, hv⟩, rfl⟩; exact ⟨((θ, φ), v), ⟨Or.inl hθ, hv⟩, rfl⟩
  -- Step 1: Avoid the 1D curve `γ_mid`!
  let θ_w : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm torusAntiE0, by
    rw [mem_sphere_zero_iff_norm]; exact s24c_06c1_symm_norm _ norm_torusAntiE0⟩
  have hθw_eq : swarmPuncDiskDiffeo2D.toEquiv θ_w.1 = rotAngle2D 0 torusAntiE0 := by
    rw [rotAngle2D_zero]; exact Equiv.apply_symm_apply _ _
  have hθw_alpha : r2bThetaAbsAlphaClamped θ_w.1 = 0 := by
    have := (r2b_absAlpha_of_rotAnti (θ := θ_w) (by norm_num) hθw_eq).2; simpa using this
  let v_mid : Euc 1 → Euc 2 := fun s => WithLp.toLp 2 ![(1 + (7 / 4 : ℝ) * ε) * Real.sin (s 0), 0]
  let curve_mid : Euc 1 → M := fun s => G (torusThickMap θ_w.1 θ_w.1 (v_mid s))
  have hv_mid_le : ∀ s : Euc 1, ‖v_mid s‖ ≤ 1 + (7 / 4 : ℝ) * ε := fun s => by
    have hsq : ‖v_mid s‖ ^ 2 ≤ (1 + (7 / 4 : ℝ) * ε) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v_mid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, sq_abs]
      nlinarith [Real.sin_sq_le_one (s 0), sq_nonneg (1 + (7 / 4 : ℝ) * ε)]
    nlinarith [norm_nonneg (v_mid s)]
  have hcurve_in_band : ∀ s : Euc 1, torusThickMap θ_w.1 θ_w.1 (v_mid s) ∈ K_band := fun s =>
    ⟨((θ_w, θ_w), v_mid s), ⟨Or.inl (by rw [hθw_alpha]; linarith),
      mem_closedBall_zero_iff.mpr ((hv_mid_le s).trans (by linarith))⟩, rfl⟩
  have hcurve_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ curve_mid := by
    have hEuc : ContDiff ℝ ∞ (fun s : Euc 1 => torusThickMap θ_w.1 θ_w.1 (v_mid s)) := by
      have hEq : (fun s : Euc 1 => torusThickMap θ_w.1 θ_w.1 (v_mid s)) =
          fun s : Euc 1 => euc2ProdToEuc4CLM
            ((1 + (1 / 4 : ℝ) * ((1 + (7 / 4 : ℝ) * ε) * Real.sin (s 0))) • θ_w.1, θ_w.1) := by
        funext s; unfold torusThickMap
        change euc2ProdToEuc4 _ = euc2ProdToEuc4 _
        simp [v_mid]
      rw [hEq]
      exact euc2ProdToEuc4CLM.contDiff.comp
        (((contDiff_const.add (contDiff_const.mul (contDiff_const.mul
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)))).smul contDiff_const).prodMk
          contDiff_const)
    exact ((S1.t k).htor_cd j).comp_contMDiff hEuc.contMDiff fun s => hKband_UG (hcurve_in_band s)
  let K_c : Set (Euc 1) := Metric.closedBall (0 : Euc 1) (Real.pi / 2)
  have hKc_cpt : IsCompact K_c := isCompact_closedBall _ _
  have hΦ'_disj_C : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) (curve_mid '' K_c) :=
    hKband_disj.symm.mono (Set.image_mono hth'_sub |>.trans Set.subset_union_right)
      (by rintro _ ⟨s, _, rfl⟩; exact ⟨_, hcurve_in_band s, rfl⟩)
  obtain ⟨f₁, hf1_cont, hf1_bdry, hf1_avoid_all, hf1_shell⟩ :=
    s24c_06c1_resmooth_miss_curve P.continuous_r hc hL hcL hη_lip
      (hK_cl.union (v0AllCapBdy_isClosed Qv)) hKc_cpt hcurve_sm hρ'0 hρ'1
      (hΦ_sm.mono (hth'_sub.trans hcth_sub)) (hΦ_inj.mono (hth'_sub.trans hcth_sub))
      (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
      (hΦ_disj.mono_left (Set.image_mono (hth'_sub.trans hcth_sub))) hΦ'_disj_C
      (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
      hf_cont hf_bdry hf_avoid hf_shell
  have hf1_miss_mid : ∀ p ∈ parabLens2D, ∀ t : ℝ, |t| ≤ 1 + (7 / 4 : ℝ) * ε →
      f₁ p ≠ G (torusThickMap θ_w.1 θ_w.1 (WithLp.toLp 2 ![t, 0])) := by
    intro p hp t ht hEq
    set Rc := 1 + (7 / 4 : ℝ) * ε
    have hRc_pos : 0 < Rc := by dsimp only [Rc]; linarith
    have hdiv_le : |t / Rc| ≤ 1 := by
      rw [abs_div, abs_of_pos hRc_pos, div_le_one hRc_pos]; exact ht
    let s : Euc 1 := WithLp.toLp 2 ![Real.arcsin (t / Rc)]
    have hs_mem : s ∈ K_c := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖s‖ ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [s, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
        have hab : |Real.arcsin (t / Rc)| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
        rw [← sq_abs (Real.arcsin (t / Rc))]
        nlinarith [abs_nonneg (Real.arcsin (t / Rc)), Real.pi_pos]
      nlinarith [norm_nonneg s, Real.pi_pos]
    have hv_eq : v_mid s = WithLp.toLp 2 ![t, 0] := by
      ext i; fin_cases i
      · change Rc * Real.sin (Real.arcsin (t / Rc)) = t
        rw [Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2, mul_div_cancel₀ _ hRc_pos.ne']
      · rfl
    exact Set.disjoint_left.mp hf1_avoid_all ⟨p, hp, rfl⟩
      (Or.inr ⟨s, hs_mem, by dsimp only [curve_mid]; rw [hv_eq, ← hEq]⟩)
  have hBdry_miss_cor : ∀ p ∈ parabLensBdry2D,
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ G '' K_cor := fun p hp hmem =>
    Set.disjoint_left.mp hKband_disj (Set.image_mono hKcor_sub_band hmem)
      (Or.inr ⟨_, hth'_sub (Metric.self_subset_thickening hρ'0 _ ⟨by simp, by simp, hp.1, hp.2⟩), rfl⟩)
  have hExt_eq_2ε : ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 → ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ UG ∧
      G (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α_par ρ (torusThickMap θ.1 φ.1 v)) :=
    fun θ φ v hQ hv => hExt_eq θ φ v hQ (by linarith)
  -- Step 2:
  obtain ⟨α_c, f₂, hαc0, h2αc_lt, hf2_cont, hf2_bdry, hf2_avoid, hf2_shell, hf2_clear_box⟩ :=
    s24c_06c1_step2_box_clear Qv hLift hCorner_pw S1 k j m sgn α_par ρ hα0 hα200 hρ0 hρ8
      hα₀0 hα₀lt (by linarith) hα₂lt hval0' hε0 hε32
      (hKcor_sub_band.trans hKband_UG) (hKband_inj.mono hKcor_sub_band)
      (fun y hy => hKband_shell y (Set.image_mono hKcor_sub_band hy))
      (hKband_disj.mono (Set.image_mono hKcor_sub_band) Set.subset_union_left)
      hBdry_miss_cor hExt_eq_2ε hQ_gt hf1_cont hf1_bdry
      (hf1_avoid_all.mono_right Set.subset_union_left) hf1_shell θ_w rfl hf1_miss_mid
  -- Step 3:
  obtain ⟨f₃, hf3_cont, hf3_bdry, hf3_avoid, hf3_shell, hf3_clear_cor⟩ :=
    s24c_06c1_step3_corner_expand Qv hLift hCorner_pw S1 k j m sgn α_par ρ hα0 hα200 hρ0 hρ8
      hαc0 (by linarith) hα₂lt hval2 hε0 hε32
      (hKcor_sub_band.trans hKband_UG) (hKband_inj.mono hKcor_sub_band)
      (fun y hy => hKband_shell y (Set.image_mono hKcor_sub_band hy))
      (hKband_disj.mono (Set.image_mono hKcor_sub_band) Set.subset_union_left)
      hBdry_miss_cor hExt_eq_2ε hQ_gt hf2_cont hf2_bdry hf2_avoid hf2_shell hf2_clear_box
  refine ⟨α₀, α₀', α₁, α_s, α₂, ε, hα₀0, hα₀lt, hα₀'lt, hα₁lt, hαslt, hα₂lt,
    hval0, hval0', hval1, hvals, hval2, hε0, hε32,
    ⟨hKband_UG, hKband_inj, hKband_shell, hKband_disj⟩, ?_, hExt_eq_2ε,
    f₃, hf3_cont, hf3_bdry, hf3_avoid, hf3_shell, hf3_clear_cor⟩
  intro θ φ hθ hφ hq v hv
  by_cases hQ : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2
  · exact hin (θ, φ) v hq hQ (by linarith)
  · push Not at hQ
    obtain ⟨hdom, heq⟩ := hExt_eq θ φ v hQ (by linarith)
    refine ⟨hdom, fun hb => ?_⟩
    rw [s24c_v0AllCapBdy_eq_union, heq] at hb
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    rcases hb with hA_hit | hB_hit
    · change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ s24cKbA Qv at hA_hit
      obtain ⟨s, hsb, hφs, _⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        θ φ (hv54 0) (hv54 1)).mp hA_hit
      have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
      exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hφ hs hφs
    · change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv at hB_hit
      obtain ⟨s, hsb, hθs, _⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        θ φ (hv54 0) (hv54 1)).mp hB_hit
      have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
      exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hθ hs hθs

end CornerSteps

#print axioms s24c_06c1_resmooth_miss_curve
#print axioms s24c_06c1_parTorus_clear_corner_capBdy_free

end Poincare4DModern.Core
