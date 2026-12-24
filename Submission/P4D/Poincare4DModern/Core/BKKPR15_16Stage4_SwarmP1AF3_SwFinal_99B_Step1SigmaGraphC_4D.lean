/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphC1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3c: Cap Core Lift & Strictly Negative `r`-Derivative (`SwFinal_99B_Step1SigmaGraphC_4D`)
Zero-`SwFinal_99B`-dependency geometric lift `s1sg_cap_extMap_coreLift_and_neg_rDeriv` for both A and B
partner branches (`∂(H 2)/∂r < 0` via bijectivity of `fderiv ℝ H`). -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphGeomC

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Core lift `h_core : Euc 2 → Euc4` of `(G.C (y p)).disc.extMap` into `Φ₀ p` with
`h_core ![s₁, 1] = ![s₁, c₁, 1, 0]` and strictly negative `r`-derivative on `|s₁| ≤ 23/128`. -/
theorem s1sg_cap_extMap_coreLift_and_neg_rDeriv
    {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (c_tot : S2BPuncIdx Sel → ℝ) (Φ₀ : S2BPuncIdx Sel → Euc4 → M)
    (hΦ_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ₀ p) swFinalGroupA4Usub)
    (hΦ_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ p z) ∘ Φ₀ p) z))
    (hΦ_inj : ∀ p, Set.InjOn (Φ₀ p) swFinalGroupA4Usub)
    (hΦ_mod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ₀ p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hΦ_eval : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ₀ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ₀ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))))
    (p : S2BPuncIdx Sel) :
    let y := (Sel.partner p.1 p.2).1
    let c₁ := swFinalGroupA4CenterZ1 Sel p
    ∃ (δ_r : ℝ) (h_core : Euc 2 → Euc4),
      0 < δ_r ∧ δ_r ≤ 1 / 4 ∧
      ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r} ∧
      (∀ s₁ r : ℝ, |s₁| ≤ 23 / 128 → |r - 1| < δ_r →
        h_core (WithLp.toLp 2 ![s₁, r]) ∈ swFinalGroupA4Usub ∧
        Φ₀ p (h_core (WithLp.toLp 2 ![s₁, r])) =
          (G.C y).disc.extMap (euc2ProdToEuc4 (r • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0), 0))) ∧
      (∀ s₁ : ℝ, |s₁| < 3 / 16 → h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, c₁, 1, 0]) ∧
      (∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → 0 < -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)) := by
  classical
  intro y c₁
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hImg_open : IsOpen (Φ₀ p '' swFinalGroupA4Usub) :=
    r2b_open_image_of_local_diffeo hU_open hU_open subset_rfl (hΦ_cd p) (hΦ_bij p)
  let P_cap (q : Euc4) : Euc4 :=
    euc2ProdToEuc4 (q 1 • rotAngle2D (lam p * q 0) (rotAngle2D (t_p p) torusBaseE0), WithLp.toLp 2 ![q 2, q 3])
  have hP_cd : ContDiff ℝ ∞ P_cap := (s1sg_Pcap_smooth_and_bij (t_p := t_p p) (hlam p).1 0).1
  let F_cap (q : Euc4) : M := (G.C y).disc.extMap (P_cap q)
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap :=
    (G.C y).disc.contMDiff_extMap.comp hP_cd.contMDiff
  let α_w : ℝ := if swFinalGroupA4IsB Sel p then 3 / 100 else 1 / 8
  let sgn_w : ℝ := if swFinalGroupA4IsB Sel p then -1 else 1
  have hBdy_eval (s₁ w₀ w₁ : ℝ) (hs : |s₁| ≤ 95 / 512) (hw0 : |w₀| ≤ 1 / 4) (hw1 : |w₁| ≤ 1 / 4) :
      let z_tgt : Euc4 := WithLp.toLp 2 ![s₁, c₁ + α_w * w₀, Real.cos ((1 / 8 : ℝ) * w₁), sgn_w * Real.sin ((1 / 8 : ℝ) * w₁)]
      z_tgt ∈ swFinalGroupA4Usub ∧ F_cap (WithLp.toLp 2 ![s₁, 1, w₀, w₁]) = Φ₀ p z_tgt := by
    intro z_tgt
    have hc1_bd : |c₁| ≤ 57 / 200 := by dsimp only [c₁]; unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
    have hα_bd : |α_w| ≤ 1 / 8 := by dsimp only [α_w]; split_ifs <;> norm_num
    have hcs_sq : (Real.cos ((1 / 8 : ℝ) * w₁)) ^ 2 + (sgn_w * Real.sin ((1 / 8 : ℝ) * w₁)) ^ 2 = 1 := by
      have hsgn : sgn_w ^ 2 = 1 := by dsimp only [sgn_w]; split_ifs <;> norm_num
      nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * w₁)]
    have hzt_u : z_tgt ∈ swFinalGroupA4Usub := by
      refine ⟨by change |s₁| < 3 / 16; linarith, ?_, ?_⟩
      · change |c₁ + α_w * w₀| < 11 / 16
        have h1 := abs_add_le c₁ (α_w * w₀); rw [abs_mul] at h1
        have h2 := mul_le_mul hα_bd hw0 (abs_nonneg _) (by norm_num); linarith
      · have hsq := s1sg_snd_norm_sq z_tgt
        have : ‖euc4SndCLM z_tgt‖ ^ 2 = 1 := by simpa [z_tgt] using hsq.trans hcs_sq
        nlinarith [norm_nonneg (euc4SndCLM z_tgt)]
    refine ⟨hzt_u, ?_⟩
    let u_s1 : Euc 2 := rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)
    have hu_n : ‖u_s1‖ = 1 := by dsimp only [u_s1]; rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
    let w_v : Euc 2 := WithLp.toLp 2 ![w₀, w₁]
    have hw_le1 : ‖w_v‖ ≤ 1 := by
      have hsq : ‖w_v‖ ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w_v, Real.norm_eq_abs, sq_abs]
      have h0s : w₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
      have h1s : w₁ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
      nlinarith [norm_nonneg w_v]
    let qa : attachingRegion := ⟨(⟨u_s1, mem_closedBall_zero_iff.mpr hu_n.le⟩, ⟨w_v, mem_closedBall_zero_iff.mpr hw_le1⟩),
      mem_sphere_zero_iff_norm.mpr hu_n⟩
    have hF_bdy : F_cap (WithLp.toLp 2 ![s₁, 1, w₀, w₁]) = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map qa := by
      have hP_eq : P_cap (WithLp.toLp 2 ![s₁, 1, w₀, w₁]) = handleToEuc4 qa.1 := by
        dsimp only [P_cap, handleToEuc4, qa, u_s1, w_v]; simp [one_smul]
      dsimp only [F_cap]; rw [hP_eq, (G.C y).disc.extMap_eq, (G.C y).disc.agrees_boundary qa]
    rw [hF_bdy]
    have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) y qa
    let u_cs : Euc 2 := WithLp.toLp 2 ![Real.cos ((1 / 8 : ℝ) * w₁), sgn_w * Real.sin ((1 / 8 : ℝ) * w₁)]
    have hucs_n : ‖u_cs‖ = 1 := by
      have hsq : ‖u_cs‖ ^ 2 = (Real.cos ((1 / 8 : ℝ) * w₁)) ^ 2 + (sgn_w * Real.sin ((1 / 8 : ℝ) * w₁)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u_cs, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [norm_nonneg u_cs, hcs_sq]
    have hzt_eq : z_tgt = euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, c₁ + α_w * w₀], (1 : ℝ) • u_cs) := by
      rw [one_smul]; ext k; fin_cases k <;> rfl
    rw [hzt_eq]
    cases hB : swFinalGroupA4IsB Sel p
    · rw [hEqB.1 hB, (hΦ_eval p s₁ (c₁ + α_w * w₀) 1 u_cs (by norm_num) hucs_n).1 hB]
      have hc0 : c₁ = 0 := by dsimp only [c₁]; unfold swFinalGroupA4CenterZ1; simp [hB]
      have hα0 : α_w = 1 / 8 := by dsimp only [α_w]; simp [hB]
      have hs0 : sgn_w = 1 := by dsimp only [sgn_w]; simp [hB]
      congr 1; unfold torusBasisAMap; simp only [sub_self, mul_zero, add_zero, one_smul]
      congr 1
      · change rotAngle2D ((1 / 8 : ℝ) * w₀) torusAntiE0 = _; rw [hc0, hα0, zero_add]
      · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, u_cs, hs0, qa, w_v]
    · rw [hEqB.2 hB, (hΦ_eval p s₁ (c₁ + α_w * w₀) 1 u_cs (by norm_num) hucs_n).2 hB]
      have hc0 : c₁ = 57 / 200 := by dsimp only [c₁]; unfold swFinalGroupA4CenterZ1; simp [hB]
      have hα0 : α_w = 3 / 100 := by dsimp only [α_w]; simp [hB]
      have hs0 : sgn_w = -1 := by dsimp only [sgn_w]; simp [hB]
      congr 1; unfold torusBasisBMap; simp only [sub_self, mul_zero, add_zero, one_smul]
      congr 1
      · congr 1; unfold swV3BGlue06ThetaAng; rw [hc0, hα0]; change (1 / 8 : ℝ) * w₀ = _; ring
      · ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, tgReflX2D, u_cs, hs0, qa, w_v]
  let K_arc : Set Euc4 := (fun s : ℝ => (WithLp.toLp 2 ![s, 1, 0, 0] : Euc4)) '' Icc (-(95 / 512 : ℝ)) (95 / 512)
  have hKarc_cpt : IsCompact K_arc := isCompact_Icc.image ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const))
  have hKarc_sub : K_arc ⊆ F_cap ⁻¹' (Φ₀ p '' swFinalGroupA4Usub) := by
    rintro _ ⟨s, hs, rfl⟩
    have hb := hBdy_eval s 0 0 (abs_le.mpr hs) (by norm_num) (by norm_num)
    exact ⟨_, hb.1, hb.2.symm⟩
  obtain ⟨δ_raw, hδraw0, hδraw_sub⟩ := hKarc_cpt.exists_thickening_subset_open (hImg_open.preimage hF_cd.continuous) hKarc_sub
  let δ_r : ℝ := min (1 / 4) (δ_raw / 4)
  have hδr0 : 0 < δ_r := lt_min (by norm_num) (by positivity)
  let V_4 : Set Euc4 := {q : Euc4 | |q 0| < 95 / 512 ∧ |q 1 - 1| < δ_r ∧ |q 2| < δ_r ∧ |q 3| < δ_r}
  have hV4_open : IsOpen V_4 :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hV4_maps : MapsTo F_cap V_4 (Φ₀ p '' swFinalGroupA4Usub) := fun q hq => by
    apply hδraw_sub; rw [Metric.mem_thickening_iff]
    refine ⟨WithLp.toLp 2 ![q 0, 1, 0, 0], ⟨q 0, abs_le.mp hq.1.le, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖q - WithLp.toLp 2 ![q 0, 1, 0, 0]‖ ^ 2 = (q 1 - 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h1 : (q 1 - 1) ^ 2 < δ_r ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hq.2.1 (abs_nonneg _) (by decide)
    have h2 : (q 2) ^ 2 < δ_r ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hq.2.2.1 (abs_nonneg _) (by decide)
    have h3 : (q 3) ^ 2 < δ_r ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hq.2.2.2 (abs_nonneg _) (by decide)
    have hle : δ_r ≤ δ_raw / 4 := min_le_right _ _
    nlinarith [norm_nonneg (q - WithLp.toLp 2 ![q 0, 1, 0, 0]), hδr0, hδraw0]
  obtain ⟨hLeft, hRight, hH_cd, hH_bij⟩ := s1sg_pullback_local_diffeo hU_open hV4_open (hΦ_cd p) (hΦ_bij p) (hΦ_inj p)
    hF_cd.contMDiffOn hV4_maps
  let H : Euc4 → Euc4 := (fun m => if h : m ∈ Φ₀ p '' swFinalGroupA4Usub then h.choose else 0) ∘ F_cap
  let base4 (q : Euc 2) : Euc4 := WithLp.toLp 2 ![q 0, c₁, 1, 0]
  let h_core : Euc 2 → Euc4 := fun q =>
    base4 q + swBBPushPlateau1D (23 / 128) (47 / 256) (q 0) • (H (WithLp.toLp 2 ![q 0, q 1, 0, 0]) - base4 q)
  have hH_bdy (s₁ w₀ w₁ : ℝ) (hs : |s₁| < 95 / 512) (hw0 : |w₀| < δ_r) (hw1 : |w₁| < δ_r) :
      H (WithLp.toLp 2 ![s₁, 1, w₀, w₁]) =
        WithLp.toLp 2 ![s₁, c₁ + α_w * w₀, Real.cos ((1 / 8 : ℝ) * w₁), sgn_w * Real.sin ((1 / 8 : ℝ) * w₁)] := by
    have hb := hBdy_eval s₁ w₀ w₁ hs.le (hw0.le.trans (min_le_left _ _)) (hw1.le.trans (min_le_left _ _))
    dsimp only [H]; rw [Function.comp_apply, hb.2]; exact hLeft _ hb.1
  have hcore_eq_H (s₁ r : ℝ) (hs : |s₁| ≤ 23 / 128) :
      h_core (WithLp.toLp 2 ![s₁, r]) = H (WithLp.toLp 2 ![s₁, r, 0, 0]) := by
    dsimp only [h_core]
    have h1 : swBBPushPlateau1D (23 / 128) (47 / 256) ((WithLp.toLp 2 ![s₁, r] : Euc 2) 0) = 1 :=
      swBBPushPlateau1D_one_of_le (a := 23 / 128) (b := 47 / 256) (by norm_num) (by norm_num) hs
    rw [h1, one_smul, add_sub_cancel]; rfl
  have hcore_bdy (s₁ : ℝ) (hs : |s₁| < 3 / 16) : h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, c₁, 1, 0] := by
    by_cases h95 : |s₁| < 95 / 512
    · have hH1 : H (WithLp.toLp 2 ![s₁, 1, 0, 0]) = WithLp.toLp 2 ![s₁, c₁, 1, 0] := by
        rw [hH_bdy s₁ 0 0 h95 (by simp [hδr0]) (by simp [hδr0])]; ext k; fin_cases k <;> simp
      dsimp only [h_core, base4]
      have : (WithLp.toLp 2 ![(WithLp.toLp 2 ![s₁, 1] : Euc 2) 0, (WithLp.toLp 2 ![s₁, 1] : Euc 2) 1, 0, 0] : Euc4) =
          WithLp.toLp 2 ![s₁, 1, 0, 0] := by ext k; fin_cases k <;> rfl
      rw [this, hH1]; change WithLp.toLp 2 ![s₁, c₁, 1, 0] + _ • (WithLp.toLp 2 ![s₁, c₁, 1, 0] - WithLp.toLp 2 ![s₁, c₁, 1, 0]) = _
      rw [sub_self, smul_zero, add_zero]
    · push Not at h95
      dsimp only [h_core, base4]
      have h0 : swBBPushPlateau1D (23 / 128) (47 / 256) ((WithLp.toLp 2 ![s₁, 1] : Euc 2) 0) = 0 :=
        swBBPushPlateau1D_zero_of_ge (a := 23 / 128) (b := 47 / 256) (by norm_num) (by norm_num) (by change 47 / 256 ≤ |s₁|; linarith)
      rw [h0, zero_smul, add_zero]; rfl
  have hcore_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r} := by
    have hbase_cd : ContDiff ℝ ∞ base4 :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        exact contDiff_const; exact contDiff_const; exact contDiff_const)
    have hη_cd : ContDiff ℝ ∞ (fun q : Euc 2 => swBBPushPlateau1D (23 / 128) (47 / 256) (q 0)) :=
      (swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hemb : ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 0, q 1, 0, 0] : Euc4)) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const; exact contDiff_const)
    intro q hq; apply ContDiffAt.contDiffWithinAt
    by_cases h95 : |q 0| < 95 / 512
    · have hqV : WithLp.toLp 2 ![q 0, q 1, 0, 0] ∈ V_4 := ⟨h95, hq.2, by simp [hδr0], by simp [hδr0]⟩
      have hH_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => H (WithLp.toLp 2 ![x 0, x 1, 0, 0])) q :=
        (hH_cd.contDiffAt (hV4_open.mem_nhds hqV)).comp q hemb.contDiffAt
      exact hbase_cd.contDiffAt.add (hη_cd.contDiffAt.smul (hH_at.sub hbase_cd.contDiffAt))
    · push Not at h95
      have hloc : h_core =ᶠ[nhds q] base4 := by
        filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).mem_nhds
          (by linarith : (47 / 256 : ℝ) < |q 0|)] with x hx
        dsimp only [h_core]
        rw [swBBPushPlateau1D_zero_of_ge (a := 23 / 128) (b := 47 / 256) (by norm_num) (by norm_num) (show (47 / 256 : ℝ) ≤ |x 0| from hx.le),
          zero_smul, add_zero]
      exact hbase_cd.contDiffAt.congr_of_eventuallyEq hloc
  refine ⟨δ_r, h_core, hδr0, min_le_left _ _, hcore_cd,
    fun s₁ r hs hr => by
      rw [hcore_eq_H s₁ r hs]
      exact hRight (WithLp.toLp 2 ![s₁, r, 0, 0]) ⟨by change |s₁| < 95 / 512; linarith, hr, by simp [hδr0], by simp [hδr0]⟩,
    hcore_bdy, ?_⟩
  intro s₁ hs₁
  let q₀ : Euc4 := WithLp.toLp 2 ![s₁, 1, 0, 0]
  have hq₀V : q₀ ∈ V_4 := ⟨by change |s₁| < 95 / 512; linarith, by change |(1 : ℝ) - 1| < δ_r; simp [hδr0],
    by change |(0 : ℝ)| < δ_r; simp [hδr0], by change |(0 : ℝ)| < δ_r; simp [hδr0]⟩
  have hP_bij : Function.Bijective (fderiv ℝ P_cap q₀) := (s1sg_Pcap_smooth_and_bij (t_p := t_p p) (hlam p).1 s₁).2
  have hF_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap q₀) ∘ F_cap) q₀) := by
    let u0 : Euc 2 := rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)
    have hu0n : ‖u0‖ = 1 := by dsimp only [u0]; rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
    let p_h : StandardHandle := (⟨u0, mem_closedBall_zero_iff.mpr hu0n.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hPq : P_cap q₀ = handleToEuc4 p_h := by dsimp only [P_cap, q₀, handleToEuc4, p_h, u0]; simp [one_smul]; rfl
    have he_cd : ContDiffAt ℝ ∞ (chartAt Euc4 ((G.C y).disc.extMap (P_cap q₀)) ∘ (G.C y).disc.extMap) (P_cap q₀) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _ (G.C y).disc.contMDiff_extMap.contMDiffAt)
    have hchain := ((he_cd.differentiableAt (by simp)).hasFDerivAt.comp q₀ (hP_cd.differentiable (by simp) q₀).hasFDerivAt).fderiv
    have hEq : chartAt Euc4 (F_cap q₀) ∘ F_cap = (chartAt Euc4 ((G.C y).disc.extMap (P_cap q₀)) ∘ (G.C y).disc.extMap) ∘ P_cap := rfl
    rw [hEq, hchain]; exact (hPq ▸ (G.C y).bij_fderiv p_h).comp hP_bij
  have hDH_bij : Function.Bijective (fderiv ℝ H q₀) := hH_bij q₀ hq₀V hF_bij
  have hH_col (j : Fin 4) (v : Euc4) (hd : HasDerivAt (fun t : ℝ => H (q₀ + t • EuclideanSpace.single j (1 : ℝ))) v 0) :
      fderiv ℝ H q₀ (EuclideanSpace.single j (1 : ℝ)) = v := by
    have h1 : HasDerivAt (fun t : ℝ => q₀ + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add q₀
      convert h using 1
      · funext t; rfl
      · exact (one_smul ℝ (EuclideanSpace.single j (1 : ℝ))).symm
    have h2 : HasDerivAt (fun t : ℝ => H (q₀ + t • EuclideanSpace.single j (1 : ℝ)))
        ((fderiv ℝ H q₀) (EuclideanSpace.single j (1 : ℝ))) 0 := by
      have hH0 : HasFDerivAt H (fderiv ℝ H q₀) (q₀ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        have hHd : DifferentiableAt ℝ H q₀ := (hH_cd.differentiableOn (by simp)).differentiableAt (hV4_open.mem_nhds hq₀V)
        simpa using hHd.hasFDerivAt
      exact hH0.comp_hasDerivAt 0 h1
    exact h2.unique hd
  have hDH0 : fderiv ℝ H q₀ (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
    apply hH_col 0
    have hloc : (fun t : ℝ => H (q₀ + t • EuclideanSpace.single 0 (1 : ℝ))) =ᶠ[nhds 0]
        fun t => WithLp.toLp 2 ![s₁ + t, c₁, 1, 0] := by
      filter_upwards [(isOpen_lt (continuous_const.add continuous_id).abs continuous_const).mem_nhds
        (by simpa using hs₁.trans_lt (by norm_num) : |s₁ + 0| < 95 / 512)] with t ht
      have hq : q₀ + t • EuclideanSpace.single 0 (1 : ℝ) = WithLp.toLp 2 ![s₁ + t, 1, 0, 0] := by
        ext i; fin_cases i <;> simp [q₀, EuclideanSpace.single]
      rw [hq, hH_bdy (s₁ + t) 0 0 ht (by simp [hδr0]) (by simp [hδr0])]; ext k; fin_cases k <;> simp
    have hd : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 ![s₁ + t, c₁, 1, 0] : Euc4)) (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      have hE : (fun t : ℝ => (WithLp.toLp 2 ![s₁ + t, c₁, 1, 0] : Euc4)) =
          fun t => WithLp.toLp 2 ![s₁, c₁, 1, 0] + t • EuclideanSpace.single 0 (1 : ℝ) := by
        funext t; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hE]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (WithLp.toLp 2 ![s₁, c₁, 1, 0] : Euc4)
    exact hd.congr_of_eventuallyEq hloc
  have hDH2 : fderiv ℝ H q₀ (EuclideanSpace.single 2 (1 : ℝ)) = α_w • EuclideanSpace.single 1 (1 : ℝ) := by
    apply hH_col 2
    have hloc : (fun t : ℝ => H (q₀ + t • EuclideanSpace.single 2 (1 : ℝ))) =ᶠ[nhds 0]
        fun t => WithLp.toLp 2 ![s₁, c₁ + α_w * t, 1, 0] := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hδr0] : |(0 : ℝ)| < δ_r)] with t ht
      have hq : q₀ + t • EuclideanSpace.single 2 (1 : ℝ) = WithLp.toLp 2 ![s₁, 1, t, 0] := by
        ext i; fin_cases i <;> simp [q₀, EuclideanSpace.single]
      rw [hq, hH_bdy s₁ t 0 (hs₁.trans_lt (by norm_num)) ht (by simp [hδr0])]; ext k; fin_cases k <;> simp
    have hd : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 ![s₁, c₁ + α_w * t, 1, 0] : Euc4)) (α_w • EuclideanSpace.single 1 (1 : ℝ)) 0 := by
      have hE : (fun t : ℝ => (WithLp.toLp 2 ![s₁, c₁ + α_w * t, 1, 0] : Euc4)) =
          fun t => WithLp.toLp 2 ![s₁, c₁, 1, 0] + (α_w * t) • EuclideanSpace.single 1 (1 : ℝ) := by
        funext t; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hE]; simpa using (((hasDerivAt_id (0 : ℝ)).const_mul α_w).smul_const _).const_add (WithLp.toLp 2 ![s₁, c₁, 1, 0] : Euc4)
    exact hd.congr_of_eventuallyEq hloc
  have hDH3 : fderiv ℝ H q₀ (EuclideanSpace.single 3 (1 : ℝ)) = (sgn_w / 8) • EuclideanSpace.single 3 (1 : ℝ) := by
    apply hH_col 3
    have hloc : (fun t : ℝ => H (q₀ + t • EuclideanSpace.single 3 (1 : ℝ))) =ᶠ[nhds 0]
        fun t => WithLp.toLp 2 ![s₁, c₁, Real.cos ((1 / 8 : ℝ) * t), sgn_w * Real.sin ((1 / 8 : ℝ) * t)] := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hδr0] : |(0 : ℝ)| < δ_r)] with t ht
      have hq : q₀ + t • EuclideanSpace.single 3 (1 : ℝ) = WithLp.toLp 2 ![s₁, 1, 0, t] := by
        ext i; fin_cases i <;> simp [q₀, EuclideanSpace.single]
      rw [hq, hH_bdy s₁ 0 t (hs₁.trans_lt (by norm_num)) (by simp [hδr0]) ht]; ext k; fin_cases k <;> simp
    have hd : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 ![s₁, c₁, Real.cos ((1 / 8 : ℝ) * t), sgn_w * Real.sin ((1 / 8 : ℝ) * t)] : Euc4))
        ((sgn_w / 8) • EuclideanSpace.single 3 (1 : ℝ)) 0 := by
      have hcoords : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => (![s₁, c₁, Real.cos ((1 / 8 : ℝ) * t), sgn_w * Real.sin ((1 / 8 : ℝ) * t)] : Fin 4 → ℝ) k)
          (((sgn_w / 8) • EuclideanSpace.single 3 (1 : ℝ)) k) 0 := by
        intro k; fin_cases k
        · simpa [EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) s₁
        · simpa [EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) c₁
        · have h := (Real.hasDerivAt_cos ((1 / 8 : ℝ) * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 8 : ℝ))
          convert h using 1
          · funext t; rfl
          · simp [EuclideanSpace.single]
        · have h := ((Real.hasDerivAt_sin ((1 / 8 : ℝ) * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 8 : ℝ))).const_mul sgn_w
          convert h using 1
          · funext t; rfl
          · simp [EuclideanSpace.single]; ring
      have hE := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr hcoords)
      convert hE using 1
      · funext t; rfl
      · rfl
    exact hd.congr_of_eventuallyEq hloc
  have hDH1_2_eq : deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1 =
      (fderiv ℝ H q₀ (EuclideanSpace.single 1 (1 : ℝ))) 2 := by
    have hfun : (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) = fun r : ℝ => H (WithLp.toLp 2 ![s₁, r, 0, 0]) 2 := by
      funext r; rw [hcore_eq_H s₁ r hs₁]
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ => (WithLp.toLp 2 ![s₁, r, 0, 0] : Euc4)) (EuclideanSpace.single 1 (1 : ℝ)) 1 := by
      have hE : (fun r : ℝ => (WithLp.toLp 2 ![s₁, r, 0, 0] : Euc4)) =
          fun r => WithLp.toLp 2 ![s₁, 0, 0, 0] + r • EuclideanSpace.single 1 (1 : ℝ) := by
        funext r; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hE]; simpa using ((hasDerivAt_id (1 : ℝ)).smul_const _).const_add (WithLp.toLp 2 ![s₁, 0, 0, 0] : Euc4)
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp _
      ((hH_cd.differentiableOn (by simp)).differentiableAt (hV4_open.mem_nhds hq₀V)).hasFDerivAt).comp_hasDerivAt 1 h1
    exact h2.deriv
  have hne0 : (fderiv ℝ H q₀ (EuclideanSpace.single 1 (1 : ℝ))) 2 ≠ 0 := by
    intro hzero
    obtain ⟨v, hv⟩ := hDH_bij.2 (EuclideanSpace.single 2 (1 : ℝ))
    have hdecomp : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
        v 2 • EuclideanSpace.single 2 (1 : ℝ) + v 3 • EuclideanSpace.single 3 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hDH0, hDH2, hDH3] at hv
    have h2 := congrArg (fun z : Euc4 => z 2) hv
    simp [EuclideanSpace.single, hzero] at h2
  have hle0 : deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1 ≤ 0 := by
    let φ (r : ℝ) : ℝ := (h_core (WithLp.toLp 2 ![s₁, r]) 2) ^ 2 + (h_core (WithLp.toLp 2 ![s₁, r]) 3) ^ 2
    have hd_k (k : Fin 4) : HasDerivAt (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) k)
        (deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) k) 1) 1 :=
      ((s1sg_core_r_hasDeriv hcore_cd k (hs₁.trans_lt (by norm_num)) (by simpa)).differentiableAt).hasDerivAt
    have hd_φ : HasDerivAt φ (2 * deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1) 1 := by
      have h2 := (hd_k 2).pow 2; have h3 := (hd_k 3).pow 2
      have hb2 : h_core (WithLp.toLp 2 ![s₁, 1]) 2 = 1 := by rw [hcore_bdy s₁ (hs₁.trans_lt (by norm_num))]; rfl
      have hb3 : h_core (WithLp.toLp 2 ![s₁, 1]) 3 = 0 := by rw [hcore_bdy s₁ (hs₁.trans_lt (by norm_num))]; rfl
      convert h2.add h3 using 1; rw [hb2, hb3]; ring
    have hφ1 : φ 1 = 1 := by dsimp only [φ]; rw [hcore_bdy s₁ (hs₁.trans_lt (by norm_num))]; norm_num
    have hφ_gt (r : ℝ) (hr1 : 1 - δ_r < r) (hr2 : r < 1) : 1 < φ r := by
      have hhr : |r - 1| < δ_r := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hR := hRight (WithLp.toLp 2 ![s₁, r, 0, 0]) ⟨hs₁.trans_lt (by norm_num), hhr, by simp [hδr0], by simp [hδr0]⟩
      have hr_nn : 0 ≤ r := by have : δ_r ≤ 1 / 4 := min_le_left _ _; linarith
      let u_r : Euc 2 := r • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)
      have hur_n : ‖u_r‖ = r := by
        dsimp only [u_r]; rw [norm_smul, Real.norm_of_nonneg hr_nn, norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      have hopen : u_r ∈ OpenD2 := by rw [OpenD2, Metric.mem_ball, dist_zero_right, hur_n]; exact hr2
      have hnotZ := G.open_disj y ⟨u_r, mem_closedBall_zero_iff.mpr (by linarith)⟩ hopen
      have hnotT : (G.C y).disc.core ⟨u_r, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := fun hT => by
        apply hnotZ; left; left; refine Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).1, ?_⟩
        rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, hT⟩)
      have hR' : H (WithLp.toLp 2 ![s₁, r, 0, 0]) ∈ swFinalGroupA4Usub ∧
          Φ₀ p (H (WithLp.toLp 2 ![s₁, r, 0, 0])) = F_cap (WithLp.toLp 2 ![s₁, r, 0, 0]) := hR
      have hcore_eq : (G.C y).disc.core ⟨u_r, mem_closedBall_zero_iff.mpr (by linarith)⟩ = Φ₀ p (h_core (WithLp.toLp 2 ![s₁, r])) := by
        rw [hcore_eq_H s₁ r hs₁, hR'.2]
        exact ((G.C y).disc.extMap_eq (⟨u_r, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rw [hcore_eq, hcore_eq_H s₁ r hs₁, hΦ_mod p _ hR'.1] at hnotT
      have hgt1 : 1 < ‖euc4SndCLM (h_core (WithLp.toLp 2 ![s₁, r]))‖ := by rw [hcore_eq_H s₁ r hs₁]; exact not_le.mp hnotT
      have hsq := s1sg_snd_norm_sq (h_core (WithLp.toLp 2 ![s₁, r]))
      dsimp only [φ]; nlinarith [norm_nonneg (euc4SndCLM (h_core (WithLp.toLp 2 ![s₁, r])))]
    by_contra hpos; push Not at hpos
    have hgt : 0 < 2 * deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1 := by linarith
    have htend := hd_φ.tendsto_slope_zero_left
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Iio 0), (t⁻¹ : ℝ) • (φ (1 + t) - φ 1) ≤ 0 := by
      filter_upwards [inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith : -δ_r < 0) (by norm_num : (0 : ℝ) < 1))] with t ⟨ht_neg, ht_lo, _⟩
      have htn : t < 0 := Set.mem_Iio.mp ht_neg
      have h1 : 1 < φ (1 + t) := hφ_gt (1 + t) (by linarith) (by linarith)
      rw [hφ1, smul_eq_mul]; exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr htn.le) (by linarith)
    linarith [le_of_tendsto htend hev]
  rw [hDH1_2_eq] at hle0 ⊢
  exact lt_of_le_of_ne (neg_nonneg.mpr hle0) (neg_ne_zero.mpr hne0).symm

end SigmaGraphGeomC

#print axioms Poincare4DModern.Core.s1sg_cap_extMap_coreLift_and_neg_rDeriv

end Poincare4DModern.Core
