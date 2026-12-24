/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B3: 4-Region B-Partner Wall Clearance & Squeezed Unified Docks (`SwFinal_GroupA0B3`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B3_FourRegionParBDocks4D`)

Exports `swFinalGroupA0B_goodTheta_of_ge_three_eighths`, `swFinalGroupA0B_parB_4region_wallClear`,
and `swFinalGroupA0B_unified_AB_docks_4region`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section FourRegionWallClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Extended flank clearance for B-partner `swV3BGlue06ThetaAng` across ALL `3/8 ≤ |s| < 11/16`. -/
lemma swFinalGroupA0B_goodTheta_of_ge_three_eighths {s : ℝ} (hlo : 3 / 8 ≤ |s|) (hhi : |s| < 11 / 16) :
    (⟨rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉
      s31cParTorusBadThetaCl := by
  have hpi3 := Real.pi_gt_three; have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  by_cases hs0 : 0 ≤ s
  · rw [abs_of_nonneg hs0] at hlo hhi
    have hpt : (⟨rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) =
        ⟨rotAngle2D (swV3BGlue06ThetaAng s - Real.pi) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ :=
      Subtype.ext (by ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_sub_pi, Real.sin_sub_pi])
    rw [hpt]; exact swP1Wire02_goodTheta_of_mem_Icc (by unfold swV3BGlue06ThetaAng; linarith) (by unfold swV3BGlue06ThetaAng; linarith)
  · push Not at hs0; rw [abs_of_neg hs0] at hlo hhi
    have hpt : (⟨rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) =
        ⟨rotAngle2D (swV3BGlue06ThetaAng s + Real.pi) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ :=
      Subtype.ext (by ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add_pi, Real.sin_add_pi])
    rw [hpt]; exact swP1Wire02_goodTheta_of_mem_Icc (by unfold swV3BGlue06ThetaAng; linarith) (by unfold swV3BGlue06ThetaAng; linarith)

/-- **4-Region B-Partner Wall Clearance (`swFinalGroupA0B_parB_4region_wallClear`)**:
Any B-partner torus-dock point `w ∈ swFinalGroupA4Usub` with `1 < ‖snd w‖`, `0 < c_new ≤ min ε₀ (1/16)`
and `3/8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1/2 ∨ |w 2| < |w 3|` strictly avoids `v6StepDKbB Qv`! -/
theorem swFinalGroupA0B_parB_4region_wallClear
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {ε₀ c_new t_p lam : ℝ}
    (hNec : ∀ (θ φ : BoundaryS1) (v : Euc 2), (θ, φ) ∈ torusPunctured2D → ‖v‖ ≤ 1 + 2 * ε₀ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
        θ ∈ s31cParTorusBadThetaCl ∧
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
        v 0 = s31cParTorusStripG (v 1))
    (hc0 : 0 < c_new) (hc16 : c_new ≤ 1 / 16) (hcε : c_new ≤ ε₀)
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p - lam / 4) (htp_hi : t_p + lam / 4 ≤ -(3 / 4))
    (hlam0 : 0 < lam) (_hlam4 : lam ≤ 1 / 4)
    {w : Euc4} (hw : w ∈ swFinalGroupA4Usub) (hgt1 : 1 < ‖euc4SndCLM w‖)
    (h4 : 3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) :
    let r_v := ‖euc4SndCLM w‖
    let u := r_v⁻¹ • euc4SndCLM w
    (S1.t k).torusMap j (torusThickMap
      (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
      (rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0))
      ((1 + c_new * (r_v - 1)) • tgReflX2D false u)) ∉ v6StepDKbB Qv := by
  intro r_v u hmem
  have hr_pos : 0 < r_v := by linarith
  have hu_n : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
  let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let φ : BoundaryS1 := ⟨rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
  let fac : ℝ := 1 + c_new * (r_v - 1)
  let v : Euc 2 := fac • tgReflX2D false u
  have hfac_gt1 : 1 < fac := by dsimp only [fac]; nlinarith
  have hfac_lt17 : fac < 17 / 16 := by dsimp only [fac]; nlinarith [hw.2.2]
  have hvn : ‖v‖ = fac := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by linarith), tgReflX2D_norm, hu_n, mul_one]
  have hφ_eq : φ.1 = rotAngle2D (t_p + lam * w 0) torusBaseE0 := by
    ext i; fin_cases i <;> simp [φ, rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  have hpunc : (θ, φ) ∈ torusPunctured2D := by
    have ha_lo : -(11 / 8 : ℝ) ≤ t_p + lam * w 0 := by
      have h0 := (abs_lt.mp hw.1).1; nlinarith
    have ha_hi : t_p + lam * w 0 ≤ -(5 / 8 : ℝ) := by
      have h0 := (abs_lt.mp hw.1).2; nlinarith
    have hsin_le : Real.sin (t_p + lam * w 0) ≤ -(1 / 2 : ℝ) := by
      have h1 : (5 / 8 : ℝ) - (5 / 8) ^ 3 / 6 < Real.sin (5 / 8) := Real.sin_gt_sub_cube (by norm_num)
      have h2 := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (show (5 / 8 : ℝ) ≤ -(t_p + lam * w 0) by linarith)
      rw [Real.sin_neg] at h2; linarith
    have h1 : (φ.1 - torusBaseE0) 1 = Real.sin (t_p + lam * w 0) := by rw [hφ_eq]; simp [rotAngle2D, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq (φ.1 - torusBaseE0)
    rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ((φ.1 - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  obtain ⟨hbad, _, hstrip⟩ := hNec θ φ v hpunc (by rw [hvn]; dsimp only [fac]; nlinarith [hw.2.2]) hmem
  have hv0_eq : v 0 = -(fac / r_v) * w 2 := by
    simp only [v, u, tgReflX2D, PiLp.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]; change fac * -(r_v⁻¹ * w 2) = _; ring
  have hv1_eq : v 1 = (fac / r_v) * w 3 := by
    simp only [v, u, tgReflX2D, PiLp.smul_apply, smul_eq_mul]; change fac * (r_v⁻¹ * w 3) = _; ring
  rcases h4 with h1 | h2 | h3 | h4
  · exact swFinalGroupA0B_goodTheta_of_ge_three_eighths h1 hw.2.1 hbad
  · have hv0_nn : 0 ≤ v 0 := by rw [hv0_eq]; nlinarith [div_pos (by linarith : 0 < fac) hr_pos]
    rw [s31cParTorusStripG_eq_neg_sqrt] at hstrip
    have hst0 : 0 ≤ Real.smoothTransition (4 * (v 1) ^ 2 - 1) := Real.smoothTransition.nonneg _
    have hst1 : Real.smoothTransition (4 * (v 1) ^ 2 - 1) ≤ 1 := Real.smoothTransition.le_one _
    have hrad_pos : 0 < 1 - (v 1) ^ 2 * (1 - Real.smoothTransition (4 * (v 1) ^ 2 - 1)) := by
      by_cases hy : 1 / 2 ≤ (v 1) ^ 2
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
      · push Not at hy; nlinarith [sq_nonneg (v 1)]
    have hsq_pos : 0 < Real.sqrt (1 - (v 1) ^ 2 * (1 - Real.smoothTransition (4 * (v 1) ^ 2 - 1))) :=
      Real.sqrt_pos.mpr hrad_pos
    linarith
  · have hfac_div : fac / r_v ≤ 1 := (div_le_one hr_pos).mpr (by dsimp only [fac]; nlinarith)
    have hv1_half : |v 1| ≤ 1 / 2 := by
      rw [hv1_eq, abs_mul, abs_of_pos (div_pos (by linarith : 0 < fac) hr_pos)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hfac_div).trans h3
    exact swV3BGlue06_stripG_ne_of_norm_gt_one (by rw [hvn]; exact hfac_gt1) hv1_half hstrip
  · have hr_sq : r_v ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := swMultiGlue05_snd_norm_sq w
    have hlt_sq : (w 2) ^ 2 < (w 3) ^ 2 := by
      rw [← sq_abs (w 2), ← sq_abs (w 3)]; nlinarith [abs_nonneg (w 2), abs_nonneg (w 3)]
    have hv1_sq : (1 / 2 : ℝ) < (v 1) ^ 2 := by
      rw [hv1_eq, mul_pow, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hr_pos 2)]
      have hfac2 : 1 < fac ^ 2 := by nlinarith
      nlinarith [hlt_sq, hr_sq, sq_nonneg (w 3)]
    have hstrip_neg1 : s31cParTorusStripG (v 1) = -1 := by
      rw [s31cParTorusStripG_eq_neg_sqrt, Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
    have hv0_sq : (v 0) ^ 2 < 1 := by
      rw [hv0_eq, neg_mul, neg_sq, mul_pow, div_pow, div_mul_eq_mul_div]
      have hnum : fac ^ 2 * (w 2) ^ 2 < r_v ^ 2 := by
        have hfac2 : fac ^ 2 < 2 := by nlinarith
        nlinarith [sq_nonneg (w 2)]
      exact (div_lt_one (pow_pos hr_pos 2)).mpr hnum
    rw [hstrip_neg1] at hstrip; rw [hstrip] at hv0_sq; norm_num at hv0_sq

/-- **Upgraded Unified A/B Regular Docks with Full 4-Region B-Partner Wall Clearance
(`swFinalGroupA0B_unified_AB_docks_4region`)**:
Radially squeezes `SwFinal_GroupA4.swFinalGroupA4_unified_AB_docks` so every B-partner dock has
`c_tot p ≤ ε₀` and satisfies the full 4-region `v6StepDKbB Qv` clearance (`3/8 ≤ |w 1| ∨ w 2 ≤ 0 ∨
|w 3| ≤ 1/2 ∨ |w 2| < |w 3|` on `1 < ‖snd w‖`) while preserving ALL `SwFinal_GroupA4` guarantees! -/
theorem swFinalGroupA0B_unified_AB_docks_4region
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (t_p lam : S2BPuncIdx Sel → ℝ)
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else
        -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (W_req : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆ W_req p) :
    ∃ (c_tot : S2BPuncIdx Sel → ℝ) (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M),
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
          ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (3 / 8 ≤ |z 1| ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) →
        Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩),
          by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
             rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) := by
  classical
  obtain ⟨c₀, Φ₀, U₀, hc₀, hcd₀, hbij₀, hinj₀, hW₀, hpw₀, hlf₀, hmod₀, _, hAwall₀, hform₀, hU₀, hmem₀⟩ :=
    swFinalGroupA4_unified_AB_docks hFull h04A t_p lam hlam htp hsep W_req hW_open hW_sub
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hεEx (p : S2BPuncIdx Sel) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2), (θ, φ) ∈ torusPunctured2D → ‖v‖ ≤ 1 + 2 * ε₀ →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
          θ ∈ s31cParTorusBadThetaCl ∧
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
          v 0 = s31cParTorusStripG (v 1) := by
    have hpar := (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
    change S1.isParTorus (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 at hpar
    cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      obtain ⟨ε₀, hε0, _, hNec⟩ := s31c_stage1_parTorus_hit_bB_necessity Qv hLift
        hFull.cornerChart_imgBall_pairwise_disjoint S1 h04A.hClear.1.1.2.2.1 h04A.hClear.1.2.1
        (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn α ρ hα hρ0 hρ hA hB hk
      exact ⟨ε₀, hε0, (hNec ε₀ hε0 le_rfl).2.2⟩
  choose ε₀ hε₀0 hNec using hεEx
  let s_fac (p : S2BPuncIdx Sel) : ℝ := min (1 / 2) (ε₀ p / c₀ p)
  have hs_pos (p : S2BPuncIdx Sel) : 0 < s_fac p := lt_min (by norm_num) (div_pos (hε₀0 p) (hc₀ p).1)
  have hs_lt1 (p : S2BPuncIdx Sel) : s_fac p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hSqEx (p : S2BPuncIdx Sel) := swAlphaBody07_radialSqueeze2D (hs_pos p) (hs_lt1 p)
  choose ρ_sh _ _ hρ_lin hρ_le1 hρ_lt2 using hSqEx
  let Ψ (p : S2BPuncIdx Sel) : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, (ρ_sh p).toEquiv (euc4SndCLM z))
  let Φ_sub (p : S2BPuncIdx Sel) : Euc4 → M := Φ₀ p ∘ Ψ p
  let c_tot (p : S2BPuncIdx Sel) : ℝ := c₀ p * s_fac p
  let U_entry (p : S2BPuncIdx Sel) : Set M := U₀ p ∩ Φ_sub p '' swFinalGroupA4Usub
  have hΨ_cd (p : S2BPuncIdx Sel) : ContDiff ℝ ∞ (Ψ p) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((ρ_sh p).contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨ_bij (p : S2BPuncIdx Sel) (z : Euc4) : Function.Bijective (fderiv ℝ (Ψ p) z) := by
    let Ψi : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (euc4FstCLM w, (ρ_sh p).toEquiv.symm (euc4SndCLM w))
    have hΨi_cd : ContDiff ℝ ∞ Ψi :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((ρ_sh p).contDiff_invFun.comp euc4SndCLM.contDiff))
    have hL : Ψi ∘ Ψ p = id := by funext x; simp [Ψ, Ψi, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcomp := fderiv_comp z (hΨi_cd.differentiable (by simp) (Ψ p z)) ((hΨ_cd p).differentiable (by simp) z)
    rw [hL, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ (Ψ p) z) := Function.LeftInverse.injective fun v => by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this.symm
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨ_inj (p : S2BPuncIdx Sel) : Function.Injective (Ψ p) := fun x y hxy => by
    have hf : euc4FstCLM x = euc4FstCLM y := by
      have := congrArg euc4FstCLM hxy; simpa [Ψ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hs : euc4SndCLM x = euc4SndCLM y := (ρ_sh p).toEquiv.injective (by
      have := congrArg euc4SndCLM hxy; simpa [Ψ, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
    ext i; fin_cases i
    · exact congrArg (fun v : Euc 2 => v 0) hf
    · exact congrArg (fun v : Euc 2 => v 1) hf
    · exact congrArg (fun v : Euc 2 => v 0) hs
    · exact congrArg (fun v : Euc 2 => v 1) hs
  have hΨ_sub (p : S2BPuncIdx Sel) : MapsTo (Ψ p) swFinalGroupA4Usub swFinalGroupA4Usub := fun z hz => by
    have h2 : ‖euc4SndCLM (Ψ p z)‖ < 2 := by
      have hEq : euc4SndCLM (Ψ p z) = (ρ_sh p).toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [hρ_lt2 p _ hz.2.2, hs_lt1 p]
    exact ⟨hz.1, hz.2.1, h2⟩
  have hImg_sub (p : S2BPuncIdx Sel) : Φ_sub p '' swFinalGroupA4Usub ⊆ Φ₀ p '' swFinalGroupA4Usub := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨Ψ p z, hΨ_sub p hz, rfl⟩
  have hcd (p : S2BPuncIdx Sel) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub :=
    (hcd₀ p).comp (hΨ_cd p).contMDiff.contMDiffOn (hΨ_sub p)
  have hbij (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z) := by
    let ch := chartAt Euc4 (Φ_sub p z)
    have hD1 : DifferentiableAt ℝ (ch ∘ Φ₀ p) (Ψ p z) := by
      have hch_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch ch.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ_sub p z))
      have h1 := (hch_cd.contMDiffAt (ch.open_source.mem_nhds (mem_chart_source Euc4 (Φ_sub p z)))).comp (Ψ p z)
        ((hcd₀ p).contMDiffAt (hU_open.mem_nhds (hΨ_sub p hz)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((ch ∘ Φ₀ p) ∘ Ψ p) z)
    rw [fderiv_comp z hD1 ((hΨ_cd p).differentiable (by simp) z)]
    exact (hbij₀ p (Ψ p z) (hΨ_sub p hz)).comp (hΨ_bij p z)
  have hct_le (p : S2BPuncIdx Sel) : c_tot p ≤ 1 / 16 ∧ c_tot p ≤ ε₀ p := by
    refine ⟨?_, ?_⟩
    · have : s_fac p ≤ 1 / 2 := min_le_left _ _; dsimp only [c_tot]; nlinarith [(hc₀ p).1, (hc₀ p).2]
    · have hle : s_fac p ≤ ε₀ p / c₀ p := min_le_right _ _
      dsimp only [c_tot]; exact (mul_le_mul_of_nonneg_left hle (hc₀ p).1.le).trans_eq (mul_div_cancel₀ _ (hc₀ p).1.ne')
  refine ⟨c_tot, Φ_sub, U_entry,
    fun p => ⟨mul_pos (hc₀ p).1 (hs_pos p), (hct_le p).1⟩, hcd, hbij,
    fun p x hx y hy hxy => hΨ_inj p (hinj₀ p (hΨ_sub p hx) (hΨ_sub p hy) hxy),
    fun p => (hImg_sub p).trans (hW₀ p),
    fun p q hpq => (hpw₀ hpq).mono (hImg_sub p) (hImg_sub q),
    fun m => by
      obtain ⟨V, hV, hF⟩ := hlf₀ m
      exact ⟨V, hV, hF.subset fun p ⟨y, hy1, hy2⟩ => ⟨y, hImg_sub p hy1, hy2⟩⟩,
    fun p z hz => by
      change Φ₀ p (Ψ p z) ∈ _ ↔ _; rw [hmod₀ p (Ψ p z) (hΨ_sub p hz)]
      have hEq : euc4SndCLM (Ψ p z) = (ρ_sh p).toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [hEq]; exact hρ_le1 p (euc4SndCLM z),
    fun p z hz hgt1 h4 => ?_,
    fun p hA => (hAwall₀ p hA).mono_left (hImg_sub p),
    fun p => ⟨(hU₀ p).1.inter (r2b_open_image_of_local_diffeo hU_open hU_open subset_rfl (hcd p) (hbij p)),
      Set.inter_subset_right⟩,
    fun p => ?_⟩
  · -- 4-region wall clearance (A-partner global + B-partner `swFinalGroupA0B_parB_4region_wallClear`):
    by_cases hB : swFinalGroupA4IsB Sel p = true
    · set r_v := ‖euc4SndCLM z‖
      set u := r_v⁻¹ • euc4SndCLM z
      have hu_n : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_cancel₀ (by linarith)]
      have hvec : euc4SndCLM z = r_v • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      have hΨ_eq : Ψ p z = euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, z 1], (1 + s_fac p * (r_v - 1)) • u) := by
        dsimp only [Ψ]; rw [hvec, hρ_lin p r_v u (by linarith) hu_n]
        ext i; fin_cases i <;> rfl
      have hEqΦ : Φ_sub p z = (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
          (rotAngle2D (lam p * z 0) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)) := by
        change Φ₀ p (Ψ p z) = _; rw [hΨ_eq, (hform₀ p (z 0) (z 1) (1 + s_fac p * (r_v - 1)) u
          (by nlinarith [hs_pos p]) hu_n).2 hB]
        congr 3; congr 1; dsimp only [c_tot]; ring
      rw [hEqΦ]
      have hR : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
        cases h : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hB ⊢
      have htpB := htp p; rw [hR] at htpB; simp only [Bool.false_eq_true, ↓reduceIte] at htpB
      exact swFinalGroupA0B_parB_4region_wallClear (hNec p) (mul_pos (hc₀ p).1 (hs_pos p))
        (hct_le p).1 (hct_le p).2 htpB.1 htpB.2 (hlam p).1 (hlam p).2 hz hgt1 h4
    · exact Set.disjoint_left.mp (hAwall₀ p (Bool.eq_false_iff.mpr hB)) (hImg_sub p ⟨z, hz, rfl⟩)
  · -- Boundary anchor belongs to `U_entry p = U₀ p ∩ Φ_sub p '' swFinalGroupA4Usub`:
    refine ⟨hmem₀ p, ?_⟩
    let q_att : attachingRegion :=
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    obtain ⟨z, hz, hzEq⟩ := (hU₀ p).2 (hmem₀ p)
    have hmemT : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map q_att ∈
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := by
      have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner p.1 p.2).1 q_att
      have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
      have hrot0 (v : Euc 2) : rotAngle2D 0 v = v := by ext i; fin_cases i <;> simp [rotAngle2D]
      let u_att : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let e_anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
      by_cases hB : swFinalGroupA4IsB Sel p = true
      · rw [hEqB.2 hB]
        refine ⟨torusBasisBMap q_att, ⟨((e_anti, u_att), ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩),
          ⟨by change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖u_att.1 - torusBaseE0‖ ^ 2; nlinarith [sq_nonneg ‖u_att.1 - torusBaseE0‖],
           Set.mem_univ _⟩, ?_⟩, rfl⟩
        unfold torusBasisBMap; simp [q_att, e_anti, u_att, hrot0]
      · rw [hEqB.1 (Bool.eq_false_iff.mpr hB)]
        refine ⟨torusBasisAMap q_att, ⟨((u_att, e_anti), ⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩),
          ⟨by change (1 / 16 : ℝ) ≤ ‖u_att.1 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2; nlinarith [sq_nonneg ‖u_att.1 - torusBaseE0‖],
           Set.mem_univ _⟩, ?_⟩, rfl⟩
        unfold torusBasisAMap; simp [q_att, e_anti, u_att, hrot0]
    have hz_le1 : ‖euc4SndCLM z‖ ≤ 1 := (hmod₀ p z hz).mp (hzEq ▸ hmemT)
    let z' : Euc4 := euc2ProdToEuc4 (euc4FstCLM z, (ρ_sh p).toEquiv.symm (euc4SndCLM z))
    have hz'_snd : ‖euc4SndCLM z'‖ ≤ 1 := by
      have h1 : euc4SndCLM z' = (ρ_sh p).toEquiv.symm (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [h1, ← hρ_le1 p, Equiv.apply_symm_apply]; exact hz_le1
    have hz'_in : z' ∈ swFinalGroupA4Usub := ⟨hz.1, hz.2.1, hz'_snd.trans_lt (by norm_num)⟩
    refine ⟨z', hz'_in, ?_⟩
    have hΨz' : Ψ p z' = z := by
      have h1 : euc4FstCLM z' = euc4FstCLM z := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM z' = (ρ_sh p).toEquiv.symm (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      dsimp only [Ψ]; rw [h1, h2, Equiv.apply_symm_apply]
      ext i; fin_cases i <;> rfl
    change Φ₀ p (Ψ p z') = _; rw [hΨz', hzEq]

end FourRegionWallClear


#print axioms Poincare4DModern.Core.swFinalGroupA0B_goodTheta_of_ge_three_eighths
#print axioms Poincare4DModern.Core.swFinalGroupA0B_parB_4region_wallClear
#print axioms Poincare4DModern.Core.swFinalGroupA0B_unified_AB_docks_4region

end Poincare4DModern.Core
