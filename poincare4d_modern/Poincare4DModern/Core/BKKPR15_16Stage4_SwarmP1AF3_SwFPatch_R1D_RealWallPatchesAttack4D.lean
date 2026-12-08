/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_R1D_01_HalfSpaceRangeBarrier4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C_BPartnerRealWallFiberAlign4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_Obstruction_ZeroWallBPartner4D

/-!
# R1-D Slice 2: Formal Refutations of `SwFinal_98B` & `SwFinal_GroupA0C` (`SwFPatch_R1D_RealWallPatchesAttack4D`)
Compact (`≤ 26 KB`) formal Lean negations of named conditions in frozen
`SwFinal_98B.swFinal98B_v3bBaseWall_of_realWallChartPatches` and `SwFinal_GroupA0C.SwFinalA0CWallPatchSpec`:
1. `swFPatchR1D_refute_hPatch_fiberImg_on_groupA0B1_twoClosedBalls`: verbatim negation of `SwFinal_98B`'s
   `hPatch_fiberImg` on `SwFinal_GroupA0B1.swFinalGroupA0B_neckWall_twoClosedBalls`.
2. `swFPatchR1D_refute_groupA0C_wallPatchSpec_on_groupA0B1_twoClosedBalls`: direct negation
   `¬ SwFinalA0CWallPatchSpec` on `SwFinal_GroupA0B1.swFinalGroupA0B_neckWall_twoClosedBalls`.
3. `swFPatchR1D_refute_hBad_conv_on_radial_wallArc`: verbatim negation of `SwFinal_98B`'s `hBad_conv`
   on any radial circle-arc wall-contact locus.
4. `swFPatchR1D_refute_hOutside_clear_on_missedNeckBand`: verbatim negation of `SwFinal_98B`'s
   `hOutside_clear` on any missed `w 1 = 57/200` wall-crossing path outside all patches.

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

section R1DAttacks

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

section SharedUpperBandWitness

variable (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
    Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
  (p : S2BPuncIdx Sel) (c_p : Euc 2) {r_x r_1 r_2 r_bad_loc : ℝ}
  (hrx : 0 < r_x) (hr1 : r_x < r_1) (hr12 : r_1 < r_2)
  (hbad : r_2 * ((9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x) + (r_2 - r_1) / 2 +
    r_2 * ((9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x) ^ 2 ≤ r_bad_loc)
  (hrx_wide : 9 * (1 / 4096 : ℝ) * (9 / 25) < r_x)
  {Φ_sub : Euc4 → M} {c_tot t_p lam z₂ w₃ : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
  (hrv_lo : 3 / 4 ≤ ‖(WithLp.toLp 2 ![z₂, w₃] : Euc 2)‖)
  (hrv_hi : ‖(WithLp.toLp 2 ![z₂, w₃] : Euc 2)‖ < 2)
  (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_dir : Euc 2), 3 / 4 ≤ r_v → ‖u_dir‖ = 1 →
    Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_dir)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
        (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
        ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_dir)))
  (hExt_c : ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB},
    S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
      .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
    ∀ (φ : BoundaryS1) (v : Euc 2), ‖v‖ < 1 + c_tot →
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (9 / 25)) torusAntiE0) φ.1 v) =
      (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
        (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (9 / 25)) torusAntiE0) φ.1 v))

include hCorner_pw hrx hr1 hr12 hbad hrx_wide hc0 hc16 hrv_lo hrv_hi hΦ_eval hExt_c in
private lemma swFPatchR1D_groupA0B1_uTest_mem_and_not_realWallChart
    (C_p : SmoothCap4D (extra05E_sub25_parBdry (swFinalGroupF_owner Sel (true, p)).1))
    (hCore_at_test :
      let r_mid := (r_1 + r_2) / 2; let dx := 9 * (1 / 4096 : ℝ) * (9 / 25)
      let u_test : Euc 2 := c_p + WithLp.toLp 2 ![dx, Real.sqrt (r_mid ^ 2 - dx ^ 2)]
      C_p.disc.extMap (euc2ProdToEuc4 (u_test, 0)) = Φ_sub (WithLp.toLp 2 ![(0 : ℝ), 9 / 25, z₂, w₃])) :
    let r_mid := (r_1 + r_2) / 2; let dx := 9 * (1 / 4096 : ℝ) * (9 / 25)
    let u_test : Euc 2 := c_p + WithLp.toLp 2 ![dx, Real.sqrt (r_mid ^ 2 - dx ^ 2)]
    u_test ∈ closedBall (c_p + WithLp.toLp 2 ![0, r_mid]) r_bad_loc ∧
    ∀ (l' : Qv.Q.S.κ) (θ_c θ₀ e ru ww n₀ n₁ : ℝ), |θ_c| ≤ 3 / 4 → 0 < ru → ru ≤ 3 / 2 → |ww| ≤ 2 →
      C_p.disc.extMap (euc2ProdToEuc4 (u_test, 0)) ≠
        swCaseAAltRealWallChart Qv l' θ_c θ₀ e (WithLp.toLp 2 ![ru, ww, n₀, n₁]) := by
  intro r_mid dx u_test
  have hrmid_pos : 0 < r_mid := by dsimp only [r_mid]; linarith
  have hdx_pos : 0 < dx := by dsimp only [dx]; norm_num
  have hdx_lt : dx < r_mid := by dsimp only [r_mid, dx]; linarith
  set c : ℝ := dx / r_mid; set s : ℝ := Real.sqrt (r_mid ^ 2 - dx ^ 2) / r_mid
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; field_simp [hrmid_pos.ne']
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ r_mid ^ 2 - dx ^ 2)]; ring
  have hc_le : |c| ≤ (9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x := by
    dsimp only [c]; rw [abs_of_pos (div_pos hdx_pos hrmid_pos), div_le_div_iff₀ hrmid_pos hrx]
    have h1 : dx ≤ 9 * (1 / 4096 : ℝ) * (3 / 8) := by dsimp only [dx]; norm_num
    nlinarith [show r_x < r_mid by dsimp only [r_mid]; linarith]
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hrmid_pos
  have hmem_loc : (WithLp.toLp 2 ![r_mid * c, r_mid * s] : Euc 2) ∈ closedBall (WithLp.toLp 2 ![0, r_mid]) r_bad_loc := by
    rw [mem_closedBall, dist_eq_norm]
    set a_0 : ℝ := (9 * (1 / 4096 : ℝ) * (3 / 8)) / r_x
    have ha0_nn : 0 ≤ a_0 := div_nonneg (by norm_num) hrx.le
    have hnorm_l1 (v : Euc 2) : ‖v‖ ≤ |v 0| + |v 1| := by
      have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hle : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by rw [hsq, add_sq, sq_abs, sq_abs]; nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
      nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]
    have hrc : |r_mid * c| ≤ r_2 * a_0 := by
      rw [abs_mul, abs_of_pos hrmid_pos]; exact mul_le_mul (by dsimp only [r_mid]; linarith) hc_le (abs_nonneg c) (by linarith)
    have h1ms : 0 ≤ 1 - s ∧ 1 - s ≤ a_0 ^ 2 := by
      have hle1 : s ≤ 1 := by nlinarith [sq_nonneg c]
      have hcs2 : (1 - s) * (1 + s) ≤ a_0 ^ 2 := by
        have : c ^ 2 ≤ a_0 ^ 2 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
        nlinarith
      exact ⟨by linarith, by nlinarith⟩
    have hy : |r_mid * s - r_mid| ≤ r_2 * a_0 ^ 2 := by
      rw [show r_mid * s - r_mid = -(r_mid * (1 - s)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hrmid_pos.le h1ms.1)]
      exact mul_le_mul (by dsimp only [r_mid]; linarith) h1ms.2 h1ms.1 (by linarith)
    have hbad' : r_2 * a_0 + (r_2 - r_1) / 2 + r_2 * a_0 ^ 2 ≤ r_bad_loc := hbad
    exact (hnorm_l1 _).trans (by
      change |r_mid * c - 0| + |r_mid * s - r_mid| ≤ r_bad_loc
      rw [sub_zero]; linarith [hrc, hy, hbad', hr12])
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have hsub : u_test - (c_p + WithLp.toLp 2 ![0, r_mid]) =
        WithLp.toLp 2 ![r_mid * c, r_mid * s] - WithLp.toLp 2 ![0, r_mid] := by
      dsimp only [u_test, c, s]
      rw [add_sub_add_left_eq_sub, mul_div_cancel₀ _ hrmid_pos.ne', mul_div_cancel₀ _ hrmid_pos.ne']
    rw [hsub]; simpa [mem_closedBall, dist_eq_norm] using hmem_loc
  · intro l' θ_c θ₀ e ru ww n₀ n₁ hθ hru0 hru32 hww hEq; rw [hCore_at_test] at hEq
    let t_idx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cases hk : S1.kind t_idx.1 t_idx.2.1 with
    | localFill =>
      have hpar := t_idx.2.2; simp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      have hk' : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
          .parallelTorus l sgn α ρ hα hρ0 hρ hA hB := hk
      set sndv : Euc 2 := WithLp.toLp 2 ![z₂, w₃]; set rv : ℝ := ‖sndv‖
      have hrv_pos : 0 < rv := by linarith
      set u_dir : Euc 2 := rv⁻¹ • sndv
      have hu_n : ‖u_dir‖ = 1 := by
        dsimp only [u_dir]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hrv_pos.le, inv_mul_cancel₀ hrv_pos.ne']
      have hpt : (WithLp.toLp 2 ![(0 : ℝ), 9 / 25, z₂, w₃] : Euc4) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![0, 9 / 25], rv • u_dir) := by
        have hsm : rv • u_dir = sndv := by dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hrv_pos.ne', one_smul]
        rw [hsm]; ext i; fin_cases i <;> rfl
      rw [hpt, hΦ_eval 0 (9 / 25) rv u_dir hrv_lo hu_n] at hEq
      let φ_w : BoundaryS1 := ⟨rotAngle2D (lam * 0) (rotAngle2D t_p torusBaseE0),
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
      set v_tor : Euc 2 := (1 + c_tot * (rv - 1)) • tgReflX2D false u_dir
      have hvn : ‖v_tor‖ = 1 + c_tot * (rv - 1) := by
        dsimp only [v_tor]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith), tgReflX2D_norm, hu_n, mul_one]
      have hv0 : |v_tor 0| < 5 / 4 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_tor 0).trans_eq hvn).trans_lt (by nlinarith)
      have hv1 : |v_tor 1| < 5 / 4 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_tor 1).trans_eq hvn).trans_lt (by nlinarith)
      exact swFPatchR1D_parTorus_w1_upperBand_not_mem_realWallChart hCorner_pw S1
        (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn (by norm_num) (by norm_num)
        φ_w hv0 hv1 (hExt_c l sgn hk' φ_w v_tor (by rw [hvn]; nlinarith))
        l' θ_c θ₀ e ru ww n₀ n₁ hθ hru0 hru32 hww hEq

include hCorner_pw hrx hr1 hr12 hbad hrx_wide hc0 hc16 hrv_lo hrv_hi hΦ_eval hExt_c in
/-- **Attack 1 (`¬ hPatch_fiberImg` on `SwFinal_GroupA0B1.swFinalGroupA0B_neckWall_twoClosedBalls`)**:
Verbatim negation of frozen `SwFinal_98B.swFinal98B_v3bBaseWall_of_realWallChartPatches`'s `hPatch_fiberImg`. -/
theorem swFPatchR1D_refute_hPatch_fiberImg_on_groupA0B1_twoClosedBalls
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (m : SwFinalGroupFPosIdx Sel → ℕ) (w : ∀ x, Fin (m x) → Euc 2) (r_bad : ∀ x, Fin (m x) → ℝ)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (hθ_of : ∀ x i, |θ_of x i| ≤ 3 / 4) (ru_of ww_of : ∀ x, Fin (m x) → Euc 2 → ℝ)
    (hru_pos : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → 0 < ru_of x i u')
    (hru_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ru_of x i u' ≤ 3 / 2)
    (hww_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → |ww_of x i u'| ≤ 2)
    (i₀ : Fin (m (swFinalGroupF_owner Sel (true, p))))
    (hw_eq : w (swFinalGroupF_owner Sel (true, p)) i₀ = c_p + WithLp.toLp 2 ![0, (r_1 + r_2) / 2])
    (hr_ge : r_bad_loc ≤ r_bad (swFinalGroupF_owner Sel (true, p)) i₀)
    (hCore_at_test :
      let r_mid := (r_1 + r_2) / 2; let dx := 9 * (1 / 4096 : ℝ) * (9 / 25)
      let u_test : Euc 2 := c_p + WithLp.toLp 2 ![dx, Real.sqrt (r_mid ^ 2 - dx ^ 2)]
      (C (swFinalGroupF_owner Sel (true, p))).disc.extMap (euc2ProdToEuc4 (u_test, 0)) =
        Φ_sub (WithLp.toLp 2 ![(0 : ℝ), 9 / 25, z₂, w₃])) :
    ¬ (∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ∀ v : ClosedD2,
        ∃ n : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) =
          swCaseAAltRealWallChart Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
            (WithLp.toLp 2 ![ru_of x i u', ww_of x i u', n.1 0, n.1 1])) := by
  intro hPatch
  obtain ⟨hmem_loc, hno_rw⟩ := swFPatchR1D_groupA0B1_uTest_mem_and_not_realWallChart hCorner_pw p c_p
    hrx hr1 hr12 hbad hrx_wide hc0 hc16 hrv_lo hrv_hi hΦ_eval hExt_c
    (C (swFinalGroupF_owner Sel (true, p))) hCore_at_test
  let x := swFinalGroupF_owner Sel (true, p)
  let r_mid := (r_1 + r_2) / 2; let dx := 9 * (1 / 4096 : ℝ) * (9 / 25)
  let u_test : Euc 2 := c_p + WithLp.toLp 2 ![dx, Real.sqrt (r_mid ^ 2 - dx ^ 2)]
  have hu_mem : u_test ∈ closedBall (w x i₀) (r_bad x i₀) := by
    change u_test ∈ closedBall (w (swFinalGroupF_owner Sel (true, p)) i₀)
      (r_bad (swFinalGroupF_owner Sel (true, p)) i₀)
    rw [hw_eq]; exact Metric.closedBall_subset_closedBall hr_ge hmem_loc
  obtain ⟨n, hn⟩ := hPatch x i₀ u_test hu_mem ⟨0, mem_closedBall_self zero_le_one⟩
  exact hno_rw (l_of x i₀) (θ_of x i₀) (θ₀_of x i₀) (e_of x i₀) (ru_of x i₀ u_test) (ww_of x i₀ u_test)
    (n.1 0) (n.1 1) (hθ_of x i₀) (hru_pos x i₀ u_test hu_mem) (hru_le x i₀ u_test hu_mem)
    (hww_le x i₀ u_test hu_mem) hn

include hCorner_pw hrx hr1 hr12 hbad hrx_wide hc0 hc16 hrv_lo hrv_hi hΦ_eval hExt_c in
/-- **Attack 2 (`¬ SwFinalA0CWallPatchSpec` on `SwFinal_GroupA0B1.swFinalGroupA0B_neckWall_twoClosedBalls`)**:
Direct negation of `SwFinal_GroupA0C.SwFinalA0CWallPatchSpec` (including shifted-normal charts). -/
theorem swFPatchR1D_refute_groupA0C_wallPatchSpec_on_groupA0B1_twoClosedBalls
    (C_p : SmoothCap4D (extra05E_sub25_parBdry (swFinalGroupF_owner Sel (true, p)).1))
    {g : ℕ} (R_src : ℝ) (u_p : Fin g → Euc 2) (δ ε_p : Fin g → ℝ)
    (D : SwFinalA0CWallPatchData Qv.Q.S.κ) (i₀ : Fin D.m)
    (hw_eq : D.w i₀ = c_p + WithLp.toLp 2 ![0, (r_1 + r_2) / 2])
    (hr_ge : r_bad_loc ≤ D.r_bad i₀)
    (hCore_at_test :
      let r_mid := (r_1 + r_2) / 2; let dx := 9 * (1 / 4096 : ℝ) * (9 / 25)
      let u_test : Euc 2 := c_p + WithLp.toLp 2 ![dx, Real.sqrt (r_mid ^ 2 - dx ^ 2)]
      C_p.disc.extMap (euc2ProdToEuc4 (u_test, 0)) = Φ_sub (WithLp.toLp 2 ![(0 : ℝ), 9 / 25, z₂, w₃])) :
    ¬ SwFinalA0CWallPatchSpec (Qv := Qv) C_p R_src u_p δ ε_p D := by
  intro hSpec
  obtain ⟨hmem_loc, hno_rw⟩ := swFPatchR1D_groupA0B1_uTest_mem_and_not_realWallChart hCorner_pw p c_p
    hrx hr1 hr12 hbad hrx_wide hc0 hc16 hrv_lo hrv_hi hΦ_eval hExt_c C_p hCore_at_test
  set r_mid := (r_1 + r_2) / 2; set dx := 9 * (1 / 4096 : ℝ) * (9 / 25)
  set u_test : Euc 2 := c_p + WithLp.toLp 2 ![dx, Real.sqrt (r_mid ^ 2 - dx ^ 2)]
  have hu_lt : ‖u_test - D.w i₀‖ < D.R_out i₀ := by
    have h1 : ‖u_test - D.w i₀‖ ≤ r_bad_loc := by
      rw [hw_eq]; simpa [mem_closedBall, dist_eq_norm] using hmem_loc
    linarith [hSpec.hrM i₀, hSpec.hMo i₀]
  obtain ⟨hru0, hru32, hww2, _, _⟩ := hSpec.hbox i₀ u_test (by rwa [mem_ball, dist_eq_norm])
  have hEq := (hSpec.hcore_eq i₀ u_test hu_lt).symm
  have hSh : swFinalA0CShiftedRealWallChart Qv (D.l_of i₀) (D.θ_of i₀) (D.θ₀_of i₀) (D.e_of i₀) (D.ε_n i₀)
      (D.ru_of i₀) (D.ww_of i₀) (D.g₀_of i₀) (D.g₁_of i₀) (euc2ProdToEuc4 (u_test, 0)) =
      swCaseAAltRealWallChart Qv (D.l_of i₀) (D.θ_of i₀) (D.θ₀_of i₀) (D.e_of i₀)
        (WithLp.toLp 2 ![D.ru_of i₀ u_test, D.ww_of i₀ u_test, D.g₀_of i₀ u_test, D.g₁_of i₀ u_test]) := by
    unfold swFinalA0CShiftedRealWallChart
    have hfst : euc4FstCLM (euc2ProdToEuc4 (u_test, (0 : Euc 2))) = u_test := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_test, 0))).1 = u_test; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (u_test, (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_test, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [hfst, hsnd]
  rw [hSh] at hEq
  exact hno_rw (D.l_of i₀) (D.θ_of i₀) (D.θ₀_of i₀) (D.e_of i₀) (D.ru_of i₀ u_test) (D.ww_of i₀ u_test)
    (D.g₀_of i₀ u_test) (D.g₁_of i₀ u_test) (hSpec.hθ_of i₀) hru0 hru32.le hww2.le hEq

end SharedUpperBandWitness

/-- **Attack 3 (`¬ hBad_conv` on Any Radial Wall-Contact Arc)**:
Verbatim negation of frozen `SwFinal_98B.swFinal98B_v3bBaseWall_of_realWallChartPatches`'s `hBad_conv`. -/
theorem swFPatchR1D_refute_hBad_conv_on_radial_wallArc
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (m : SwFinalGroupFPosIdx Sel → ℕ) (w : ∀ x, Fin (m x) → Euc 2) (r_bad : ∀ x, Fin (m x) → ℝ)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (hθ_of : ∀ x i, |θ_of x i| ≤ 3 / 4) (he_of : ∀ x i, |e_of x i| ≤ 1 / 4)
    (ru_of ww_of : ∀ x, Fin (m x) → Euc 2 → ℝ)
    (hru_pos : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → 0 < ru_of x i u')
    (hru_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ru_of x i u' ≤ 3 / 2)
    (hww_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → |ww_of x i u'| ≤ 2)
    (hPatch_fiberImg : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ∀ v : ClosedD2,
      ∃ n : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
          (WithLp.toLp 2 ![ru_of x i u', ww_of x i u', n.1 0, n.1 1]))
    (x : SwFinalGroupFPosIdx Sel) (i₀ : Fin (m x)) (c₀ u₁ u₂ : Euc 2) {r_star : ℝ} (hne : u₁ ≠ u₂)
    (hu₁_mem : u₁ ∈ closedBall (w x i₀) (r_bad x i₀)) (hu₂_mem : u₂ ∈ closedBall (w x i₀) (r_bad x i₀))
    (hu₁_rad : ‖u₁ - c₀‖ = r_star) (hu₂_rad : ‖u₂ - c₀‖ = r_star)
    (hu₁_hit : (C x).disc.extMap (euc2ProdToEuc4 (u₁, 0)) ∈ v6StepDKbB Qv)
    (hu₂_hit : (C x).disc.extMap (euc2ProdToEuc4 (u₂, 0)) ∈ v6StepDKbB Qv)
    (hInner_clear : ∀ u' ∈ closedBall (w x i₀) (r_bad x i₀), ‖u' - c₀‖ < r_star →
      (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∉ v6StepDKbB Qv) :
    ¬ (∀ x' (i : Fin (m x')), Convex ℝ
        {u' : Euc 2 | u' ∈ closedBall (w x' i) (r_bad x' i) ∧
          ru_of x' i u' = 1 ∧ ww_of x' i u' ^ 2 + Real.sin (θ_of x' i) ^ 2 ≤ 1}) := by
  intro hConv
  have hIff (u' : Euc 2) (hu' : u' ∈ closedBall (w x i₀) (r_bad x i₀)) :
      (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv ↔
        ru_of x i₀ u' = 1 ∧ ww_of x i₀ u' ^ 2 + Real.sin (θ_of x i₀) ^ 2 ≤ 1 := by
    obtain ⟨n, hn⟩ := hPatch_fiberImg x i₀ u' hu' ⟨0, mem_closedBall_self zero_le_one⟩
    change (C x).disc.extMap (euc2ProdToEuc4 (u', (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1)) ∈ _ ↔ _
    rw [hn]; exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of x i₀)
      (hθ_of x i₀) (he_of x i₀) (hru_pos x i₀ u' hu') (hru_le x i₀ u' hu') (hww_le x i₀ u' hu') n
  let u_m : Euc 2 := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  have hm_mem := hConv x i₀ ⟨hu₁_mem, (hIff u₁ hu₁_mem).mp hu₁_hit⟩ ⟨hu₂_mem, (hIff u₂ hu₂_mem).mp hu₂_hit⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm_lt : ‖u_m - c₀‖ < r_star := by
    have hpar : ‖(u₁ - c₀) + (u₂ - c₀)‖ ^ 2 + ‖(u₁ - c₀) - (u₂ - c₀)‖ ^ 2 =
        2 * ‖u₁ - c₀‖ ^ 2 + 2 * ‖u₂ - c₀‖ ^ 2 := by linarith [parallelogram_law_with_norm ℝ (u₁ - c₀) (u₂ - c₀)]
    have hdiff : (u₁ - c₀) - (u₂ - c₀) = u₁ - u₂ := by abel
    have hsum : (u₁ - c₀) + (u₂ - c₀) = (2 : ℝ) • (u_m - c₀) := by dsimp only [u_m]; ext k; simp; ring
    have hne_pos : 0 < ‖u₁ - u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [hdiff, hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, hu₁_rad, hu₂_rad] at hpar
    have hr_nn : 0 ≤ r_star := hu₁_rad ▸ norm_nonneg (u₁ - c₀)
    nlinarith [norm_nonneg (u_m - c₀)]
  exact hInner_clear u_m hm_mem.1 hm_lt ((hIff u_m hm_mem.1).mpr hm_mem.2)

/-- **Attack 4 (`¬ hOutside_clear` on Any Missed B-Partner `w 1 = 57/200` Wall-Crossing Path)**:
Verbatim negation of frozen `SwFinal_98B.swFinal98B_v3bBaseWall_of_realWallChartPatches`'s `hOutside_clear`. -/
theorem swFPatchR1D_refute_hOutside_clear_on_missedNeckBand
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (m : SwFinalGroupFPosIdx Sel → ℕ) (w : ∀ x, Fin (m x) → Euc 2) (r_bad : ∀ x, Fin (m x) → ℝ)
    (p : S2BPuncIdx Sel) {Φ_sub : Euc4 → M} {c_tot t_p lam : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_dir : Euc 2), 3 / 4 ≤ r_v → ‖u_dir‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_dir)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_dir)))
    (hExt_c : ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
      {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB},
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (φ : BoundaryS1) (v : Euc 2), ‖v‖ < 1 + c_tot →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap torusAntiE0 φ.1 v) =
        (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap (torusThickMap torusAntiE0 φ.1 v))
    {a b : ℝ} (hab : a ≤ b) (u_path : ℝ → Euc 2) (γ : ℝ → Euc4)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) (hu_open : ∀ t ∈ Set.Icc a b, ‖u_path t‖ < 1)
    (hu_punc : ∀ t ∈ Set.Icc a b, ∀ j : Fin (swFinalGroupF_g Sel (swFinalGroupF_owner Sel (true, p))),
      δ (swFinalGroupF_owner Sel (true, p)) j ≤ ‖u_path t - u (swFinalGroupF_owner Sel (true, p)) j‖)
    (hu_out : ∀ t ∈ Set.Icc a b, ∀ i : Fin (m (swFinalGroupF_owner Sel (true, p))),
      u_path t ∉ closedBall (w (swFinalGroupF_owner Sel (true, p)) i) (r_bad (swFinalGroupF_owner Sel (true, p)) i))
    (hu_lift : ∀ t ∈ Set.Icc a b,
      (C (swFinalGroupF_owner Sel (true, p))).disc.extMap (euc2ProdToEuc4 (u_path t, 0)) = Φ_sub (γ t))
    (hγ_slice : ∀ t ∈ Set.Icc a b, (γ t) 1 = 57 / 200 ∧ 1 < ‖euc4SndCLM (γ t)‖ ∧ ‖euc4SndCLM (γ t)‖ < 2)
    (hBack : (γ a) 2 ≤ 0) (hFront : 0 < (γ b) 2 ∧ |(γ b) 3| ≤ 1 / 2) :
    ¬ (∀ x (u' : Euc 2), ‖u'‖ < 1 →
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
        (∀ i : Fin (m x), u' ∉ closedBall (w x i) (r_bad x i)) →
        ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
  intro hOutside
  set x := swFinalGroupF_owner Sel (true, p)
  let t_idx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  cases hk : S1.kind t_idx.1 t_idx.2.1 with
  | localFill =>
    have hpar := t_idx.2.2; simp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    have hk' : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB := hk
    have ha_pos := swFinalObsWallFn_pos_of_z2_nonpos hc0 hc16 (by linarith [(hγ_slice a ⟨le_rfl, hab⟩).2.1]) hBack
    have hb_neg := swFinalObsWallFn_neg_of_front_smallZ3 hc0 hc16 (hγ_slice b ⟨hab, le_rfl⟩).2.1 hFront.1 hFront.2
    obtain ⟨t, ht, hWall⟩ := swFinal_obstruction_bDock_1D_IVT_wallHit S1 hKind
      (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn hk' hc0 hc16 hΦ_eval hab
      hγ_cont (fun t ht => ⟨(hγ_slice t ht).1, by linarith [(hγ_slice t ht).2.1], (hγ_slice t ht).2.2⟩)
      (fun t ht => by
        let wt := γ t; let r_v := ‖euc4SndCLM wt‖
        let vt : Euc 2 := ((1 + c_tot * (r_v - 1)) / r_v) • tgReflX2D false (euc4SndCLM wt)
        let φ_w : BoundaryS1 := ⟨rotAngle2D (lam * wt 0) (rotAngle2D t_p torusBaseE0),
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
        have hr_pos : 0 < r_v := by linarith [(hγ_slice t ht).2.1]
        have hvn : ‖vt‖ = 1 + c_tot * (r_v - 1) := by
          dsimp only [vt]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by nlinarith [(hγ_slice t ht).2.1]) hr_pos.le),
            tgReflX2D_norm, div_mul_cancel₀ _ hr_pos.ne']
        exact hExt_c l sgn hk' φ_w vt (by rw [hvn]; nlinarith [(hγ_slice t ht).2.2]))
      (Or.inl ⟨ha_pos.le, hb_neg.le⟩)
    exact hOutside x (u_path t) (hu_open t ht) (hu_punc t ht) (hu_out t ht) ⟨0, mem_closedBall_self zero_le_one⟩
      (by change (C x).disc.extMap (euc2ProdToEuc4 (u_path t, 0)) ∈ v6StepDKbB Qv; rw [hu_lift t ht]; exact hWall)

end R1DAttacks

#print axioms Poincare4DModern.Core.swFPatchR1D_refute_hPatch_fiberImg_on_groupA0B1_twoClosedBalls
#print axioms Poincare4DModern.Core.swFPatchR1D_refute_groupA0C_wallPatchSpec_on_groupA0B1_twoClosedBalls
#print axioms Poincare4DModern.Core.swFPatchR1D_refute_hBad_conv_on_radial_wallArc
#print axioms Poincare4DModern.Core.swFPatchR1D_refute_hOutside_clear_on_missedNeckBand

end Poincare4DModern.Core
