/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03A1_HelpersAndSeamCrossRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04E_Collar2DFrameLinearize4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Single-Index `#235` Exit-Rim → Donor-Pole Direct Splice (`SwP1Wire_03A`)
Compact zero-overlap direct splice joining `SwP1Wire_02` shell bridges (`#235` exit rims, BOTH
`isB = false` and `isB = true`) across the Stage-1 puncture seam via `SwP1Wire_03A1` +
`Sub24Prot_04E` + `Sub24Prot_04A.sub24Prot_04A_euc_vertical_to_vertical_bridge` +
`Sub24_08D.sub24_08D_join_three_regular_annuli` into ONE single regular 4D annulus
`A_full : Cdx25B2RegularAnnulus M` landing directly on the donor pole collar with `tgReflX2D b_pole`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private r2b_stage1_Aret_helpers from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

section SingleExitToPole

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- **Single-Index End-to-End `#235` Exit-Rim → Donor-Pole Regular Annulus (`swP1Wire03_single_exitRim_to_pole_tube`)**:
For BOTH `isB = false` and `isB = true` and ANY free `sgn : Bool`, splices `SwP1Wire_02` directly
across the Stage-1 puncture seam onto the donor pole collar into ONE single `Cdx25B2RegularAnnulus M`
clearing `⋃ m, S1.T m`, `stage3WhitneyObstacle`, `v6StepDKbB Qv`, `M_A1/M_B1` cores, and any closed `Z_ext`
disjoint from `K_retHalf` (`‖u‖ < 1 / 2`) and `(S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
theorem swP1Wire03_single_exitRim_to_pole_tube
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (isB sgn flipW : Bool) {γ_p s₂_exit : ℝ}
    (hγ_lt : |γ_p| < Real.pi - 1 / 4)
    (hs_ne : s₂_exit ≠ 0) (hs_le : |s₂_exit| ≤ 3 / 4)
    (hstart_lo : -Real.pi + 3 / 8 ≤ if isB then (if 0 ≤ s₂_exit then s₂_exit - Real.pi else s₂_exit + Real.pi) else γ_p)
    (hstart_hi : (if isB then (if 0 ≤ s₂_exit then s₂_exit - Real.pi else s₂_exit + Real.pi) else γ_p) ≤ 7 / 16)
    (z_pole : ClosedD2) (hz_half : ‖z_pole.1‖ < 1 / 2)
    (hz_ret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖z_pole.1 - (S1.C k).u m‖)
    {ρ_cap R_hi_cap : ℝ} (hρcap : 0 < ρ_cap) (hRhicap : 1 < R_hi_cap)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retHalf : Disjoint ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))) Z_ext)
    (hZext_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_ext) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    let θ_p : BoundaryS1 := ⟨rotAngle2D γ_p torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    ∃ (A_full : Cdx25B2RegularAnnulus M) (b_pole : Bool) (R_v δ_eff q_eff ρ_eff R_hi : ℝ),
      1 < R_v - δ_eff ∧ R_v + δ_eff < 9 / 8 ∧ 0 < δ_eff ∧ 0 < q_eff ∧
      0 < ρ_eff ∧ ρ_eff ≤ ρ_cap ∧ 1 < R_hi ∧ R_hi < min (9 / 8) R_hi_cap ∧
      (∀ q : attachingRegion,
        A_full.F (handleToEuc4 q.1) =
          (S1.t k).torusMap j
            (if isB then
              torusThickMap (rotAngle2D s₂_exit torusAntiE0)
                (rotAngle2D (q_eff * q.1.2.1 0) θ_p.1) ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1)
            else
              torusThickMap (rotAngle2D (q_eff * q.1.2.1 0) θ_p.1)
                (rotAngle2D s₂_exit torusAntiE0) ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_B (euc2ProdToEuc4 (z_pole.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_hi • q.1.1.1))) ∧
      Disjoint (A_full.F '' cdx25B_annulus)
        ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            Set.range (sep.M_B1 m).disc.core) ∪
          v6StepDKbB Qv ∪ Z_ext) := by
  intro Φ_B θ_p
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • torusBaseE0
  -- 1. Build seam-crossing exterior room + fixed `u_in, u_out`:
  obtain ⟨b_q, η_s, r_tor, ε_cross, V_B_own, hηs0, hηs2048, hrtor0, hεc0, hεc8,
    hVB_open, hVB_cd, hVB_bij, hVB_inj, hrtor_inj, huout_ok, hCross_VB, hCross_safe⟩ :=
    swP1Wire03_seamCross_and_extRoom (sep := sep) hCar hClear H k j hpar hZext_cl hZext_retHalf hZext_tor
  let u_in : Euc 2 := (S1.C k).u j + ((1 - η_s) * (S1.δ k).1 j) • torusBaseE0
  let u_out : Euc 2 := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
  have huin_dist : ‖u_in - u_seam‖ = η_s * (S1.δ k).1 j := by
    dsimp only [u_in, u_seam]
    rw [show (S1.C k).u j + ((1 - η_s) * (S1.δ k).1 j) • torusBaseE0 -
      ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) = (-(η_s * (S1.δ k).1 j)) • torusBaseE0 by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_torusBaseE0, mul_one]
  have huout_dist : ‖u_out - u_seam‖ = η_s * (S1.δ k).1 j := by
    dsimp only [u_out, u_seam]
    rw [show (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0 -
      ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) = (η_s * (S1.δ k).1 j) • torusBaseE0 by module,
      norm_smul, Real.norm_of_nonneg (by positivity), norm_torusBaseE0, mul_one]
  -- 2. Build retained-side strip + strict exterior room from `u_out'` to `z_pole.1` (inside `‖u‖ < 1 / 2`):
  have huout_ne_z : ∃ u_out' : Euc 2, u_out' ≠ z_pole.1 ∧ ‖u_out' - u_seam‖ ≤ (5 / 4 : ℝ) * η_s * (S1.δ k).1 j ∧
      ‖u_out'‖ < 1 / 2 ∧ ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u_out' - (S1.C k).u i‖ := by
    by_cases heq : u_out = z_pole.1
    · let Ret : Set (Euc 2) := {u | ‖u‖ < 1 / 2 ∧ ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u - (S1.C k).u i‖}
      have hRet_open : IsOpen Ret := by
        dsimp only [Ret]
        refine IsOpen.inter (s := {u : Euc 2 | ‖u‖ < 1 / 2}) (t := {u : Euc 2 | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u - (S1.C k).u i‖})
          (isOpen_lt continuous_norm continuous_const) ?_
        change IsOpen {u : Euc 2 | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u - (S1.C k).u i‖}
        rw [show {u : Euc 2 | ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u - (S1.C k).u i‖} =
            ⋂ i : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 i < ‖u - (S1.C k).u i‖} by ext u; simp]
        exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      obtain ⟨r_u, hru0, hru_sub⟩ := Metric.isOpen_iff.mp hRet_open u_out huout_ok
      let δ_n : ℝ := min (r_u / 2) (η_s * (S1.δ k).1 j / 8)
      have hδn0 : 0 < δ_n := lt_min (half_pos hru0) (by positivity)
      let u' : Euc 2 := u_out + δ_n • torusBaseE0
      have hu'_ball : u' ∈ Metric.ball u_out r_u := by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp only [u']
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδn0.le, norm_torusBaseE0, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hru0)
      have hu'_ne : u' ≠ z_pole.1 := fun h => by
        rw [← heq] at h
        have h1 : δ_n • torusBaseE0 = 0 := by
          have := congrArg (· - u_out) h; simpa [u'] using this
        have h2 := congrArg norm h1
        rw [norm_smul, Real.norm_of_nonneg hδn0.le, norm_torusBaseE0, mul_one, norm_zero] at h2; linarith
      have hu'_d : ‖u' - u_seam‖ ≤ (5 / 4 : ℝ) * η_s * (S1.δ k).1 j := by
        have htri := norm_add_le (u' - u_out) (u_out - u_seam); rw [sub_add_sub_cancel] at htri
        have h1 : ‖u' - u_out‖ = δ_n := by
          dsimp only [u']; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδn0.le, norm_torusBaseE0, mul_one]
        have h2 : δ_n ≤ η_s * (S1.δ k).1 j / 8 := min_le_right _ _
        linarith [huout_dist]
      exact ⟨u', hu'_ne, hu'_d, (hru_sub hu'_ball).1, (hru_sub hu'_ball).2⟩
    · exact ⟨u_out, heq, by linarith [huout_dist, mul_pos hηs0 hδj0], huout_ok.1, huout_ok.2⟩
  obtain ⟨u_out', huout'_ne, huout'_seam, huout'_half, huout'_ret⟩ := huout_ne_z
  obtain ⟨Ψ, y_arc, d_st, hd0, hΨa, hΨb, hstrip⟩ :=
    cdx25B_exists_smooth_retainedStrip (by norm_num : (0 : ℝ) < 1 / 2)
      ((S1.C k).size_pos (S1.δ k)) ((S1.C k).size_half (S1.δ k)) ((S1.C k).size_gap (S1.δ k))
      huout'_ne huout'_half hz_half huout'_ret hz_ret
  let B_st : Set (Euc 2) := {p | |p 0| ≤ 1 / 4 + d_st ∧ |p 1 - y_arc| ≤ d_st}
  have hBst_cpt : IsCompact B_st :=
    (isCompact_closedBall (0 : Euc 2) (1 / 4 + 2 * d_st + |y_arc|)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const))
      fun p hp => by
        rw [mem_closedBall_zero_iff]
        have h1 : |p 1| ≤ d_st + |y_arc| := by
          have := abs_add_le (p 1 - y_arc) y_arc; rw [sub_add_cancel] at this; linarith [hp.2]
        have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hle : ‖p‖ ≤ |p 0| + |p 1| := by
          nlinarith only [hsq, norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1), sq_abs (p 0), sq_abs (p 1)]
        linarith [hp.1]
  let Ret_open : Set (Euc 2) := {u | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖}
  have hRet_open : IsOpen Ret_open := by
    dsimp only [Ret_open]
    refine IsOpen.inter (s := {u : Euc 2 | ‖u‖ < 1 / 2}) (t := {u : Euc 2 | ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖})
      (isOpen_lt continuous_norm continuous_const) ?_
    change IsOpen {u : Euc 2 | ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖}
    rw [show {u : Euc 2 | ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖} =
        ⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m < ‖u - (S1.C k).u m‖} by ext u; simp]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  obtain ⟨ρ₀, hρ₀0, hρ₀_sub⟩ := Metric.isOpen_iff.mp hRet_open z_pole.1 ⟨hz_half, hz_ret⟩
  let ρ_max : ℝ := ρ₀ / 2
  let S_base : Set (Euc 2) := Metric.closedBall z_pole.1 ρ_max ∪ Ψ.toEquiv '' B_st
  have hSbase_cpt : IsCompact S_base :=
    (isCompact_closedBall _ _).union (hBst_cpt.image Ψ.contDiff_toFun.continuous)
  have hSbase_half : ∀ u ∈ S_base, ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖ := fun u hu => by
    rcases hu with hz | ⟨p, hp, rfl⟩
    · exact hρ₀_sub (Metric.closedBall_subset_ball (half_lt_self hρ₀0) hz)
    · exact hstrip p hp.1 hp.2
  have hSbase_ret : ∀ u ∈ S_base, ‖u‖ < 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖ := fun u hu =>
    ⟨(hSbase_half u hu).1.trans (by norm_num), (hSbase_half u hu).2⟩
  -- Closed obstacle `Z_base_obs` for `A_base` and `A_full`:
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ,
    Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core
  have hZM1_cl : IsClosed Z_M1 := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    dsimp only [Z_M1]; rw [Set.iUnion_union_distrib]
    exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  let Z_base_obs : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv ∪ Z_M1 ∪ Z_ext
  have hZbase_cl : IsClosed Z_base_obs :=
    (((Qv.Q.S.isClosed_obstacleW.union (bdyV2_v6StepDKbB_isClosed Qv)).union hZM1_cl).union hZext_cl)
  have hSbase_sub_retHalf : Φ_B '' (euc2ProdToEuc4 '' (S_base ×ˢ ClosedD2)) ⊆
      Φ_B '' (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ < 1 / 2 ∧
        ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2)) :=
    image_mono (image_mono (Set.prod_mono (fun u hu => ⟨(hSbase_half u hu).1, fun m => ((hSbase_half u hu).2 m).le⟩) subset_rfl))
  have hSbase_sub_ret : Φ_B '' (euc2ProdToEuc4 '' (S_base ×ˢ ClosedD2)) ⊆ S1.B.swarmRetainedBase S1.ρ k := by
    obtain ⟨_, _, hRet_img⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
    rw [← hRet_img]
    exact image_mono (image_mono (Set.prod_mono (fun u hu => ⟨(hSbase_ret u hu).1.le, fun m => ((hSbase_ret u hu).2 m).le⟩) subset_rfl))
  have hSbase_disj_Zbase : Disjoint (Φ_B '' (euc2ProdToEuc4 '' (S_base ×ˢ ClosedD2))) Z_base_obs := by
    have hsubS1 : S1.B.swarmRetainedBase S1.ρ k ⊆ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact subset_union_left
    have hW : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (stage3WhitneyObstacle P Qv.Q.S.F') :=
      (S1.T k).stage.toThickened.disjoint_K.mono_left hsubS1
    have hKbB : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v6StepDKbB Qv) :=
      ((hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans hCar)).mono_right
        (subset_union_right.trans (s24c_v0AllCapBdy_eq_union Qv).ge)
    have hM1 : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_M1 :=
      disjoint_iUnion_right.mpr fun m => sep.hM1_clear_retBase m k
    exact (((hW.union_right hKbB).union_right hM1).mono_left hSbase_sub_ret).union_right
      (hZext_retHalf.mono_left hSbase_sub_retHalf)
  obtain ⟨ε_base, V_base, hεb0, _, hVbase_open, hVbase_cd, hVbase_bij, hVbase_inj, hExt_base⟩ :=
    swP1Wire03_strict_exterior_room (S1 := S1) k hSbase_cpt hSbase_ret hZbase_cl hSbase_disj_Zbase (b := 1 / 8) (by norm_num)
  -- 3. Build `A_base` on `[R_3, R_4]` with `R_3 < R_4 < min (1 + min ε_base ε_cross) R_hi_cap`:
  let ε_top : ℝ := min (min ε_base ε_cross) (R_hi_cap - 1)
  have hεtop0 : 0 < ε_top := lt_min (lt_min hεb0 hεc0) (by linarith)
  let R_3 : ℝ := 1 + ε_top / 2
  let R_4 : ℝ := 1 + 3 * ε_top / 4
  let ρ_pole : ℝ := min ρ_max ρ_cap
  have hρpole0 : 0 < ρ_pole := lt_min (half_pos hρ₀0) hρcap
  let cut_out : ℝ := η_s * (S1.δ k).1 j / 4
  obtain ⟨a_exit, δ_out, A_base_euc, hδout0, ha_exit_ball, hExit_ball_sub, hBe_in, hBe_out, hBe_range⟩ :=
    sub24Prot_04A_euc_vertical_to_vertical_bridge Ψ y_arc (d := d_st) (ρ_pole := ρ_pole) (δ_loc := cut_out)
      (R_lo := R_3) (R_hi := R_4) hd0 hρpole0 (by dsimp only [cut_out]; positivity)
      (by dsimp only [R_3]; linarith) (by dsimp only [R_3, R_4]; linarith) flipW
  have hBe_in_Vbase : ∀ w ∈ cdx25B_annulus, A_base_euc.F w ∈ V_base ∧
      Φ_B (A_base_euc.F w) ∉ Z_base_obs ∪ ⋃ m, (S1.T m).stage.toThickened.thickening := fun w hw => by
    obtain ⟨hu, hr1, hr2⟩ := hBe_range w hw
    have huS : (euc4ToEuc2Prod (A_base_euc.F w)).1 ∈ S_base := by
      rcases hu with hp | hs
      · rw [hΨb] at hp; exact Or.inl (Metric.closedBall_subset_closedBall (min_le_left _ _) hp)
      · exact Or.inr hs
    have hεtop_b : ε_top ≤ ε_base := (min_le_left _ _).trans (min_le_left _ _)
    have h := hExt_base _ huS _ (by dsimp only [R_3] at hr1; linarith)
      (hr2.trans (by dsimp only [R_4]; linarith))
    rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] at h
    exact h
  let A_base : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_base_euc hVbase_open hVbase_cd hVbase_bij hVbase_inj
      (image_subset_iff.mpr fun w hw => (hBe_in_Vbase w hw).1)
  have hAbase_cl : IsClosed (A_base.F '' cdx25B_annulus) :=
    (cdx25B_annulus_compact.image_of_continuousOn (A_base.hcd.continuousOn.mono A_base.hSub)).isClosed
  have hAbase_disj_S1 : Disjoint (A_base.F '' cdx25B_annulus) (⋃ m, (S1.T m).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hm; exact (hBe_in_Vbase w hw).2 (Or.inr hm)
  have hAbase_disj_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (A_base.F '' cdx25B_annulus) :=
    hAbase_disj_S1.symm.mono_left (fun x hx => mem_iUnion.mpr ⟨k, by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hx⟩)⟩)
  have hAbase_disj_ret : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (A_base.F '' cdx25B_annulus) :=
    hAbase_disj_S1.symm.mono_left (fun x hx => mem_iUnion.mpr ⟨k, by rw [S1.stage1_thickening_eq]; exact Or.inl hx⟩)
  have ha_exit_Sbase : Metric.closedBall a_exit δ_out ⊆ S_base := fun u hu => by
    let n : Euc 2 := δ_out⁻¹ • tgReflY2D flipW (u - a_exit)
    have hn1 : ‖n‖ ≤ 1 := by
      dsimp only [n]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le), tgReflY2D_norm,
        inv_mul_le_iff₀ hδout0, mul_one]; simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨n, mem_closedBall_zero_iff.mpr hn1⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    have hm : handleToEuc4 q₀.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q₀
    have h1 := (hBe_range _ hm).1
    rw [hBe_in q₀, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have huq : a_exit + δ_out • tgReflY2D flipW n = u := by
      dsimp only [n]
      rw [map_smul, tgReflY2D_invol, smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
    rw [show q₀.1.2.1 = n from rfl, huq] at h1
    rcases h1 with hp | hs
    · rw [hΨb] at hp; exact Or.inl (Metric.closedBall_subset_closedBall (min_le_left _ _) hp)
    · exact Or.inr hs
  have ha_exit_seam : ‖a_exit - u_seam‖ < (3 / 2 : ℝ) * η_s * (S1.δ k).1 j := by
    have h1 : ‖a_exit - u_out'‖ < cut_out := by rw [← dist_eq_norm, ← hΨa]; exact Metric.mem_ball.mp ha_exit_ball
    have htri := norm_add_le (a_exit - u_out') (u_out' - u_seam); rw [sub_add_sub_cancel] at htri
    dsimp only [cut_out] at h1; linarith
  -- 4. Build `B_shell` on `a_tgt = sub24Prot_chordToAngle (collarQInv u_in)` avoiding `Z_ext ∪ A_base`:
  set q_in : Euc 2 := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_in
  have hqin_n : ‖q_in‖ = 1 / 4 + η_s / 8 := by
    have huin_j : ‖u_in - (S1.C k).u j‖ = (1 - η_s) * (S1.δ k).1 j := by
      dsimp only [u_in]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith [hηs2048, hδj0]), norm_torusBaseE0, mul_one]
    have hnq : ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_in‖ =
        (3 - ‖u_in - (S1.C k).u j‖ / (S1.δ k).1 j) / 8 :=
      sub24Prot_collarQInv_norm b_q hδj0 (by rw [huin_j]; nlinarith) (by rw [huin_j]; nlinarith)
    change ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_in‖ = _
    rw [hnq, huin_j]; field_simp [hδj0.ne']; ring
  let a_tgt : Euc 2 := sub24Prot_chordToAngle q_in
  have hatgt_b : |a_tgt 0| ≤ 7 / 16 ∧ |a_tgt 1| < 3 / 4 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    have hcb := sub24Prot_04C_chordToAngle_bounds (q := q_in) (by rw [hqin_n]; linarith)
    have hcoord : ∀ idx : Fin 2, |a_tgt idx| ≤ 7 / 16 := fun idx => by
      have hqi : |q_in idx| < 1 / 4 + 1 / 1024 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in idx).trans_lt (by rw [hqin_n]; linarith)
      have hq_abs : |q_in idx / 2| < 7 / 32 * (3 / 4) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hsin_gt : |q_in idx / 2| < Real.sin (7 / 32) := by
        have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 7 / 32); linarith
      have hpi := Real.pi_gt_three
      have harc : |Real.arcsin (q_in idx / 2)| < 7 / 32 := abs_lt.mpr ⟨by
        have h1 := Real.arcsin_lt_arcsin (x := Real.sin (-(7 / 32))) (y := q_in idx / 2)
          (Real.neg_one_le_sin _) (by rw [Real.sin_neg]; linarith [(abs_lt.mp hsin_gt).1])
          (by linarith [(abs_lt.mp hq_abs).2])
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1, by
        have h2 := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hq_abs).1])
          (abs_lt.mp hsin_gt).2 (Real.sin_le_one _)
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at h2⟩
      have hv : a_tgt idx = 2 * Real.arcsin (q_in idx / 2) := by fin_cases idx <;> rfl
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    refine ⟨hcoord 0, (hcoord 1).trans_lt (by norm_num), ?_⟩
    rw [hcb.2.2.1, hqin_n]; nlinarith only [hηs0]
  obtain ⟨K_ang, q_max, δ_max, hKang_cpt, hqm0, hδm0, hKang_good, hBridge_euc⟩ :=
    swP1Wire02_exitRim_to_targetAngle_euc4 isB sgn a_tgt hγ_lt hs_ne hs_le hstart_lo hstart_hi
      hatgt_b.1 hatgt_b.2.1 hatgt_b.2.2
  have hKang_clear : Disjoint (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
      (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1))) (Z_ext ∪ A_base.F '' cdx25B_annulus) := by
    have hsub : ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
        (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆
        (S1.t k).torusMap j '' modelPuncturedTorus4D := by
      rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      exact ⟨sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)),
        ⟨((θ, φ), ⟨v, hv⟩), ⟨(hKang_good a ha).2.2.1.le, trivial⟩,
          by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩, rfl⟩
    exact (hZext_tor.union_right hAbase_disj_tor).mono_left hsub
  obtain ⟨V_tor, ε_tor, hVtor_open, _, hVtor_cd, hVtor_bij, hVtor_inj, hεt0, _, hIn_Vtor, hDisj_tor⟩ :=
    swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom (sep := sep) hFull hClear k j hpar
      K_ang hKang_cpt (fun a ha => ⟨(hKang_good a ha).1, (hKang_good a ha).2.1⟩)
      (fun a ha => (hKang_good a ha).2.2.1) (fun a ha => (hKang_good a ha).2.2.2)
      (Z_ext ∪ A_base.F '' cdx25B_annulus) (hZext_cl.union hAbase_cl) hKang_clear
  -- Shrink `ε_cross` to `ε_cross'` also avoiding `A_base` on `B_cross × (1, 1 + ε_cross']`:
  let B_cross : Set (Euc 2) := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
  have hεc'_ex : ∃ ε_cross' : ℝ, 0 < ε_cross' ∧ ε_cross' ≤ ε_cross ∧
      ∀ u ∈ B_cross, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_cross' →
        Φ_B (euc2ProdToEuc4 (u, v)) ∉ A_base.F '' cdx25B_annulus := by
    let K_c : Set Euc4 := euc2ProdToEuc4 '' (B_cross ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKc_cpt : IsCompact K_c :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hOpen : IsOpen (V_B_own ∩ Φ_B ⁻¹' (A_base.F '' cdx25B_annulus)ᶜ) :=
      hVB_cd.continuousOn.isOpen_inter_preimage hVB_open hAbase_cl.isOpen_compl
    have hSub : K_c ⊆ V_B_own ∩ Φ_B ⁻¹' (A_base.F '' cdx25B_annulus)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have h1 := hCross_safe u hu ((1 + ε_cross / 2) • torusBaseE0)
        (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]; linarith)
        (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]; linarith)
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      have hVBm : euc2ProdToEuc4 (u, v) ∈ V_B_own := hCross_VB u hu v (by linarith)
      exact ⟨hVBm, fun hA => by
        by_cases huj : (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖
        · exact Set.disjoint_left.mp hAbase_disj_ret (by
            obtain ⟨_, _, hRet_img⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
            change (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ k
            rw [← hRet_img]; refine ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨?_, fun m => ?_⟩, hv⟩, rfl⟩, rfl⟩
            · have hd : ‖u - u_seam‖ ≤ 2 * η_s * (S1.δ k).1 j := by simpa [B_cross, Metric.mem_closedBall, dist_eq_norm] using hu
              have ht1 := norm_add_le (u - u_seam) u_seam; rw [sub_add_cancel] at ht1
              have ht2 := norm_add_le ((S1.C k).u j) ((S1.δ k).1 j • torusBaseE0)
              rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one] at ht2
              have hh := (S1.C k).size_half (S1.δ k) j
              nlinarith only [ht1, ht2, hd, hh, hηs2048, hδj0, norm_nonneg ((S1.C k).u j)]
            · by_cases hmj : m = j
              · subst hmj; exact huj
              · exact (h1.2.2.2.2.1 m hmj).le) hA
        · push Not at huj
          obtain ⟨_, hCol'⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hpar
          obtain ⟨_, hqhi, hiff, hceq⟩ := hCol' u v h1.2.2.1 h1.2.2.2.1 (by linarith)
          exact Set.disjoint_left.mp hAbase_disj_tor
            ⟨_, torusChordMap_mem_modelPuncturedTorus4D
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (hiff.mp huj).le)
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv1), hceq.symm⟩ hA⟩
    obtain ⟨r_A, hrA0, hrA_sub⟩ := hKc_cpt.exists_thickening_subset_open hOpen hSub
    refine ⟨min (r_A / 2) ε_cross, lt_min (half_pos hrA0) hεc0, min_le_right _ _, fun u hu v hv1 hv2 => ?_⟩
    have hvpos : 0 < ‖v‖ := by linarith
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hv₀1 : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    have hvd : ‖v - v₀‖ ≤ min (r_A / 2) ε_cross := by
      dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
    have hm : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_A K_c := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀),
        ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4],
        show ‖euc2ProdToEuc4 (0, v - v₀)‖ = ‖v - v₀‖ by
          have hs := swP1Wire03_norm_sq_euc2Prod 0 (v - v₀)
          rw [norm_zero, zero_pow two_ne_zero, zero_add] at hs
          nlinarith only [hs, norm_nonneg (v - v₀), norm_nonneg (euc2ProdToEuc4 (0, v - v₀))]]
      exact hvd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrA0))
    exact (hrA_sub hm).2
  obtain ⟨ε_cross', hεc'0, hεc'_le, hCross'_noAbase⟩ := hεc'_ex
  -- 5. Choose radial levels inside `(1, R_3]`, build `B_shell` + buffer `A_buf`, `A_link`, `A_base_thin`:
  let ε_sh : ℝ := min (min ε_tor ε_cross') (min (r_tor / 4) (R_3 - 1))
  have hεsh0 : 0 < ε_sh := lt_min (lt_min hεt0 hεc'0) (lt_min (by positivity) (by dsimp only [R_3]; linarith))
  let R_v : ℝ := 1 + 3 * ε_sh / 16
  let δ_r : ℝ := min (ε_sh / 32) δ_max
  have hδr0 : 0 < δ_r := lt_min (by positivity) hδm0
  let R_1a : ℝ := R_v + 2 * δ_r
  let R_1 : ℝ := 1 + 5 * ε_sh / 16
  let R_2 : ℝ := 1 + ε_sh / 2
  have hR1a_lt_R1 : R_1a < R_1 := by
    dsimp only [R_1a, R_1, R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _; linarith
  have hR1_lt_R2 : R_1 < R_2 := by dsimp only [R_1, R_2]; linarith
  have hR2_lt_R3 : R_2 < R_3 := by
    dsimp only [R_2]; have : ε_sh ≤ R_3 - 1 := (min_le_right _ _).trans (min_le_right _ _); linarith
  obtain ⟨A_euc0, hAe0_in, hAe0_out, hAe0_bd⟩ := hBridge_euc
    (R_v := R_v) (δ_r := δ_r) (q₁ := q_max)
    (by dsimp only [R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _; linarith)
    (by dsimp only [R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _
        have h1 : ε_sh ≤ R_3 - 1 := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : ε_top ≤ ε_cross := (min_le_left _ _).trans (min_le_right _ _)
        dsimp only [R_3] at h1; linarith)
    hδr0 (le_min (by dsimp only [R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _; linarith) (min_le_right _ _))
    hqm0 le_rfl
  let L_turn := swP1Wire02TurnFrame isB sgn q_max (δ_r / 8)
  have hLt_bij : Function.Bijective L_turn := by
    have h1 : q_max ≠ 0 := hqm0.ne'; have h2 : δ_r / 8 ≠ 0 := by positivity
    have hinj : Function.Injective L_turn := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h0 := congrArg (fun x : Euc 2 => x 0) hv; have h1' := congrArg (fun x : Euc 2 => x 1) hv
      have hs : (if sgn then (1 : ℝ) else -1) ≠ 0 := by cases sgn <;> norm_num
      have he0 : L_turn v 0 = if isB then ((if sgn then (1 : ℝ) else -1) * (δ_r / 8)) * v 1 else q_max * v 0 := by
        cases isB <;> cases sgn <;> simp [L_turn, swP1Wire02TurnFrame]
      have he1 : L_turn v 1 = if isB then q_max * v 0 else ((if sgn then (1 : ℝ) else -1) * (δ_r / 8)) * v 1 := by
        cases isB <;> cases sgn <;> simp [L_turn, swP1Wire02TurnFrame]
      rw [he0] at h0; rw [he1] at h1'; simp only [PiLp.zero_apply] at h0 h1'
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1'
        ext i; fin_cases i
        · exact (mul_eq_zero.mp h0).resolve_left h1
        · exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hs h2)
      · simp only [↓reduceIte] at h0 h1'
        ext i; fin_cases i
        · exact (mul_eq_zero.mp h1').resolve_left h1
        · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs h2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨A_buf, hBuf_in, hBuf_out, hBuf_bd⟩ := swP1Wire03_pureRadial_euc4 a_tgt L_turn hLt_bij
    (by dsimp only [R_1a, R_v]; linarith) hR1a_lt_R1
  have hBuf_in_K : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_buf.F z)).1 ∈ K_ang := fun z hz => by
    let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    have hq_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • q₀.1.1.1, q₀.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q₀
    have h1 := (hAe0_bd _ hq_mem).1
    rw [hAe0_out q₀, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    rw [(hBuf_bd z hz).1]; exact h1
  have hAe0_buf_disj : Disjoint (A_euc0.F '' cdx25B_openAnnulus) (A_buf.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    by_cases hgt : 1 < ‖(euc4ToEuc2Prod z₂).1‖
    · have h1 := (hAe0_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2
      have h2 := (hBuf_bd z₂ hz₂).2.2.2.2.1 hgt; rw [← hEq] at h1; linarith
    · have heq1 : ‖(euc4ToEuc2Prod z₂).1‖ = 1 := le_antisymm (not_lt.mp hgt) hz₂.1
      obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one heq1 hz₂.2.2
      have hq_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
        cdx25B2_param_mem (by norm_num) le_rfl q
      have hEq' : A_euc0.F z₁ = A_euc0.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) := by
        rw [← hEq, show euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) = handleToEuc4 q.1 by simp [handleToEuc4],
          hBuf_in q, hAe0_out q]
      have hz_eq := A_euc0.hinj ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩ hq_mem hEq'
      have hn := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hz_eq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one] at hn
      linarith [hz₁.2.1]
  let Z_allObs : Set M :=
    (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_M1 ∪ v6StepDKbB Qv ∪ Z_ext
  have hZallObs_cl : IsClosed Z_allObs :=
    ((((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun m =>
        (S1.T m).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union hZM1_cl).union (bdyV2_v6StepDKbB_isClosed Qv) |>.union hZext_cl
  have hTorAngle_in_thick : ∀ a ∈ K_ang, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sh →
      sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D := fun a ha v hv1 hv2 => by
    have hvpos : 0 < ‖v‖ := by linarith
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hv₀1 : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hm₀ : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v₀)) ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀1.le⟩), ⟨(hKang_good a ha).2.2.1.le, trivial⟩,
        by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩
    refine Metric.mem_thickening_iff.mpr ⟨sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v₀)), hm₀, ?_⟩
    rw [dist_eq_norm]
    have hdiff : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) - sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v₀)) =
        euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - v₀ 0)) • θ.1, ((1 / 4 : ℝ) * (v 1 - v₀ 1)) • φ.1) := by
      unfold sub24Prot_torAngleChart torusThickMap
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4, θ, φ] <;> ring
    have hsq : ‖sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) - sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v₀))‖ ^ 2 =
        (1 / 16 : ℝ) * ‖v - v₀‖ ^ 2 := by
      rw [hdiff, swP1Wire03_norm_sq_euc2Prod, norm_smul, norm_smul,
        mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
    have hvd : ‖v - v₀‖ ≤ ε_sh := by
      dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
    have hεrt : ε_sh ≤ r_tor / 4 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith only [hsq, hvd, hεrt, hrtor0, norm_nonneg (v - v₀),
      norm_nonneg (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) - sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v₀)))]
  have hTorAngle_cont : Continuous sub24Prot_torAngleChart := by
    have hrot : ∀ i : Fin 2, Continuous (fun w : Euc4 => rotAngle2D ((euc4ToEuc2Prod w).1 i) torusBaseE0) := fun i => by
      have hEq : (fun w : Euc4 => rotAngle2D ((euc4ToEuc2Prod w).1 i) torusBaseE0) =
          fun w => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos ((euc4ToEuc2Prod w).1 i), Real.sin ((euc4ToEuc2Prod w).1 i)] := by
        funext w; ext idx; fin_cases idx <;> simp [rotAngle2D_torusBaseE0]
      rw [hEq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun idx => by
        fin_cases idx
        · exact Real.continuous_cos.comp ((EuclideanSpace.proj i).continuous.comp euc4FstCLM.continuous)
        · exact Real.continuous_sin.comp ((EuclideanSpace.proj i).continuous.comp euc4FstCLM.continuous))
    unfold sub24Prot_torAngleChart torusThickMap
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))).smul (hrot 0)).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))).smul (hrot 1)))
  let V_eb : Set Euc4 :=
    V_tor ∩ {w : Euc4 | R_v - 2 * δ_r < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_1} ∩
      sub24Prot_torAngleChart ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D ∩
      (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ⁻¹' (Z_allObs ∪ A_base.F '' cdx25B_annulus)ᶜ)
  have hVeb_open : IsOpen V_eb := by
    have h1 : IsOpen (V_tor ∩ (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ⁻¹' (Z_allObs ∪ A_base.F '' cdx25B_annulus)ᶜ)) :=
      hVtor_cd.continuousOn.isOpen_inter_preimage hVtor_open (hZallObs_cl.union hAbase_cl).isOpen_compl
    have h2 : IsOpen ({w : Euc4 | R_v - 2 * δ_r < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_1} ∩
        sub24Prot_torAngleChart ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D) :=
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
        (Metric.isOpen_thickening.preimage hTorAngle_cont)
    convert h1.inter h2 using 1; ext w; simp only [V_eb, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
  have hK_clear_Zall : ∀ a ∈ K_ang, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_tor →
      ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (euc2ProdToEuc4 (a, v)) ∉ Z_allObs ∪ A_base.F '' cdx25B_annulus := by
    intro a ha v hv1 hv2 hbad
    have hm : ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (euc2ProdToEuc4 (a, v)) ∈
        ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
          (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})) :=
      ⟨euc2ProdToEuc4 (a, v), ⟨(a, v), ⟨ha, hv1, hv2⟩, rfl⟩, rfl⟩
    refine Set.disjoint_left.mp hDisj_tor hm ?_
    rcases hbad with (((((hS1 | hW) | hM1) | hK) | hZ) | hA)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hS1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
    · rcases mem_iUnion.mp hM1 with ⟨m, hm'⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hm'.imp_right Or.inr⟩)))
    · exact Or.inl (Or.inr hK)
    · exact Or.inr (Or.inl hZ)
    · exact Or.inr (Or.inr hA)
  have hRoom_eb : ∀ q : attachingRegion, A_buf.F (handleToEuc4 q.1) ∈ V_eb := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hε_le : R_1 ≤ 1 + ε_tor := by have : ε_sh ≤ ε_tor := (min_le_left _ _).trans (min_le_left _ _); dsimp only [R_1]; linarith
    have hε_sh_le : R_1 ≤ 1 + ε_sh := by dsimp only [R_1]; linarith
    have hR1a_1 : 1 < R_1a := by dsimp only [R_1a, R_v]; linarith
    have hnv : ‖(euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2‖ = R_1a := by
      rw [hBuf_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine ⟨⟨⟨?_, by rw [hnv]; dsimp only [R_1a]; linarith, by rw [hnv]; exact hR1a_lt_R1⟩, ?_⟩, ?_⟩
    · have h1 := hIn_Vtor _ (hBuf_in_K _ hm) (euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2 (by rw [hnv]; linarith)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · have h1 := hTorAngle_in_thick _ (hBuf_in_K _ hm) (euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2
        (by rw [hnv]; exact hR1a_1) (by rw [hnv]; linarith)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · have h1 := hK_clear_Zall _ (hBuf_in_K _ hm) (euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2
        (by rw [hnv]; exact hR1a_1) (by rw [hnv]; linarith)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_sub, hAe_subO⟩ := cdx25B2_join_annuli A_euc0 A_buf hVeb_open
    (fun q => by rw [hAe0_out q, hBuf_in q]) hAe0_buf_disj hRoom_eb
  have hAe_sub_Vtor : A_euc.F '' cdx25B_annulus ⊆ V_tor := by
    have hε_le : R_1 ≤ 1 + ε_tor := by have : ε_sh ≤ ε_tor := (min_le_left _ _).trans (min_le_left _ _); dsimp only [R_1]; linarith
    rintro w hw; rcases hAe_sub hw with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₂, hz₂, rfl⟩
    · have h1 := hIn_Vtor _ (hAe0_bd z₁ hz₁).1 _ ((hAe0_bd z₁ hz₁).2.2.trans (hR1a_lt_R1.le.trans hε_le))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.1.1.1
    · have h1 := hIn_Vtor _ (hBuf_in_K z₂ hz₂) _ ((hBuf_bd z₂ hz₂).2.2.2.1.trans hε_le)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  have hAe_open_lt : ∀ z ∈ cdx25B_openAnnulus, ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ < R_1 := fun z hz => by
    rcases hAe_subO ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hAe0_bd z₁ hz₁).2.2.trans_lt hR1a_lt_R1
    · exact hV.1.1.2.2
    · rw [← hEq]; exact (hBuf_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩).2.2.2.2.2 hz₂
  have hAe_sub_thick : ∀ z ∈ cdx25B_annulus, sub24Prot_torAngleChart (A_euc.F z) ∈ Metric.thickening r_tor modelPuncturedTorus4D := fun z hz => by
    have hRv_lo : 1 < R_v - 2 * δ_r := by dsimp only [R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _; linarith
    have hR1_sh : R_1 ≤ 1 + ε_sh := by dsimp only [R_1]; linarith
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; have h1 := hTorAngle_in_thick _ (hAe0_bd z₁ hz₁).1 _ (hRv_lo.trans_le (hAe0_bd z₁ hz₁).2.1)
        ((hAe0_bd z₁ hz₁).2.2.trans (hR1a_lt_R1.le.trans hR1_sh))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.1.2
    · rw [← hEq]; have h1 := hTorAngle_in_thick _ (hBuf_in_K z₂ hz₂) _ ((by dsimp only [R_1a, R_v]; linarith : 1 < R_1a).trans_le (hBuf_bd z₂ hz₂).2.2.1)
        ((hBuf_bd z₂ hz₂).2.2.2.1.trans hR1_sh)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  let B_shell : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc hVtor_open hVtor_cd hVtor_bij hVtor_inj hAe_sub_Vtor
  have hBshell_clear : Disjoint (B_shell.F '' cdx25B_annulus) (Z_allObs ∪ A_base.F '' cdx25B_annulus) := by
    have hRv_lo : 1 < R_v - 2 * δ_r := by dsimp only [R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _; linarith
    have hε_le : R_1 ≤ 1 + ε_tor := by have : ε_sh ≤ ε_tor := (min_le_left _ _).trans (min_le_left _ _); dsimp only [R_1]; linarith
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    change ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (A_euc.F z) ∉ Z_allObs ∪ A_base.F '' cdx25B_annulus
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; have h1 := hK_clear_Zall _ (hAe0_bd z₁ hz₁).1 _ (hRv_lo.trans_le (hAe0_bd z₁ hz₁).2.1)
        ((hAe0_bd z₁ hz₁).2.2.trans (hR1a_lt_R1.le.trans hε_le))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.2
    · rw [← hEq]; have h1 := hK_clear_Zall _ (hBuf_in_K z₂ hz₂) _ ((by dsimp only [R_1a, R_v]; linarith : 1 < R_1a).trans_le (hBuf_bd z₂ hz₂).2.2.1)
        ((hBuf_bd z₂ hz₂).2.2.2.1.trans hε_le)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  let eLt : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L_turn.toLinearMap hLt_bij).toContinuousLinearEquiv
  let ψ₁ : Euc 2 → Euc 2 := fun n =>
    (S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q (swP1Wire03AngleToChord (a_tgt + L_turn n))
  let ψ₁_inv : Euc 2 → Euc 2 := fun u =>
    eLt.symm (sub24Prot_chordToAngle (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u) - a_tgt)
  have hψ₁_0 : ψ₁ 0 = u_in := by
    dsimp only [ψ₁]; rw [map_zero, add_zero]
    have hq0 : |q_in 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 0).trans (by rw [hqin_n]; linarith)
    have hq1 : |q_in 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 1).trans (by rw [hqin_n]; linarith)
    rw [swP1Wire03_angleToChord_chordToAngle hq0 hq1]
    have huin_j : ‖u_in - (S1.C k).u j‖ = (1 - η_s) * (S1.δ k).1 j := by
      dsimp only [u_in]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith [hηs2048, hδj0]), norm_torusBaseE0, mul_one]
    exact sub24Prot_collarQInv_rightInv b_q hδj0 (by rw [huin_j]; nlinarith) (by rw [huin_j]; nlinarith)
  have hψ₁_U : ∃ r_p : ℝ, 0 < r_p ∧ ContDiffOn ℝ ∞ ψ₁ (Metric.ball 0 r_p) ∧
      Function.Bijective (fderiv ℝ ψ₁ 0) ∧
      ∀ n ∈ Metric.ball 0 r_p,
        |(a_tgt + L_turn n) 0| < Real.pi / 2 ∧ |(a_tgt + L_turn n) 1| < Real.pi / 2 ∧
        (1 / 4 - 1 / 1024 : ℝ) < ‖swP1Wire03AngleToChord (a_tgt + L_turn n)‖ ∧
        ‖swP1Wire03AngleToChord (a_tgt + L_turn n)‖ < 1 / 4 + 1 / 1024 ∧
        ψ₁ n ∈ Metric.ball u_seam (2 * η_s * (S1.δ k).1 j) := by
    have hA2C_cd : ContDiff ℝ ∞ swP1Wire03AngleToChord := by
      have hEq : swP1Wire03AngleToChord = fun a =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.sin (a 0 / 2), 2 * Real.sin (a 1 / 2)] := by
        funext a; ext i; fin_cases i <;> rfl
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiff_const.mul (Real.contDiff_sin.comp (((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff).div_const 2))
      · exact contDiff_const.mul (Real.contDiff_sin.comp (((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff).div_const 2))
    let q_fn : Euc 2 → Euc 2 := fun n => swP1Wire03AngleToChord (a_tgt + L_turn n)
    have hqfn_cd : ContDiff ℝ ∞ q_fn := hA2C_cd.comp (contDiff_const.add L_turn.contDiff)
    have hqfn_0 : q_fn 0 = q_in := by
      dsimp only [q_fn]; rw [map_zero, add_zero]
      exact swP1Wire03_angleToChord_chordToAngle
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 0).trans (by rw [hqin_n]; linarith))
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 1).trans (by rw [hqin_n]; linarith))
    let O_n : Set (Euc 2) := {n | |(a_tgt + L_turn n) 0| < Real.pi / 2 ∧ |(a_tgt + L_turn n) 1| < Real.pi / 2 ∧
      (1 / 4 - 1 / 1024 : ℝ) < ‖q_fn n‖ ∧ ‖q_fn n‖ < 1 / 4 + 1 / 1024}
    have hOn_open : IsOpen O_n := by
      have ha_cont : Continuous (fun n => a_tgt + L_turn n) := continuous_const.add L_turn.continuous
      exact (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp ha_cont).abs continuous_const).inter
        ((isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp ha_cont).abs continuous_const).inter
          ((isOpen_lt continuous_const hqfn_cd.continuous.norm).inter
            (isOpen_lt hqfn_cd.continuous.norm continuous_const)))
    have hpi := Real.pi_gt_three
    have h0_On : (0 : Euc 2) ∈ O_n := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_zero, add_zero]; linarith [hatgt_b.1]
      · rw [map_zero, add_zero]; linarith [hatgt_b.2.1]
      · rw [hqfn_0, hqin_n]; linarith
      · rw [hqfn_0, hqin_n]; linarith
    have hψ_cd_On : ContDiffOn ℝ ∞ ψ₁ O_n := by
      intro n hn
      have hqne : q_fn n ≠ 0 := by intro h; have := hn.2.2.1; rw [h, norm_zero] at this; linarith
      have hq_n_cd : ContDiffAt ℝ ∞ (fun x => ‖q_fn x‖) n :=
        (contDiffAt_norm (𝕜 := ℝ) hqne).comp n hqfn_cd.contDiffAt
      have hsc_cd : ContDiffAt ℝ ∞ (fun x => (3 - 8 * ‖q_fn x‖) * ‖q_fn x‖⁻¹) n :=
        (contDiffAt_const.sub (contDiffAt_const.mul hq_n_cd)).mul (hq_n_cd.inv (norm_ne_zero_iff.mpr hqne))
      have hsw_cd : ContDiffAt ℝ ∞ (fun x => swarmNeckU b_q (q_fn x)) n :=
        (tgReflX2D b_q).contDiff.contDiffAt.comp n (hsc_cd.smul hqfn_cd.contDiffAt)
      exact (contDiffAt_const.add (hsw_cd.const_smul ((S1.δ k).1 j))).contDiffWithinAt
    have hO2 : IsOpen (O_n ∩ ψ₁ ⁻¹' Metric.ball u_seam (2 * η_s * (S1.δ k).1 j)) :=
      hψ_cd_On.continuousOn.isOpen_inter_preimage hOn_open Metric.isOpen_ball
    have h0_O2 : (0 : Euc 2) ∈ O_n ∩ ψ₁ ⁻¹' Metric.ball u_seam (2 * η_s * (S1.δ k).1 j) :=
      ⟨h0_On, by rw [mem_preimage, hψ₁_0, Metric.mem_ball, dist_eq_norm, huin_dist]; nlinarith⟩
    obtain ⟨r_p, hrp0, hrp_sub⟩ := Metric.isOpen_iff.mp hO2 0 h0_O2
    have hψinv_at : ContDiffAt ℝ ∞ ψ₁_inv u_in := by
      have huin_j : ‖u_in - (S1.C k).u j‖ = (1 - η_s) * (S1.δ k).1 j := by
        dsimp only [u_in]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith [hηs2048, hδj0]), norm_torusBaseE0, mul_one]
      let w_fn : Euc 2 → Euc 2 := fun u => ((S1.δ k).1 j)⁻¹ • (u - (S1.C k).u j)
      have hw_cd : ContDiffAt ℝ ∞ w_fn u_in := (contDiffAt_id.sub contDiffAt_const).const_smul ((S1.δ k).1 j)⁻¹
      have hw_ne : w_fn u_in ≠ 0 := by
        intro h; have := congrArg norm h
        rw [norm_zero] at this; dsimp only [w_fn] at this
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδj0.le), huin_j] at this
        have hpos : 0 < ((S1.δ k).1 j)⁻¹ * ((1 - η_s) * (S1.δ k).1 j) :=
          mul_pos (inv_pos.mpr hδj0) (mul_pos (by linarith) hδj0)
        linarith
      have hwn_cd : ContDiffAt ℝ ∞ (fun u => ‖w_fn u‖) u_in := (contDiffAt_norm (𝕜 := ℝ) hw_ne).comp u_in hw_cd
      have hqinv_cd : ContDiffAt ℝ ∞ (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j)) u_in :=
        (((contDiffAt_const.sub hwn_cd).div_const 8).mul (hwn_cd.inv (norm_ne_zero_iff.mpr hw_ne))).smul
          ((tgReflX2D b_q).contDiff.contDiffAt.comp u_in hw_cd)
      have hca_cd : ContDiffAt ℝ ∞ sub24Prot_chordToAngle q_in := by
        have hEq : sub24Prot_chordToAngle = fun q =>
            (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.arcsin (q 0 / 2), 2 * Real.arcsin (q 1 / 2)] := by
          funext q; ext i; fin_cases i <;> rfl
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp q_in
          (contDiffAt_pi.mpr fun i => ?_)
        have hi : |q_in i / 2| < 1 := by
          have h1 : |q_in i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in i).trans_lt (by rw [hqin_n]; linarith)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have hpr : ContDiffAt ℝ ∞ (fun q : Euc 2 => q i / 2) q_in :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.div_const 2
        have harc1 : ContDiffAt ℝ ∞ (fun q : Euc 2 => Real.arcsin (q i / 2)) q_in :=
          (Real.contDiffAt_arcsin (n := ∞) (abs_lt.mp hi).1.ne' (abs_lt.mp hi).2.ne).comp
            (f := fun q : Euc 2 => q i / 2) (g := Real.arcsin) q_in hpr
        have harc : ContDiffAt ℝ ∞ (fun q : Euc 2 => 2 * Real.arcsin (q i / 2)) q_in :=
          contDiffAt_const.mul harc1
        fin_cases i <;> exact harc
      exact eLt.symm.toContinuousLinearMap.contDiff.contDiffAt.comp _
        ((hca_cd.comp u_in hqinv_cd).sub contDiffAt_const)
    have hLeft_ev : ψ₁_inv ∘ ψ₁ =ᶠ[𝓝 0] id := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrp0)) fun n hn => ?_
      have hO := (hrp_sub hn).1
      have hqn_pos : 0 < ‖q_fn n‖ := by linarith [hO.2.2.1]
      have hqn_lt : ‖q_fn n‖ < 3 / 8 := by linarith [hO.2.2.2]
      have hqinv_eq : sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) (ψ₁ n) = q_fn n := by
        dsimp only [ψ₁, sub24Prot_collarQInv]
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδj0.ne', one_smul]
        have hns : ‖swarmNeckU b_q (q_fn n)‖ = 3 - 8 * ‖q_fn n‖ := by
          unfold swarmNeckU; rw [tgReflX2D_norm, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqn_pos.le)),
            mul_assoc, inv_mul_cancel₀ hqn_pos.ne', mul_one]
        rw [hns]; unfold swarmNeckU
        rw [tgReflX2D_invol, smul_smul]
        have hcoef : (3 - (3 - 8 * ‖q_fn n‖)) / 8 * (3 - 8 * ‖q_fn n‖)⁻¹ * ((3 - 8 * ‖q_fn n‖) * ‖q_fn n‖⁻¹) = 1 := by
          have h1 : 3 - 8 * ‖q_fn n‖ ≠ 0 := by linarith
          field_simp [h1, hqn_pos.ne']; ring
        rw [hcoef, one_smul]
      have hca_eq : sub24Prot_chordToAngle (q_fn n) = a_tgt + L_turn n := by
        ext i; fin_cases i
        · change 2 * Real.arcsin (2 * Real.sin ((a_tgt + L_turn n) 0 / 2) / 2) = (a_tgt + L_turn n) 0
          rw [show 2 * Real.sin ((a_tgt + L_turn n) 0 / 2) / 2 = Real.sin ((a_tgt + L_turn n) 0 / 2) by ring,
            Real.arcsin_sin (by linarith [(abs_lt.mp hO.1).1]) (by linarith [(abs_lt.mp hO.1).2])]; ring
        · change 2 * Real.arcsin (2 * Real.sin ((a_tgt + L_turn n) 1 / 2) / 2) = (a_tgt + L_turn n) 1
          rw [show 2 * Real.sin ((a_tgt + L_turn n) 1 / 2) / 2 = Real.sin ((a_tgt + L_turn n) 1 / 2) by ring,
            Real.arcsin_sin (by linarith [(abs_lt.mp hO.2.1).1]) (by linarith [(abs_lt.mp hO.2.1).2])]; ring
      change ψ₁_inv (ψ₁ n) = n
      dsimp only [ψ₁_inv]; rw [hqinv_eq, hca_eq, add_sub_cancel_left]
      exact eLt.symm_apply_apply n
    have hψ₁_at : DifferentiableAt ℝ ψ₁ 0 :=
      (hψ_cd_On.contDiffAt (hOn_open.mem_nhds h0_On)).differentiableAt (by simp)
    have hψinv_diff : DifferentiableAt ℝ ψ₁_inv (ψ₁ 0) := by
      rw [hψ₁_0]; exact hψinv_at.differentiableAt (by simp)
    have hcomp : (fderiv ℝ ψ₁_inv (ψ₁ 0)).comp (fderiv ℝ ψ₁ 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp 0 hψinv_diff hψ₁_at, hLeft_ev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ ψ₁ 0) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hv, h2]
    exact ⟨r_p, hrp0, hψ_cd_On.mono (fun n hn => (hrp_sub hn).1),
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩,
      fun n hn => ⟨(hrp_sub hn).1.1, (hrp_sub hn).1.2.1, (hrp_sub hn).1.2.2.1, (hrp_sub hn).1.2.2.2, (hrp_sub hn).2⟩⟩
  obtain ⟨r_p, hrp0, hψ₁_cd, hψ₁_bij, hψ₁_good⟩ := hψ₁_U
  -- 6. Build `A_lin` (`R_1 → R_12`), `A_gl` (`R_12 → R_15`), `A_cr` (`R_15 → R_2`), `A_ri` (`R_2 → R_3`) in `Euc4`:
  obtain ⟨ε_lin, C_lin, hεlin0, hClin0, hLin⟩ :=
    sub24Prot_04E_linearize_2d_frame_annulus Metric.isOpen_ball (Metric.mem_ball_self hrp0) hψ₁_cd hψ₁_bij false
  have hflip_bij : Function.Bijective (tgReflY2D flipW) :=
    Function.bijective_iff_has_inverse.mpr ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
  obtain ⟨b_pole, C_gl, hCgl1, hGL⟩ :=
    sub24Prot_04E_gl2_reframe_annulus u_in (fderiv ℝ ψ₁ 0) (tgReflY2D flipW)
      hψ₁_bij hflip_bij
  let r_room : ℝ := min (η_s * (S1.δ k).1 j / 4) (δ_out / 2)
  have hrroom0 : 0 < r_room := lt_min (by positivity) (half_pos hδout0)
  let lam₁ : ℝ := min (min 1 (r_p / 2)) (min ε_lin (min (r_room / (2 * C_lin)) (r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1)))))
  have hlam₁0 : 0 < lam₁ := lt_min (lt_min zero_lt_one (half_pos hrp0))
    (lt_min hεlin0 (lt_min (by positivity) (by positivity)))
  have hlam₁_le_one : lam₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  let lam₂ : ℝ := min (r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1))) (r_room / 2)
  have hlam₂0 : 0 < lam₂ := lt_min (by positivity) (half_pos hrroom0)
  have hlam₂_le_δ : lam₂ ≤ δ_out :=
    ((min_le_right _ _).trans ((half_le_self hrroom0.le).trans (min_le_right _ _))).trans (half_le_self hδout0.le)
  have hlam₂_lt_δ : lam₂ < δ_out :=
    (min_le_right _ _).trans_lt ((half_lt_self hrroom0).trans_le ((min_le_right _ _).trans (half_le_self hδout0.le)))
  let R_12 : ℝ := R_1 + (R_2 - R_1) / 3
  let R_15 : ℝ := R_1 + 2 * (R_2 - R_1) / 3
  have hR1_12 : R_1 < R_12 := by dsimp only [R_12]; linarith
  have hR12_15 : R_12 < R_15 := by dsimp only [R_12, R_15]; linarith
  have hR15_2 : R_15 < R_2 := by dsimp only [R_15]; linarith
  obtain ⟨A_lin, hLin_in, hLin_out, hLin_bd⟩ := hLin hlam₁0 ((min_le_right _ _).trans (min_le_left _ _))
    (by dsimp only [R_1, R_v]; linarith) hR1_12
  obtain ⟨A_gl, hGL_in, hGL_out, hGL_bd⟩ := hGL hlam₁0 hlam₂0 (by dsimp only [R_12, R_1, R_2]; linarith [hR1_lt_R2, hεsh0]) hR12_15
  let L_cr : Euc 2 →L[ℝ] Euc 2 := lam₂ • ((tgReflY2D flipW).comp (tgReflX2D b_pole))
  have hLcr_bij : Function.Bijective L_cr := by
    let L_cr_inv : Euc 2 →L[ℝ] Euc 2 := lam₂⁻¹ • ((tgReflX2D b_pole).comp (tgReflY2D flipW))
    refine Function.bijective_iff_has_inverse.mpr ⟨L_cr_inv, fun v => ?_, fun v => ?_⟩
    · change lam₂⁻¹ • tgReflX2D b_pole (tgReflY2D flipW (lam₂ • tgReflY2D flipW (tgReflX2D b_pole v))) = v
      rw [map_smul, map_smul, tgReflY2D_invol, tgReflX2D_invol, smul_smul, inv_mul_cancel₀ hlam₂0.ne', one_smul]
    · change lam₂ • tgReflY2D flipW (tgReflX2D b_pole (lam₂⁻¹ • tgReflX2D b_pole (tgReflY2D flipW v))) = v
      rw [map_smul, map_smul, tgReflX2D_invol, tgReflY2D_invol, smul_smul, mul_inv_cancel₀ hlam₂0.ne', one_smul]
  obtain ⟨A_cr, hCr_in, hCr_out, hCr_bd⟩ := swP1Wire02_straightSlide_euc4 u_in a_exit
    L_cr hLcr_bij (by dsimp only [R_15, R_1, R_2]; linarith [hR1_lt_R2, hεsh0]) hR15_2
  obtain ⟨A_ri, hRi_in, hRi_out, hRi_bd⟩ := swP1Wire02_straightSlide_euc4 a_exit a_exit
    L_cr hLcr_bij (by dsimp only [R_2]; linarith) hR2_lt_R3
  have hLcr_norm : ‖L_cr‖ ≤ lam₂ :=
    ContinuousLinearMap.opNorm_le_bound _ hlam₂0.le fun v => by
      simp only [L_cr, smul_apply, ContinuousLinearMap.comp_apply,
        norm_smul, Real.norm_of_nonneg hlam₂0.le, tgReflY2D_norm, tgReflX2D_norm, le_refl]
  have hInBcross_of_uin : ∀ u : Euc 2, ‖u - u_in‖ < r_room → u ∈ Metric.ball u_seam (2 * η_s * (S1.δ k).1 j) := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri := norm_add_le (u - u_in) (u_in - u_seam); rw [sub_add_sub_cancel] at htri
    have hr : r_room ≤ η_s * (S1.δ k).1 j / 4 := min_le_left _ _
    linarith [huin_dist]
  have hInBcross_of_cr : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_cr.F z)).1 ∈ B_cross := fun z hz => by
    obtain ⟨t, ht, hdist⟩ := (hCr_bd z hz).1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri1 := norm_add_le ((euc4ToEuc2Prod (A_cr.F z)).1 - ((1 - t) • u_in + t • a_exit))
      (((1 - t) • u_in + t • a_exit) - u_seam)
    rw [sub_add_sub_cancel] at htri1
    have hconv : ((1 - t) • u_in + t • a_exit) - u_seam = (1 - t) • (u_in - u_seam) + t • (a_exit - u_seam) := by module
    have htri2 := norm_add_le ((1 - t) • (u_in - u_seam)) (t • (a_exit - u_seam))
    rw [← hconv, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1, huin_dist] at htri2
    have h1 : (1 - t) * (η_s * (S1.δ k).1 j) + t * ‖a_exit - u_seam‖ ≤ (3 / 2 : ℝ) * η_s * (S1.δ k).1 j := by
      nlinarith only [ht.1, ht.2, ha_exit_seam, mul_pos hηs0 hδj0]
    have h2 : lam₂ ≤ η_s * (S1.δ k).1 j / 4 := (min_le_right _ _).trans ((half_le_self hrroom0.le).trans (min_le_left _ _))
    linarith [hdist.trans hLcr_norm]
  have hInBallExit_of_ri : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_ri.F z)).1 ∈ Metric.ball a_exit δ_out := fun z hz => by
    obtain ⟨t, _, hdist⟩ := (hRi_bd z hz).1
    rw [show (1 - t) • a_exit + t • a_exit = a_exit by module] at hdist
    rw [Metric.mem_ball, dist_eq_norm]; exact (hdist.trans hLcr_norm).trans_lt hlam₂_lt_δ
  have hCgl_bd : max lam₁ lam₂ * (C_gl * ‖fderiv ℝ ψ₁ 0‖) < r_room := by
    have h1 : lam₁ * (C_gl * ‖fderiv ℝ ψ₁ 0‖) < r_room := by
      have hla : lam₁ ≤ r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hpos : 0 < 2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hla
      nlinarith only [hmul, hlam₁0, hCgl1, hrroom0]
    have h2 : lam₂ * (C_gl * ‖fderiv ℝ ψ₁ 0‖) < r_room := by
      have hlb : lam₂ ≤ r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1)) := min_le_left _ _
      have hpos : 0 < 2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hlb
      nlinarith only [hmul, hlam₂0, hCgl1, hrroom0]
    rcases le_total lam₁ lam₂ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hClin_bd : C_lin * lam₁ < r_room := by
    have hla : lam₁ ≤ r_room / (2 * C_lin) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_lin)).mp hla
    linarith
  obtain ⟨A_lg, hLG_in, hLG_out, hLG_sub, _, hLG_bd⟩ := swP1Wire03_join_euc_vertical A_lin A_gl
    Metric.isOpen_ball (fun q => by rw [hLin_out q, hGL_in q]; simp [hψ₁_0])
    (fun z hz => (hLin_bd z hz).2) (fun z hz => (hGL_bd z hz).2)
    (fun q => by
      have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
        simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
      exact hInBcross_of_uin _ ((hGL_bd _ hm).1.trans_lt hCgl_bd))
    hR1_12 hR12_15
  obtain ⟨A_low, hLow_in, hLow_out, hLow_sub, _, hLow_bd⟩ := swP1Wire03_join_euc_vertical A_lg A_cr
    Metric.isOpen_ball (fun q => by rw [hLG_out q, hGL_out q, hCr_in q]; simp [L_cr])
    hLG_bd (fun z hz => (hCr_bd z hz).2)
    (fun q => hInBcross_of_uin _ (by
      rw [hCr_in q, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
      exact (hLcr_norm |> fun h => (L_cr.le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp q.1.2.2)).trans h)).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hrroom0))))
    (hR1_12.trans hR12_15) hR15_2
  obtain ⟨A_link_euc, hLk_in, hLk_out, hLk_sub, hLk_subO, hLk_bd⟩ := swP1Wire03_join_euc_vertical A_low A_ri
    Metric.isOpen_ball (fun q => by rw [hLow_out q, hCr_out q, hRi_in q])
    hLow_bd (fun z hz => (hRi_bd z hz).2)
    (fun q => by
      have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
        simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
      exact hInBallExit_of_ri _ hm)
    ((hR1_12.trans hR12_15).trans hR15_2) hR2_lt_R3
  have hLow_in_Bcross : ∀ w ∈ A_low.F '' cdx25B_annulus,
      (euc4ToEuc2Prod w).1 ∈ B_cross ∧ R_1 ≤ ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ R_2 := by
    rintro w ⟨z, hz, rfl⟩
    refine ⟨?_, (hLow_bd z hz).1, (hLow_bd z hz).2.1⟩
    rcases hLow_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]
      rcases hLG_sub ⟨z₁, hz₁, rfl⟩ with (⟨w₁, hw₁, hEq1⟩ | hV1) | ⟨w₂, hw₂, hEq2⟩
      · rw [← hEq1]; exact Metric.ball_subset_closedBall (hInBcross_of_uin _ (by rw [← hψ₁_0]; exact (hLin_bd w₁ hw₁).1.trans_lt hClin_bd))
      · exact Metric.ball_subset_closedBall hV1.1
      · rw [← hEq2]; exact Metric.ball_subset_closedBall (hInBcross_of_uin _ ((hGL_bd w₂ hw₂).1.trans_lt hCgl_bd))
    · exact Metric.ball_subset_closedBall hV.1
    · rw [← hEq]; exact hInBcross_of_cr z₂ hz₂
  have hBallExit_sub_Bcross : Metric.ball a_exit δ_out ⊆ B_cross := fun u hu => by
    have h1 : u ∈ Metric.ball u_out' cut_out := by
      rw [← hΨa]; exact hExit_ball_sub (Metric.ball_subset_closedBall hu)
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri := norm_add_le (u - u_out') (u_out' - u_seam); rw [sub_add_sub_cancel] at htri
    dsimp only [cut_out] at h1; nlinarith [mul_pos hηs0 hδj0]
  have hLk_in_Bcross : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_link_euc.F z)).1 ∈ B_cross ∧
      1 < ‖(euc4ToEuc2Prod (A_link_euc.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_link_euc.F z)).2‖ ≤ 1 + ε_cross := fun z hz => by
    have hR1_1 : 1 < R_1 := by dsimp only [R_1, R_v]; linarith
    have hεtop_c : ε_top ≤ ε_cross := (min_le_left _ _).trans (min_le_right _ _)
    have hR3_ec : R_3 ≤ 1 + ε_cross := by dsimp only [R_3]; linarith
    refine ⟨?_, hR1_1.trans_le (hLk_bd z hz).1, (hLk_bd z hz).2.1.trans hR3_ec⟩
    rcases hLk_sub ⟨z, hz, rfl⟩ with (h1 | hV) | ⟨z₂, hz₂, hEq⟩
    · exact (hLow_in_Bcross _ h1).1
    · exact hBallExit_sub_Bcross hV.1
    · rw [← hEq]; exact hBallExit_sub_Bcross (hInBallExit_of_ri z₂ hz₂)
  have hLk_sub_VB : A_link_euc.F '' cdx25B_annulus ⊆ V_B_own := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hu, hv1, hv2⟩ := hLk_in_Bcross z hz
    have h := (hCross_safe _ hu _ hv1 hv2).1
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
  let A_link : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_link_euc hVB_open hVB_cd hVB_bij hVB_inj hLk_sub_VB
  -- 7. Precompose `B_shell` & `A_base` and join `B_thin + A_link + A_base_thin`:
  obtain ⟨B_thin, hBt_in, hBt_out, hBt_sub, hBt_subO⟩ :=
    swP1Wire03_precomp_scale_refl B_shell hlam₁0 hlam₁_le_one true
  obtain ⟨A_base_thin, hAbt_in, hAbt_out, hAbt_sub, _⟩ :=
    swP1Wire03_precomp_scale_refl A_base (div_pos hlam₂0 hδout0) ((div_le_one hδout0).mpr hlam₂_le_δ) b_pole
  have hReflX_true : ∀ v : Euc 2, tgReflX2D true v = v := fun v => by
    ext i; fin_cases i <;> simp [tgReflX2D]
  have hSeam12 : ∀ q : attachingRegion,
      B_thin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_link.F (handleToEuc4 q.1) := fun q => by
    rw [hBt_out q]
    change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, lam₁ • tgReflX2D true q.1.2.1)))) =
      Φ_B (A_link_euc.F (handleToEuc4 q.1))
    rw [hLk_in q, hLow_in q, hLG_in q, hLin_in q, hReflX_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let q_s : attachingRegion := ⟨(q.1.1, ⟨lam₁ • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hlam₁0.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.2.2) hlam₁0.le).trans (by linarith))⟩), q.2⟩
    have hAe_q : A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, lam₁ • q.1.2.1)) =
        euc2ProdToEuc4 (a_tgt + L_turn (lam₁ • q.1.2.1), R_1 • q.1.1.1) := by
      have h1 := (hAe_out q_s).trans (hBuf_out q_s)
      simpa [q_s] using h1
    rw [hAe_q]
    have hn_ball : lam₁ • q.1.2.1 ∈ Metric.ball (0 : Euc 2) r_p := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam₁0.le]
      exact (mul_le_of_le_one_right hlam₁0.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrp0))
    obtain ⟨ha0, ha1, hqlo, hqhi, hψ_in⟩ := hψ₁_good _ hn_ball
    rw [← swP1Wire03_angleToChord_eq ha0 ha1]
    have hcol := (hCross_safe _ (Metric.ball_subset_closedBall hψ_in) (R_1 • q.1.1.1)
      (by rw [norm_smul, Real.norm_of_nonneg (by dsimp only [R_1, R_v]; linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; dsimp only [R_1, R_v]; linarith)
      (by rw [norm_smul, Real.norm_of_nonneg (by dsimp only [R_1, R_v]; linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
          have : ε_sh ≤ ε_cross := ((min_le_left _ _).trans (min_le_right _ _)).trans hεc'_le
          dsimp only [R_1, R_v]; have : δ_r ≤ ε_sh / 32 := min_le_left _ _; linarith)).2.2.2.2.2.1
    have hqeq : sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) (ψ₁ (lam₁ • q.1.2.1)) =
        swP1Wire03AngleToChord (a_tgt + L_turn (lam₁ • q.1.2.1)) := by
      set qq := swP1Wire03AngleToChord (a_tgt + L_turn (lam₁ • q.1.2.1))
      dsimp only [ψ₁, sub24Prot_collarQInv]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδj0.ne', one_smul]
      have hqp : 0 < ‖qq‖ := by linarith
      have hns : ‖swarmNeckU b_q qq‖ = 3 - 8 * ‖qq‖ := by
        unfold swarmNeckU; rw [tgReflX2D_norm, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqp.le)),
          mul_assoc, inv_mul_cancel₀ hqp.ne', mul_one]
      rw [hns]; unfold swarmNeckU; rw [tgReflX2D_invol, smul_smul]
      have hc : (3 - (3 - 8 * ‖qq‖)) / 8 * (3 - 8 * ‖qq‖)⁻¹ * ((3 - 8 * ‖qq‖) * ‖qq‖⁻¹) = 1 := by
        have h1 : 3 - 8 * ‖qq‖ ≠ 0 := by linarith
        field_simp [h1, hqp.ne']; ring
      rw [hc, one_smul]
    rw [hqeq] at hcol; exact hcol.symm
  have hSeam23 : ∀ q : attachingRegion,
      A_link.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_base_thin.F (handleToEuc4 q.1) := fun q => by
    rw [hAbt_in q]
    change Φ_B (A_link_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) =
      Φ_B (A_base_euc.F (euc2ProdToEuc4 (q.1.1.1, (lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1)))
    rw [hLk_out q, hRi_out q]
    let q_s : attachingRegion := ⟨(q.1.1, ⟨(lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlam₂0.le hδout0.le), tgReflX2D_norm]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.2.2) (div_nonneg hlam₂0.le hδout0.le)).trans
        (by rw [mul_one]; exact (div_le_one hδout0).mpr hlam₂_le_δ))⟩), q.2⟩
    have hBin := hBe_in q_s
    change A_base_euc.F (euc2ProdToEuc4 (q.1.1.1, (lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1)) = _ at hBin
    rw [hBin]
    simp only [L_cr, q_s, map_smul, smul_smul, mul_div_cancel₀ _ hδout0.ne', ContinuousLinearMap.comp_apply,
      smul_apply]
  have hDisj12 : Disjoint (B_thin.F '' cdx25B_openAnnulus) (A_link.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₂, hz₂, rfl⟩
    rcases hBt_subO hy1 with ⟨z₁, hz₁, hEq1⟩
    have hlt1 : ‖(euc4ToEuc2Prod (A_euc.F z₁)).2‖ < R_1 := hAe_open_lt z₁ hz₁
    have hge1 : R_1 ≤ ‖(euc4ToEuc2Prod (A_link_euc.F z₂)).2‖ := (hLk_bd z₂ hz₂).1
    obtain ⟨hu₂, hv₂1, hv₂2⟩ := hLk_in_Bcross z₂ hz₂
    have hcs := hCross_safe _ hu₂ _ hv₂1 hv₂2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hcs
    have hEq_tor : (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F z₁)) =
        (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4
          (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) (euc4ToEuc2Prod (A_link_euc.F z₂)).1,
            (euc4ToEuc2Prod (A_link_euc.F z₂)).2))) :=
      hEq1.trans (by change Φ_B (A_link_euc.F z₂) = _; rw [← euc2ProdToEuc4_euc4ToEuc2Prod (A_link_euc.F z₂)]; exact hcs.2.2.2.2.2.1)
    have hweq := hrtor_inj (hAe_sub_thick z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩) hcs.2.2.2.2.2.2.1 hEq_tor
    set q₂ := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) (euc4ToEuc2Prod (A_link_euc.F z₂)).1
    have hq₂n : ‖q₂‖ < 2 := by
      have := sub24Prot_collarQInv_norm b_q hδj0 (by nlinarith [hcs.2.2.1]) (by nlinarith [hcs.2.2.2.1])
      have hdiv : (1 - 1 / 128 : ℝ) < ‖(euc4ToEuc2Prod (A_link_euc.F z₂)).1 - (S1.C k).u j‖ / (S1.δ k).1 j :=
        (lt_div_iff₀ hδj0).mpr hcs.2.2.1
      change ‖q₂‖ = _ at this; linarith
    have hq0 : |q₂ 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₂ 0).trans hq₂n.le)
    have hq1 : |q₂ 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₂ 1).trans hq₂n.le)
    have hεsh_c : ε_sh ≤ ε_cross := ((min_le_left _ _).trans (min_le_right _ _)).trans hεc'_le
    have hR1_lt2 : R_1 < 2 := by dsimp only [R_1]; linarith
    have hveq := swP1Wire03_torusThick_snd_eq
      (θ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z₁)).1 0) torusBaseE0)
      (φ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z₁)).1 1) torusBaseE0)
      (v₁ := (euc4ToEuc2Prod (A_euc.F z₁)).2) (v₂ := (euc4ToEuc2Prod (A_link_euc.F z₂)).2)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
      (norm_chordS1 hq0) (norm_chordS1 hq1)
      (hlt1.trans hR1_lt2)
      (hv₂2.trans_lt (by linarith))
      (by simpa [sub24Prot_torAngleChart, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hweq)
    rw [hveq] at hlt1; linarith
  have hDisj23 : Disjoint (A_link.F '' cdx25B_openAnnulus) (A_base_thin.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hy2
    rcases hAbt_sub hy2 with ⟨z₂, hz₂, hEq2⟩
    rcases hLk_subO ⟨z₁, hz₁, rfl⟩ with (hlow | hV) | ⟨z_r, hz_r, hEqr⟩
    · obtain ⟨hu, hv1, hv2⟩ := hLow_in_Bcross _ hlow
      have h1 : 1 < ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ := by dsimp only [R_1, R_v] at hv1; linarith
      have h2 : ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ ≤ 1 + ε_cross' := by
        have : ε_sh ≤ ε_cross' := (min_le_left _ _).trans (min_le_right _ _)
        dsimp only [R_2] at hv2; linarith
      have hno := hCross'_noAbase _ hu _ h1 h2
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hno; exact hno ⟨z₂, hz₂, hEq2⟩
    · have huS : (euc4ToEuc2Prod (A_link_euc.F z₁)).1 ∈ S_base := ha_exit_Sbase (Metric.ball_subset_closedBall hV.1)
      have hv1 : 1 < ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ := by dsimp only [R_1, R_v] at hV; linarith [hV.2.1]
      have hv2 : ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ ≤ 1 + ε_base := by
        have hεtop_b : ε_top ≤ ε_base := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [R_3] at hV; linarith [hV.2.2]
      have h1V : A_link_euc.F z₁ ∈ V_base := by
        have h := (hExt_base _ huS _ hv1 hv2).1; rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
      have hweq := hVbase_inj h1V (hBe_in_Vbase z₂ hz₂).1 hEq2.symm
      rw [hweq] at hV; linarith [(hBe_range z₂ hz₂).2.1, hV.2.2]
    · have huS : (euc4ToEuc2Prod (A_link_euc.F z₁)).1 ∈ S_base := by
        rw [← hEqr]; exact ha_exit_Sbase (Metric.ball_subset_closedBall (hInBallExit_of_ri z_r ⟨hz_r.1, hz_r.2.1.le, hz_r.2.2⟩))
      have hv1 : 1 < ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ := by
        have h2 := (hRi_bd z_r ⟨hz_r.1, hz_r.2.1.le, hz_r.2.2⟩).2.1
        rw [← hEqr]; dsimp only [R_2] at h2; linarith
      have hvlt : ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ < R_3 := by
        rw [← hEqr]; exact (hRi_bd z_r ⟨hz_r.1, hz_r.2.1.le, hz_r.2.2⟩).2.2.2 hz_r
      have h1V : A_link_euc.F z₁ ∈ V_base := by
        have hεtop_b : ε_top ≤ ε_base := (min_le_left _ _).trans (min_le_left _ _)
        have h := (hExt_base _ huS _ hv1 (hvlt.le.trans (by dsimp only [R_3]; linarith))).1
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
      have hweq := hVbase_inj h1V (hBe_in_Vbase z₂ hz₂).1 hEq2.symm
      rw [hweq] at hvlt; linarith [(hBe_range z₂ hz₂).2.1]
  let V₁ : Set M := (Z_allObs ∪ A_base.F '' cdx25B_annulus)ᶜ
  let V₂ : Set M := Z_allObsᶜ
  have hV₁_open : IsOpen V₁ := (hZallObs_cl.union hAbase_cl).isOpen_compl
  have hV₂_open : IsOpen V₂ := hZallObs_cl.isOpen_compl
  have hAlink_clear : Disjoint (A_link.F '' cdx25B_annulus) Z_allObs := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hbad
    obtain ⟨hu, hv1, hv2⟩ := hLk_in_Bcross z hz
    have hno := (hCross_safe _ hu _ hv1 hv2).2.2.2.2.2.2.2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hno
    apply hno
    rcases hbad with ((((hS1 | hW) | hM1) | hK) | hZ)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hW))))
    · exact Or.inl (Or.inr hM1)
    · exact Or.inl (Or.inl (Or.inr hK))
    · exact Or.inr hZ
  have hAbase_clear : Disjoint (A_base.F '' cdx25B_annulus) Z_allObs := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hbad
    apply (hBe_in_Vbase w hw).2
    rcases hbad with ((((hS1 | hW) | hM1) | hK) | hZ)
    · exact Or.inr hS1
    · exact Or.inl (Or.inl (Or.inl (Or.inl hW)))
    · exact Or.inl (Or.inl (Or.inr hM1))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hK)))
    · exact Or.inl (Or.inr hZ)
  have hRoom₁ : ∀ q : attachingRegion, A_link.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [← hSeam12 q]
    have hm : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    exact Set.disjoint_left.mp (hBshell_clear.mono_left hBt_sub) ⟨_, hm, rfl⟩
  have hRoom₂ : ∀ q : attachingRegion, A_base_thin.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    exact Set.disjoint_left.mp (hAbase_clear.mono_left hAbt_sub) ⟨_, hm, rfl⟩
  have hDisj13 : Disjoint (B_thin.F '' cdx25B_annulus ∪ V₁) (A_base_thin.F '' cdx25B_annulus) :=
    ((hBshell_clear.mono_left hBt_sub).mono_right (subset_union_right.trans subset_rfl) |>.mono_right hAbt_sub).union_left
      (disjoint_compl_left.mono_right (hAbt_sub.trans subset_union_right))
  obtain ⟨A_full, hFull_in, hFull_out, hFull_sub, _, _⟩ :=
    sub24_08D_join_three_regular_annuli B_thin A_link A_base_thin hV₁_open hV₂_open
      hSeam12 hSeam23 hDisj12 hDisj13 hDisj23 hRoom₁ hRoom₂
  refine ⟨A_full, b_pole, R_v, lam₁ * (δ_r / 8), lam₁ * q_max, (lam₂ / δ_out) * ρ_pole, R_4,
    by dsimp only [R_v]; have h2 : δ_r ≤ ε_sh / 32 := min_le_left _ _; nlinarith,
    by dsimp only [R_v]; have h2 : δ_r ≤ ε_sh / 32 := min_le_left _ _
       have h3 : ε_sh ≤ R_3 - 1 := (min_le_right _ _).trans (min_le_right _ _)
       have h4 : ε_top ≤ ε_cross := (min_le_left _ _).trans (min_le_right _ _)
       dsimp only [R_3] at h3; nlinarith,
    by positivity, by positivity, by positivity,
    by exact (mul_le_of_le_one_left hρpole0.le ((div_le_one hδout0).mpr hlam₂_le_δ)).trans (min_le_right _ _),
    by dsimp only [R_4]; linarith,
    by refine lt_min ?_ ?_
       · have h4 : ε_top ≤ ε_cross := (min_le_left _ _).trans (min_le_right _ _)
         dsimp only [R_4]; linarith
       · have h5 : ε_top ≤ R_hi_cap - 1 := min_le_right _ _
         dsimp only [R_4]; linarith,
    ?_, ?_, ?_⟩
  · intro q; rw [hFull_in q, hBt_in q]
    let q_s : attachingRegion := ⟨(q.1.1, ⟨lam₁ • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hlam₁0.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.2.2) hlam₁0.le).trans (by linarith))⟩), q.2⟩
    change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (euc2ProdToEuc4 (q.1.1.1, lam₁ • tgReflX2D true q.1.2.1)))) = _
    rw [hReflX_true]
    have hq_eq : euc2ProdToEuc4 (q.1.1.1, lam₁ • q.1.2.1) = handleToEuc4 q_s.1 := rfl
    rw [hq_eq, hAe_in q_s, hAe0_in q_s]
    have h0 : q_max * (lam₁ • q.1.2.1) 0 = (lam₁ * q_max) * q.1.2.1 0 := by simp [PiLp.smul_apply]; ring
    have h1 : δ_r / 8 * (lam₁ • q.1.2.1) 1 = (lam₁ * (δ_r / 8)) * q.1.2.1 1 := by simp [PiLp.smul_apply]; ring
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, q_s, h0, h1, θ_p]
  · intro q; rw [hFull_out q, hAbt_out q]
    let q_s : attachingRegion := ⟨(q.1.1, ⟨(lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlam₂0.le hδout0.le), tgReflX2D_norm]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.2.2) (div_nonneg hlam₂0.le hδout0.le)).trans
        (by rw [mul_one]; exact (div_le_one hδout0).mpr hlam₂_le_δ))⟩), q.2⟩
    have hout := hBe_out q_s
    change Φ_B (A_base_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, (lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1))) = _
    rw [show euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, (lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1) =
      euc2ProdToEuc4 ((3 / 2 : ℝ) • q_s.1.1.1, q_s.1.2.1) from rfl, hout, hΨb]
    simp only [q_s, map_smul, smul_smul, mul_comm ρ_pole]
  · refine Set.disjoint_left.mpr fun y hy hbad => ?_
    rcases hFull_sub hy with (((hB | hV1) | hL) | hV2) | hAb
    · exact Set.disjoint_left.mp (hBshell_clear.mono_left hBt_sub) hB (Or.inl hbad)
    · exact hV1 (Or.inl hbad)
    · exact Set.disjoint_left.mp hAlink_clear hL hbad
    · exact hV2 hbad
    · exact Set.disjoint_left.mp (hAbase_clear.mono_left hAbt_sub) hAb hbad

end SingleExitToPole

#print axioms swP1Wire03_single_exitRim_to_pole_tube

end Poincare4DModern.Core
