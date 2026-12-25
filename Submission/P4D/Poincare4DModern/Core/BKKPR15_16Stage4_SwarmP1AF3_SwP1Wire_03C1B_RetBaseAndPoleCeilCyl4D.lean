/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1A_AvoidDiscBaseAndRoom4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Avoid-Disc Retained-Base Annulus & Wide Pole-Ceiling Cylinder (`SwP1Wire_03C1B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1B_RetBaseAndPoleCeilCyl4D`)

Compact (`≤ 26 KB`) retained-base annulus `A_base` + wide pole-ceiling cylinder `K_cyl_above`
on `closedBall z_pole.1 r_u_req × [R_4, 1 + ε_base]` avoiding `Fin n_av` avoid discs in
`Φ_eff = Φ_B ∘ Φ_str` coordinates.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
local notation "p2e" => euc2ProdToEuc4
local notation "e2p" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus

open private r2b_stage1_Aret_helpers from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

section RetBaseAndPoleCeilCyl

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Constructs `V_base`, `A_base`, `K_cyl_above`, `r_Abase`, and `ε_cross'` over `SwP1Wire_03C1A`. -/
theorem swP1Wire03C1B_retBase_and_poleCeilCyl
    {n_av : ℕ} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (flipW : Bool) (Φ_str : SmoothEucDiffeo 4) (u_fix : Euc 2) {r_fix : ℝ}
    (hufix_half : ‖u_fix‖ + r_fix < 1 / 2)
    (hufix_punc : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m + r_fix < ‖u_fix - (S1.C k).u m‖)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) → Φ_str.toEquiv (p2e (u, v)) = p2e (u, v))
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ)
    (hrav0 : ∀ a, 0 < r_av a) (huav_half : ∀ a, ‖u_av a‖ + r_av a < 1 / 2)
    (huav_pw : Pairwise fun a b : Fin n_av => r_av a + r_av b < ‖u_av a - u_av b‖)
    (huav_punc : ∀ (m : Fin (S1.C k).g) (a : Fin n_av), (S1.δ k).1 m + r_av a < ‖(S1.C k).u m - u_av a‖)
    (z_pole : ClosedD2) {r_u_req ρ_cap R_hi_cap : ℝ}
    (hru0 : 0 < r_u_req)
    (hru_ret : ∀ u ∈ Metric.closedBall z_pole.1 r_u_req,
      ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧ (∀ a : Fin n_av, r_av a < ‖u - u_av a‖))
    (hρcap : 0 < ρ_cap) (hRhicap : 1 < R_hi_cap)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retAvoid : Disjoint (swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av) Z_ext)
    (K_hi : ℝ → Set M)
    (hKhi_cl : ∀ ε_c : ℝ, 0 < ε_c → IsClosed (K_hi ε_c))
    (hKhi_ret : ∀ ε_c : ℝ, 0 < ε_c → Disjoint (S1.B.swarmRetainedBase S1.ρ k) (K_hi ε_c))
    (hKhi_tor : ∀ ε_c : ℝ, 0 < ε_c → Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (K_hi ε_c))
    {η_s ε_cross : ℝ} {V_B_own : Set Euc4}
    (hηs0 : 0 < η_s) (hεc0 : 0 < ε_cross)
    (hVB_open : IsOpen V_B_own)
    (hVB_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) V_B_own)
    (huout_ok :
      let u_out := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
      ‖u_out‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u_out - (S1.C k).u m‖) ∧ (∀ a : Fin n_av, r_av a < ‖u_out - u_av a‖))
    (hBcross_ok : ∀ u ∈ Metric.closedBall ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) (2 * η_s * (S1.δ k).1 j),
      ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u - (S1.C k).u m‖))
    (hBcross_VB : ∀ u ∈ Metric.closedBall ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) (2 * η_s * (S1.δ k).1 j),
      ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_cross → p2e (u, v) ∈ V_B_own)
    (hBcross_rad : ∀ u ∈ Metric.closedBall ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) (2 * η_s * (S1.δ k).1 j),
      (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ ∧ ‖u - (S1.C k).u j‖ < (1 + 1 / 128 : ℝ) * (S1.δ k).1 j) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    let Φ_eff : Euc4 → M := Φ_B ∘ Φ_str.toEquiv
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • torusBaseE0
    let B_cross := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
    let Z_allObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ Z_ext
    ∃ (r_Abase ε_cross' ε_base R_3 R_4 ρ_pole δ_out : ℝ) (a_exit : Euc 2) (V_base : Set Euc4)
      (A_base_euc : Cdx25B2RegularAnnulus Euc4) (A_base : Cdx25B2RegularAnnulus M),
      let K_cyl_above := Φ_eff '' (p2e ''
        (Metric.closedBall z_pole.1 r_u_req ×ˢ {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base})) ∪ K_hi (ε_base / 2)
      0 < r_Abase ∧ 0 < ε_cross' ∧ ε_cross' ≤ ε_cross ∧ 0 < ε_base ∧
      1 < R_3 ∧ R_3 < R_4 ∧ R_4 < 1 + ε_base ∧ R_3 ≤ 1 + ε_cross ∧
      R_4 < min (1 + ε_cross) R_hi_cap ∧ 0 < ρ_pole ∧ ρ_pole ≤ min r_u_req ρ_cap ∧ 0 < δ_out ∧
      ‖a_exit - u_seam‖ < (3 / 2 : ℝ) * η_s * (S1.δ k).1 j ∧ Metric.ball a_exit δ_out ⊆ B_cross ∧
      IsOpen V_base ∧ ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_eff V_base ∧ Set.InjOn Φ_eff V_base ∧
      Metric.thickening r_Abase modelPuncturedTorus4D ⊆
        (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' (A_base.F '' Ann)ᶜ ∧
      IsClosed (A_base.F '' Ann) ∧ IsClosed K_cyl_above ∧
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (A_base.F '' Ann ∪ K_cyl_above) ∧
      Disjoint (A_base.F '' Ann) Z_allObs ∧ Disjoint (A_base.F '' Ann) (K_hi (ε_base / 2)) ∧
      (∀ u ∈ B_cross, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_cross' → Φ_B (p2e (u, v)) ∉ A_base.F '' Ann ∪ K_cyl_above) ∧
      (∀ u ∈ Metric.closedBall a_exit δ_out, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_base →
        p2e (u, v) ∈ V_base ∧ (‖v‖ ≤ R_3 → Φ_eff (p2e (u, v)) ∉ K_hi (ε_base / 2))) ∧
      (∀ u ∈ Metric.closedBall z_pole.1 r_u_req, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_base → p2e (u, v) ∈ V_base) ∧
      (∀ u ∈ Metric.closedBall z_pole.1 r_u_req, ∀ v : Euc 2, R_4 < ‖v‖ → ‖v‖ ≤ 1 + ε_base →
        Φ_eff (p2e (u, v)) ∉ A_base.F '' Ann) ∧
      (∀ w ∈ Ann, A_base.F w = Φ_eff (A_base_euc.F w) ∧
        A_base_euc.F w ∈ V_base ∧ R_3 ≤ ‖(e2p (A_base_euc.F w)).2‖ ∧ ‖(e2p (A_base_euc.F w)).2‖ ≤ R_4) ∧
      (∀ q : attachingRegion, A_base_euc.F (handleToEuc4 q.1) = p2e (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_3 • q.1.1.1)) ∧
      (∀ q : attachingRegion, A_base_euc.F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = p2e (z_pole.1 + ρ_pole • tgReflY2D flipW q.1.2.1, R_4 • q.1.1.1)) := by
  intro Φ_B Φ_eff u_seam B_cross Z_allObs
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  let u_out : Euc 2 := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
  have huout_dist : ‖u_out - u_seam‖ = η_s * (S1.δ k).1 j := by
    rw [show u_out - u_seam = (η_s * (S1.δ k).1 j) • torusBaseE0 by dsimp only [u_out, u_seam]; module,
      norm_smul, Real.norm_of_nonneg (by positivity), norm_torusBaseE0, mul_one]
  let Ret_open : Set (Euc 2) :=
    {u | ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧ (∀ a : Fin n_av, r_av a < ‖u - u_av a‖)}
  have hRet_open : IsOpen Ret_open := by
    have hEq : Ret_open =
        {u : Euc 2 | ‖u‖ < 1 / 2} ∩
          ((⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m < ‖u - (S1.C k).u m‖}) ∩
           (⋂ a : Fin n_av, {u : Euc 2 | r_av a < ‖u - u_av a‖})) := by ext u; simp [Ret_open]
    rw [hEq]
    exact (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
  have huout_ne_z : ∃ u_out' : Euc 2, u_out' ≠ z_pole.1 ∧ ‖u_out' - u_seam‖ ≤ (5 / 4 : ℝ) * η_s * (S1.δ k).1 j ∧ u_out' ∈ Ret_open := by
    by_cases heq : u_out = z_pole.1
    · obtain ⟨r_u, hru0', hru_sub⟩ := Metric.isOpen_iff.mp hRet_open u_out huout_ok
      let δ_n : ℝ := min (r_u / 2) (η_s * (S1.δ k).1 j / 8)
      have hδn0 : 0 < δ_n := lt_min (half_pos hru0') (by positivity)
      let u' : Euc 2 := u_out + δ_n • torusBaseE0
      have hu'_ball : u' ∈ Metric.ball u_out r_u := by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp only [u']
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδn0.le, norm_torusBaseE0, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hru0')
      have hu'_ne : u' ≠ z_pole.1 := fun h => by
        rw [← heq] at h
        have h2 := congrArg norm (by have := congrArg (· - u_out) h; simpa [u'] using this : δ_n • torusBaseE0 = 0)
        rw [norm_smul, Real.norm_of_nonneg hδn0.le, norm_torusBaseE0, mul_one, norm_zero] at h2; linarith
      have hu'_d : ‖u' - u_seam‖ ≤ (5 / 4 : ℝ) * η_s * (S1.δ k).1 j := by
        have htri := norm_add_le (u' - u_out) (u_out - u_seam); rw [sub_add_sub_cancel] at htri
        have h1 : ‖u' - u_out‖ = δ_n := by dsimp only [u']; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδn0.le, norm_torusBaseE0, mul_one]
        have h2 : δ_n ≤ η_s * (S1.δ k).1 j / 8 := min_le_right _ _; linarith [huout_dist]
      exact ⟨u', hu'_ne, hu'_d, hru_sub hu'_ball⟩
    · exact ⟨u_out, heq, by linarith [huout_dist, mul_pos hηs0 hδj0], huout_ok⟩
  obtain ⟨u_out', huout'_ne, huout'_seam, huout'_ret⟩ := huout_ne_z
  let u_ext : Fin ((S1.C k).g + n_av) → Euc 2 := Fin.append (S1.C k).u u_av
  let δ_ext : Fin ((S1.C k).g + n_av) → ℝ := Fin.append (S1.δ k).1 r_av
  have hδ_ext_gap : Pairwise fun a b => δ_ext a + δ_ext b < ‖u_ext a - u_ext b‖ := by
    intro a b
    revert b
    refine Fin.addCases (fun m => ?_) (fun p => ?_) a
    · refine Fin.addCases (fun n hab => ?_) (fun q _ => ?_)
      · simp only [u_ext, δ_ext, Fin.append_left]
        exact (S1.C k).size_gap (S1.δ k) (fun heq => hab (congrArg _ heq))
      · simp only [u_ext, δ_ext, Fin.append_left, Fin.append_right]
        exact huav_punc m q
    · refine Fin.addCases (fun n _ => ?_) (fun q hab => ?_)
      · simp only [u_ext, δ_ext, Fin.append_left, Fin.append_right]
        rw [norm_sub_rev]; linarith [huav_punc n p]
      · simp only [u_ext, δ_ext, Fin.append_right]
        exact huav_pw (fun heq => hab (congrArg _ heq))
  have hz_ok := hru_ret z_pole.1 (mem_closedBall_self hru0.le)
  obtain ⟨Ψ, y_arc, d_st, hd0, hΨa, hΨb, hstrip⟩ :=
    cdx25B_exists_smooth_retainedStrip (by norm_num : (0 : ℝ) < 1 / 2)
      (Fin.addCases (fun m => by simpa [δ_ext] using (S1.C k).size_pos (S1.δ k) m) (fun a => by simpa [δ_ext] using hrav0 a))
      (Fin.addCases (fun m => by simpa [u_ext, δ_ext] using (S1.C k).size_half (S1.δ k) m) (fun a => by simpa [u_ext, δ_ext] using huav_half a))
      hδ_ext_gap huout'_ne huout'_ret.1 hz_ok.1
      (Fin.addCases (fun m => by simpa [u_ext, δ_ext] using huout'_ret.2.1 m) (fun a => by simpa [u_ext, δ_ext] using huout'_ret.2.2 a))
      (Fin.addCases (fun m => by simpa [u_ext, δ_ext] using hz_ok.2.1 m) (fun a => by simpa [u_ext, δ_ext] using hz_ok.2.2 a))
  let B_st : Set (Euc 2) := {p | |p 0| ≤ 1 / 4 + d_st ∧ |p 1 - y_arc| ≤ d_st}
  have hBst_cpt : IsCompact B_st :=
    (isCompact_closedBall (0 : Euc 2) (1 / 4 + 2 * d_st + |y_arc|)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const))
      fun p hp => by
        rw [mem_closedBall_zero_iff]
        have h1 : |p 1| ≤ d_st + |y_arc| := by have := abs_add_le (p 1 - y_arc) y_arc; rw [sub_add_cancel] at this; linarith [hp.2]
        have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hle : ‖p‖ ≤ |p 0| + |p 1| := by nlinarith only [hsq, norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1), sq_abs (p 0), sq_abs (p 1)]
        linarith [hp.1]
  let S_base : Set (Euc 2) := Metric.closedBall z_pole.1 r_u_req ∪ Ψ.toEquiv '' B_st
  have hSbase_cpt : IsCompact S_base := (isCompact_closedBall _ _).union (hBst_cpt.image Ψ.contDiff_toFun.continuous)
  have hSbase_ok : ∀ u ∈ S_base, u ∈ Ret_open := fun u hu => by
    rcases hu with hz | ⟨p, hp, rfl⟩
    · exact hru_ret u hz
    · have hs := hstrip p hp.1 hp.2
      exact ⟨hs.1, fun m => by simpa [u_ext, δ_ext] using hs.2 (Fin.castAdd n_av m),
        fun a => by simpa [u_ext, δ_ext] using hs.2 (Fin.natAdd (S1.C k).g a)⟩
  let S_big : Set (Euc 2) := S_base ∪ Metric.closedBall u_fix r_fix
  have hSbig_ret : ∀ u ∈ S_big, ‖u‖ < 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖ := fun u hu => by
    rcases hu with hS | hB
    · exact ⟨(hSbase_ok u hS).1.trans (by norm_num), (hSbase_ok u hS).2.1⟩
    · have hd : ‖u - u_fix‖ ≤ r_fix := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB
      have ht1 := norm_add_le (u - u_fix) u_fix; rw [sub_add_cancel] at ht1
      refine ⟨by linarith, fun m => ?_⟩
      have ht2 := norm_add_le (u_fix - u) (u - (S1.C k).u m); rw [sub_add_sub_cancel, norm_sub_rev u_fix u] at ht2; linarith [hufix_punc m]
  obtain ⟨ε_raw, V_raw, hεr0, _, hVraw_open, hVraw_cd, hVraw_bij, hVraw_inj, hExt_raw⟩ :=
    swP1Wire03_strict_exterior_room (S1 := S1) k (hSbase_cpt.union (isCompact_closedBall _ _))
      hSbig_ret isClosed_empty (Set.disjoint_empty _) (b := 1 / 8) (by norm_num)
  let V_base : Set Euc4 := Φ_str.toEquiv ⁻¹' V_raw
  obtain ⟨hVbase_open, hVbase_cd, hVbase_bij, hVbase_inj, hΦstr_maps⟩ :=
    swP1Wire03C1A_comp_diffeo_regular hVraw_open hVraw_cd hVraw_bij hVraw_inj Φ_str u_fix hΦ_snd hΦ_out
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core
  have hZM1_cl : IsClosed Z_M1 := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    dsimp only [Z_M1]; rw [Set.iUnion_union_distrib]
    exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  let Z_base_obs : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv ∪ Z_M1 ∪ Z_ext
  have hZbase_cl : IsClosed Z_base_obs := (((Qv.Q.S.isClosed_obstacleW.union (bdyV2_v6StepDKbB_isClosed Qv)).union hZM1_cl).union hZext_cl)
  have hSbase_sub_retAvoid : Φ_eff '' (euc2ProdToEuc4 '' (S_base ×ˢ ClosedD2)) ⊆ swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩; have hok := hSbase_ok u hu
    exact ⟨_, ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨hok.1, fun m => (hok.2.1 m).le, hok.2.2⟩, hv⟩, rfl⟩, rfl⟩, rfl⟩
  have hSbase_sub_ret : Φ_eff '' (euc2ProdToEuc4 '' (S_base ×ˢ ClosedD2)) ⊆ S1.B.swarmRetainedBase S1.ρ k :=
    hSbase_sub_retAvoid.trans ((swP1Wire03C0_retHalfAvoid_subset_retHalf Φ_str S1 k u_av r_av u_fix hufix_half hufix_punc hΦ_snd hΦ_out).trans
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, huR⟩, hv⟩, rfl⟩, rfl⟩
          let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
          exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩))
  have hSbase_disj_Zbase : Disjoint (Φ_eff '' (euc2ProdToEuc4 '' (S_base ×ˢ ClosedD2))) Z_base_obs := by
    have hsubS1 : S1.B.swarmRetainedBase S1.ρ k ⊆ (S1.T k).stage.toThickened.thickening := by rw [S1.stage1_thickening_eq]; exact subset_union_left
    exact ((((S1.T k).stage.toThickened.disjoint_K.mono_left hsubS1).union_right
        (((hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans hCar)).mono_right
          (subset_union_right.trans (s24c_v0AllCapBdy_eq_union Qv).ge))).union_right
        (disjoint_iUnion_right.mpr fun m => sep.hM1_clear_retBase m k)).mono_left hSbase_sub_ret
      |>.union_right (hZext_retAvoid.mono_left hSbase_sub_retAvoid)
  have hΦB_cont : Continuous Φ_B :=
    (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp ((contDiff_affDisc4DInv 0 2).comp
      ((contDiff_thinNormalMap4D (by linarith [(S1.B.a_room k).1, Qv.Q.bandStart_pos k])
        (by linarith [(S1.B.a_room k).2])).comp (contDiff_affDisc4D 0 2))).continuous
  obtain ⟨r_zb, hrzb0, hrzb_sub⟩ :=
    ((hSbase_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (hZbase_cl.isOpen_compl.preimage (hΦB_cont.comp Φ_str.contDiff_toFun.continuous))
      (fun z hz hbad => Set.disjoint_left.mp hSbase_disj_Zbase ⟨z, hz, rfl⟩ hbad)
  let ε_base : ℝ := min ε_raw (r_zb / 2)
  have hεb0 : 0 < ε_base := lt_min hεr0 (half_pos hrzb0)
  have hεb_raw : ε_base ≤ ε_raw := min_le_left _ _
  have hExt_base : ∀ u ∈ S_base, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_base →
      euc2ProdToEuc4 (u, v) ∈ V_base ∧
      Φ_eff (euc2ProdToEuc4 (u, v)) ∉ Z_base_obs ∪ ⋃ m, (S1.T m).stage.toThickened.thickening := fun u hu v hv1 hv2 => by
    obtain ⟨u', hu'_big, hEq⟩ := hΦstr_maps u hu v
    have hraw := hExt_raw u' hu'_big v hv1 (hv2.trans (by linarith))
    refine ⟨by change Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) ∈ V_raw; rw [hEq]; exact hraw.1, fun hbad => ?_⟩
    rcases hbad with hZb | hS1
    · exact hrzb_sub (swP1Wire03C1A_mem_thickening_radial hu hv1 hv2
        ((min_le_right _ _).trans_lt (half_lt_self hrzb0))) hZb
    · apply hraw.2; right; change Φ_B (Φ_str.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _ at hS1; rwa [hEq] at hS1
  let K_hi_cut : Set M := K_hi (ε_base / 2)
  have hKhic_cl : IsClosed K_hi_cut := hKhi_cl _ (half_pos hεb0)
  have hKhic_ret : Disjoint (S1.B.swarmRetainedBase S1.ρ k) K_hi_cut := hKhi_ret _ (half_pos hεb0)
  have hKhic_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) K_hi_cut := hKhi_tor _ (half_pos hεb0)
  obtain ⟨r_khi, hrkhi0, hrkhi_sub⟩ :=
    ((hSbase_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (hKhic_cl.isOpen_compl.preimage (hΦB_cont.comp Φ_str.contDiff_toFun.continuous))
      (fun z hz hbad => Set.disjoint_left.mp (hKhic_ret.mono_left hSbase_sub_ret) ⟨z, hz, rfl⟩ hbad)
  let ε_top : ℝ := min (min (min ε_base (r_khi / 2)) ε_cross) (R_hi_cap - 1)
  have hεtop0 : 0 < ε_top := lt_min (lt_min (lt_min hεb0 (half_pos hrkhi0)) hεc0) (by linarith)
  let R_3 : ℝ := 1 + ε_top / 2; let R_4 : ℝ := 1 + 3 * ε_top / 4
  let ρ_pole : ℝ := min r_u_req ρ_cap; have hρpole0 : 0 < ρ_pole := lt_min hru0 hρcap
  let cut_out : ℝ := η_s * (S1.δ k).1 j / 4
  obtain ⟨a_exit, δ_out, A_base_euc, hδout0, ha_exit_ball, hExit_ball_sub, hBe_in, hBe_out, hBe_range⟩ :=
    sub24Prot_04A_euc_vertical_to_vertical_bridge Ψ y_arc (d := d_st) (ρ_pole := ρ_pole) (δ_loc := cut_out)
      (R_lo := R_3) (R_hi := R_4) hd0 hρpole0 (by dsimp only [cut_out]; positivity)
      (by dsimp only [R_3]; linarith) (by dsimp only [R_3, R_4]; linarith) flipW
  have hεtop_b : ε_top ≤ ε_base := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεtop_khi : ε_top ≤ r_khi / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hBe_in_Vbase : ∀ w ∈ Ann, A_base_euc.F w ∈ V_base ∧
      Φ_eff (A_base_euc.F w) ∉ Z_base_obs ∪ ⋃ m, (S1.T m).stage.toThickened.thickening ∧ Φ_eff (A_base_euc.F w) ∉ K_hi_cut := fun w hw => by
    obtain ⟨hu, hr1, hr2⟩ := hBe_range w hw
    have huS : (e2p (A_base_euc.F w)).1 ∈ S_base := by
      rcases hu with hp | hs; · rw [hΨb] at hp; exact Or.inl (Metric.closedBall_subset_closedBall (min_le_left _ _) hp)
      · exact Or.inr hs
    have h := hExt_base _ huS _ (by dsimp only [R_3] at hr1; linarith) (hr2.trans (by dsimp only [R_4]; linarith))
    have hk := hrkhi_sub (swP1Wire03C1A_mem_thickening_radial huS (by dsimp only [R_3] at hr1; linarith)
      (hr2.trans (by dsimp only [R_4]; linarith : R_4 ≤ 1 + ε_top)) (by linarith))
    rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] at h hk; exact ⟨h.1, h.2, hk⟩
  let A_base : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_base_euc hVbase_open hVbase_cd hVbase_bij hVbase_inj (image_subset_iff.mpr fun w hw => (hBe_in_Vbase w hw).1)
  have hAbase_cl : IsClosed (A_base.F '' Ann) := (cdx25B_annulus_compact.image_of_continuousOn (A_base.hcd.continuousOn.mono A_base.hSub)).isClosed
  let K_cyl_raw : Set M := Φ_eff '' (p2e '' (Metric.closedBall z_pole.1 r_u_req ×ˢ {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base}))
  have hKcyl_raw_cl : IsClosed K_cyl_raw := by
    have hVcpt : IsCompact {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base} :=
      (isCompact_closedBall (0 : Euc 2) (1 + ε_base)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun _ h => mem_closedBall_zero_iff.mpr h.2
    exact (((isCompact_closedBall z_pole.1 r_u_req).prod hVcpt).image euc2ProdToEuc4CLM.continuous |>.image (hΦB_cont.comp Φ_str.contDiff_toFun.continuous)).isClosed
  let K_cyl_above : Set M := K_cyl_raw ∪ K_hi_cut
  have hKcyl_cl : IsClosed K_cyl_above := hKcyl_raw_cl.union hKhic_cl
  have hBoth_raw_S1 : Disjoint (A_base.F '' Ann ∪ K_cyl_raw) (⋃ m, (S1.T m).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ (⟨w, hw, rfl⟩ | ⟨_, ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩, rfl⟩) hm
    · exact (hBe_in_Vbase w hw).2.1 (Or.inr hm)
    · exact (hExt_base u (Or.inl hu) v (by dsimp only [R_4] at hv1; linarith) hv2).2 (Or.inr hm)
  have hBoth_disj_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (A_base.F '' Ann ∪ K_cyl_above) := by
    rw [show A_base.F '' Ann ∪ K_cyl_above = (A_base.F '' Ann ∪ K_cyl_raw) ∪ K_hi_cut by ext; simp [K_cyl_above, or_assoc]]
    exact (hBoth_raw_S1.symm.mono_left fun x hx => mem_iUnion.mpr ⟨k, by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hx⟩)⟩).union_right hKhic_tor
  have hBoth_disj_ret : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (A_base.F '' Ann ∪ K_cyl_above) := by
    rw [show A_base.F '' Ann ∪ K_cyl_above = (A_base.F '' Ann ∪ K_cyl_raw) ∪ K_hi_cut by ext; simp [K_cyl_above, or_assoc]]
    exact (hBoth_raw_S1.symm.mono_left fun x hx => mem_iUnion.mpr ⟨k, by rw [S1.stage1_thickening_eq]; exact Or.inl hx⟩).union_right hKhic_ret
  obtain ⟨r_Abase, hrAb0, hrAb_sub⟩ :=
    SwarmV5.swarm_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
      (((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t k).htor_open j) hAbase_cl.isOpen_compl)
      (fun z hz => ⟨(S1.t k).htor_dom j hz, Set.disjoint_left.mp (hBoth_disj_tor.mono_right subset_union_left) ⟨z, hz, rfl⟩⟩)
  have ha_exit_Sbase : Metric.closedBall a_exit δ_out ⊆ S_base := fun u hu => by
    let n : Euc 2 := δ_out⁻¹ • tgReflY2D flipW (u - a_exit)
    have hn1 : ‖n‖ ≤ 1 := by
      dsimp only [n]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le), tgReflY2D_norm,
        inv_mul_le_iff₀ hδout0, mul_one]; simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨n, mem_closedBall_zero_iff.mpr hn1⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    have hq₀_mem : handleToEuc4 q₀.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q₀
    have h1 := (hBe_range _ hq₀_mem).1
    rw [hBe_in q₀, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have huq : a_exit + δ_out • tgReflY2D flipW n = u := by
      dsimp only [n]; rw [map_smul, tgReflY2D_invol, smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
    rw [show q₀.1.2.1 = n from rfl, huq] at h1
    rcases h1 with hp | hs; · rw [hΨb] at hp; exact Or.inl (Metric.closedBall_subset_closedBall (min_le_left _ _) hp)
    · exact Or.inr hs
  have hεc'_ex : ∃ ε_cross' : ℝ, 0 < ε_cross' ∧ ε_cross' ≤ ε_cross ∧
      ∀ u ∈ B_cross, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_cross' →
        Φ_B (euc2ProdToEuc4 (u, v)) ∉ A_base.F '' cdx25B_annulus ∪ K_cyl_above := by
    let K_c : Set Euc4 := euc2ProdToEuc4 '' (B_cross ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKc_cpt : IsCompact K_c := ((isCompact_closedBall _ _).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hSub : K_c ⊆ V_B_own ∩ Φ_B ⁻¹' (A_base.F '' cdx25B_annulus ∪ K_cyl_above)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      refine ⟨hBcross_VB u hu v (by linarith), fun hA => ?_⟩
      by_cases huj : (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖
      · exact Set.disjoint_left.mp hBoth_disj_ret (by
          obtain ⟨_, _, hRet_img⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
          rw [← hRet_img]; refine ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨((hBcross_ok u hu).1.trans (by norm_num)).le, fun m => ?_⟩, hv⟩, rfl⟩, rfl⟩
          by_cases hmj : m = j; · subst hmj; exact huj
          · exact ((hBcross_ok u hu).2 m hmj).le) hA
      · push Not at huj
        obtain ⟨_, hCol'⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hpar
        obtain ⟨_, hqhi, hiff, hceq⟩ := hCol' u v (hBcross_rad u hu).1 (hBcross_rad u hu).2 (by linarith)
        exact Set.disjoint_left.mp hBoth_disj_tor
          ⟨_, torusChordMap_mem_modelPuncturedTorus4D
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (hiff.mp huj).le)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv1), hceq.symm⟩ hA
    obtain ⟨r_A, hrA0, hrA_sub⟩ := hKc_cpt.exists_thickening_subset_open
      (hVB_cd.continuousOn.isOpen_inter_preimage hVB_open (hAbase_cl.union hKcyl_cl).isOpen_compl) hSub
    refine ⟨min (r_A / 2) ε_cross, lt_min (half_pos hrA0) hεc0, min_le_right _ _, fun u hu v hv1 hv2 =>
      (hrA_sub (swP1Wire03C1A_mem_thickening_radial hu hv1 hv2 ((min_le_left _ _).trans_lt (half_lt_self hrA0)))).2⟩
  obtain ⟨ε_cross', hεc'0, hεc'_le, hCross'_noBoth⟩ := hεc'_ex
  have hεtop_c : ε_top ≤ ε_cross := (min_le_left _ _).trans (min_le_right _ _)
  have hεtop_hi : ε_top ≤ R_hi_cap - 1 := min_le_right _ _
  refine ⟨r_Abase, ε_cross', ε_base, R_3, R_4, ρ_pole, δ_out, a_exit, V_base, A_base_euc, A_base,
    hrAb0, hεc'0, hεc'_le, hεb0, by dsimp only [R_3]; linarith, by dsimp only [R_3, R_4]; linarith,
    by dsimp only [R_4]; linarith, by dsimp only [R_3]; linarith,
    lt_min (by dsimp only [R_4]; linarith) (by dsimp only [R_4]; linarith), hρpole0, le_rfl, hδout0, ?_, ?_,
    hVbase_open, hVbase_cd, hVbase_inj, hrAb_sub, hAbase_cl, hKcyl_cl, hBoth_disj_tor, ?_,
    Set.disjoint_left.mpr (by rintro _ ⟨w, hw, rfl⟩ hbad; exact (hBe_in_Vbase w hw).2.2 hbad),
    hCross'_noBoth, fun u hu v hv1 hv2 => ⟨(hExt_base u (ha_exit_Sbase hu) v hv1 hv2).1, fun hvr =>
      hrkhi_sub (swP1Wire03C1A_mem_thickening_radial (ha_exit_Sbase hu) hv1 (hvr.trans (by dsimp only [R_3]; linarith)) (by linarith))⟩,
    fun u hu v hv1 hv2 => (hExt_base u (Or.inl hu) v hv1 hv2).1,
    fun u hu v hv1 hv2 ⟨w, hw, hEq⟩ => by
      have huV := (hExt_base u (Or.inl hu) v ((by dsimp only [R_4]; linarith : (1 : ℝ) < R_4).trans hv1) hv2).1
      have hweq := hVbase_inj huV (hBe_in_Vbase w hw).1 hEq.symm
      have h2 := (hBe_range w hw).2.2; rw [← hweq, euc4ToEuc2Prod_euc2ProdToEuc4] at h2; linarith,
    fun w hw => ⟨rfl, (hBe_in_Vbase w hw).1, (hBe_range w hw).2.1, (hBe_range w hw).2.2⟩,
    hBe_in, fun q => by rw [hBe_out q, hΨb]⟩
  · have h1 : ‖a_exit - u_out'‖ < cut_out := by rw [← dist_eq_norm, ← hΨa]; exact Metric.mem_ball.mp ha_exit_ball
    have htri := norm_add_le (a_exit - u_out') (u_out' - u_seam); rw [sub_add_sub_cancel] at htri
    dsimp only [cut_out] at h1; linarith
  · intro u hu
    have h1 : u ∈ Metric.ball u_out' cut_out := by rw [← hΨa]; exact hExit_ball_sub (Metric.ball_subset_closedBall hu)
    rw [Metric.mem_ball, dist_eq_norm] at h1; rw [Metric.mem_closedBall, dist_eq_norm]
    have htri := norm_add_le (u - u_out') (u_out' - u_seam); rw [sub_add_sub_cancel] at htri
    dsimp only [cut_out] at h1; nlinarith [mul_pos hηs0 hδj0]
  · rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hbad; apply (hBe_in_Vbase w hw).2.1
    rcases hbad with ((((hS1 | hW) | hM1) | hK) | hZ)
    · exact Or.inr hS1
    · exact Or.inl (Or.inl (Or.inl (Or.inl hW)))
    · exact Or.inl (Or.inl (Or.inr hM1))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hK)))
    · exact Or.inl (Or.inr hZ)

end RetBaseAndPoleCeilCyl

#print axioms swP1Wire03C1B_retBase_and_poleCeilCyl

end Poincare4DModern.Core
