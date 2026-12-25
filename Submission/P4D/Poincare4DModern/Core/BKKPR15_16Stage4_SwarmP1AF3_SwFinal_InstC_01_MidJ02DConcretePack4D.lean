/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01E_CornerAssemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # `SwFinal_InstC_01`: Straightened Delayed-Expansion 4-Zone Outgoing Tube Package -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk swP1MidJ_02D2_norm_prod from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D
open private swP1MidJ_02D_Fmod swP1MidJ_02D_torusChordMap_zero swP1MidJ_02D_modelParTorus_joint from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

section SwFinalInstC01
local notation "mk4" => euc2ProdToEuc4
local notation "pr4" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus
local notation "OAnn" => cdx25B_openAnnulus
local notation "RegA" => Cdx25B2RegularAnnulus

/-- Shared transparent body of `SwFinal_InstC_01` all-corners 4-zone package. -/
abbrev SwFinalInstC01PkgBody
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph δ_req : Qv.Q.S.κ → ℝ)
    (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (hak_cd : ∀ l, ContDiff ℝ ∞ (a_k l))
    (α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
    (b_q b_w_base : Qv.Q.S.κ → Bool) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2) : Prop :=
  let Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4 := fun l => swFinalInstC01_Φ_str (x₀ l) (a_k l) (hak_cd l)
  let W_str : Qv.Q.S.κ → Euc4 → M := fun l => (Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv
  (∀ l, 0 < α_cut l ∧ α_cut l ≤ 1 / 200 ∧ 0 < r_pole l ∧ R_col l = (59 / 64 : ℝ) * r_pole l ∧
    0 < r_unell l ∧ r_unell l < 1 / 8 ∧ 0 < δ_far l ∧ δ_far l ≤ δ_W l ∧ δ_W l ≤ min (δ_req l) (δ₀ l) ∧
    0 < c_z l ∧ 0 < L_φ l ∧ 0 < L_αv l ∧
    InjOn (Qv.Q.S.whitney l).extMap (ball (mk4 ((x₀ l).1, 0)) (δ_W l)) ∧
    (∀ v ∈ closedBall (0 : Euc 2) (R_col l), φ_str l 0 v = 0) ∧
    (∀ α ∈ ball (0 : ℝ) (α_cut l), ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_str l α v‖ ≤ L_φ l * ‖v‖) ∧
    (∀ α₁ ∈ ball (0 : ℝ) (α_cut l), ∀ α₂ ∈ ball (0 : ℝ) (α_cut l),
      ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_str l α₁ v - φ_str l α₂ v‖ ≤ L_αv l * |α₁ - α₂| * ‖v‖) ∧
    (∀ {α : ℝ}, 0 < α → α < α_cut l → ∀ (hα16 : |α| ≤ 1 / 16) {w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
      (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
      (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) → ‖z_α.1 - (x₀ l).1‖ < δ_far l / 4) ∧
    (∀ (α₁ α₂ : ℝ), 0 < α₁ → α₁ < α_cut l → 0 < α₂ → α₂ < α_cut l →
      ∀ (h1 : |α₁| ≤ 1 / 16) (h2 : |α₂| ≤ 1 / 16) {w₁ w₂ : ℝ} (hw10 : 0 < w₁) (hw132 : w₁ ≤ 1 / 32)
        (hw20 : 0 < w₂) (hw232 : w₂ ≤ 1 / 32)
        (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₁ w₁ h1 hw10 hw132)
        (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₂ w₂ h2 hw20 hw232) (z₁ z₂ : ClosedD2),
        (Qv.Q.S.whitney l).core z₁ = T₁.torusMap (torusChordMap 0) →
        (Qv.Q.S.whitney l).core z₂ = T₂.torusMap (torusChordMap 0) →
        c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖)) ∧
  (∀ (l : Qv.Q.S.κ) {α w_don : ℝ}, 0 < α → α < α_cut l →
    ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
    (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
    ∀ (flipW b_pole : Bool) {R_in R_sync R_mid r_exp d_thin : ℝ},
      0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col l → R_mid ≤ ρ_graph l →
      (1 + L_φ l) * R_mid < δ_far l / 4 → L_αv l * R_mid < c_z l / 4 →
      (∀ v : Euc 2, ‖v‖ ≤ R_mid → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8) →
      r_unell l < r_exp → r_exp < 1 / 4 → 0 < d_thin → d_thin ≤ 1 →
      let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
      let H_don := F_don ∘ torusChordMap
      ∃ ρ_max : ℝ, 0 < ρ_max ∧
        ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
          ∃ A_out : RegA M,
            (∀ q : attachingRegion,
              A_out.F (handleToEuc4 q.1) =
                W_str l (mk4 (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
            (∀ q : attachingRegion,
              A_out.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                H_don (mk4 ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1,
                  tgReflX2D (b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
            (∀ y ∈ A_out.F '' Ann,
              (∃ u' v : Euc 2,
                (Φ_l l).toEquiv (mk4 (z_α.1 + u', v)) ∈ ball (mk4 ((x₀ l).1, 0)) (δ_far l) ∧
                R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
                ‖u' - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_str l α v‖ ≤ 2 * ρ_w ∧
                y = W_str l (mk4 (z_α.1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
              ((∃ u' v : Euc 2,
                (Φ_l l).toEquiv (mk4 (u', v)) ∈ ball (mk4 ((x₀ l).1, 0)) (δ_W l) ∧
                R_mid < ‖v‖ ∧ y = W_str l (mk4 (u', v))) ∧
                y ∈ H_don '' {w : Euc4 | ‖(pr4 w).1‖ < 1 / 4 ∧ ‖(pr4 w).2‖ < d_thin}) ∨
              y ∈ H_don '' {w : Euc4 | r_unell l / 2 ≤ ‖(pr4 w).1‖ ∧ ‖(pr4 w).1‖ ≤ r_exp ∧ ‖(pr4 w).2‖ < d_thin} ∨
              y ∈ H_don '' {w : Euc4 | r_exp ≤ ‖(pr4 w).1‖ ∧ ‖(pr4 w).1‖ ≤ 1 / 4 ∧ ‖(pr4 w).2‖ ≤ 1}) ∧
            (∀ z ∈ ball (mk4 ((x₀ l).1, 0)) (δ_far l),
              ‖(pr4 z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' Ann) ∧
            Disjoint (A_out.F '' OAnn) (F_don '' modelPuncturedTorus4D))

/-- **Extended `SwFinal_InstC_01` Package (`swFinalInstC01_straightened_delayed_poleToDonor_package_ext`)**:
Same witness as `swFinalInstC01_straightened_delayed_poleToDonor_package`, additionally exporting the
4 pure-`Qv` core-graph fields (`hφ_cont`, `hW_bij`, `hzp_pos`, `hZfar_core`) needed by Step 0. -/
theorem swFinalInstC01_straightened_delayed_poleToDonor_package_ext
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph δ_req : Qv.Q.S.κ → ℝ} {a_k : Qv.Q.S.κ → Euc 2 → Euc 2}
    (hx₀_eq : ∀ l, (Qv.Q.S.whitney l).core (x₀ l) = Qv.Q.q l)
    (hδ₀0 : ∀ l, 0 < δ₀ l) (hρg0 : ∀ l, 0 < ρ_graph l) (hδreq0 : ∀ l, 0 < δ_req l)
    (hx₀_band : ∀ l, ‖(x₀ l : Euc 2)‖ + 4 * δ₀ l < Qv.Q.bandStart l)
    (hak_cd : ∀ l, ContDiff ℝ ∞ (a_k l)) (hak_0 : ∀ l, a_k l 0 = (x₀ l).1)
    (hGraph : ∀ l (u v : Euc 2), ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph l →
      ((Qv.Q.S.whitney l).extMap (mk4 (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k l v)) :
    let Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4 := fun l => swFinalInstC01_Φ_str (x₀ l) (a_k l) (hak_cd l)
    ∃ (α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (b_q b_w_base : Qv.Q.S.κ → Bool) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
      SwFinalInstC01PkgBody Qv x₀ δ₀ ρ_graph δ_req a_k hak_cd α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv b_q b_w_base φ_str ∧
      ((∀ l, ∀ α ∈ ball (0 : ℝ) (α_cut l), Continuous (φ_str l α)) ∧
       (∀ l, ∀ w ∈ ball (mk4 ((x₀ l).1, 0)) (δ_W l),
          Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w)) ∧
       (∀ l {α w_don : ℝ}, 0 < α → α < α_cut l → ∀ (hα16 : |α| ≤ 1 / 16) (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
          (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
          (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) → 0 < ‖z_α.1 - (x₀ l).1‖) ∧
       ∃ Z_far : Set M,
         (∀ l, Disjoint ((Qv.Q.S.whitney l).extMap '' ball (mk4 ((x₀ l).1, 0)) (δ_far l)) Z_far) ∧
         ∀ l {α w_don : ℝ}, 0 < α → α < α_cut l →
           ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
             (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
             (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
             ∀ q : Euc 2, ‖q‖ ≤ 1 / 4 →
               let y := ((T_don.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) (mk4 (q, 0))
               (r_unell l / 2 ≤ ‖q‖ ∧ y ∈ Z_far) ∨
               (∃ w_i ∈ ball (mk4 ((x₀ l).1, 0)) (δ_W l),
                 y = (Qv.Q.S.whitney l).extMap w_i ∧
                 (pr4 ((Φ_l l).toEquiv.symm w_i)).1 = z_α.1 + φ_str l α (pr4 w_i).2 ∧
                 (pr4 w_i).1 = z_α.1 + φ_str l α (pr4 w_i).2 + (a_k l (pr4 w_i).2 - (x₀ l).1))) := by
  classical
  intro Φ_l
  obtain ⟨_, _, hFmod_center, hFmod00, _, _, _⟩ := swP1MidJ_02D_modelParTorus_joint
  have hPull (l : Qv.Q.S.κ) := swFinalInstC01_straightened_pullback_germ Qv l
    (hx₀_eq l) (hδ₀0 l) (hρg0 l) (hδreq0 l) (hx₀_band l) (hak_cd l) (hak_0 l) (hGraph l)
  choose δ_W α_H r_H c_z G H_loc_str hδW0 hδW_le hαH0 _ hrH0 _ hcz0
    hW_inj hW_bij hHs_cd hHs0 hHs_eq hG_ball hHs_inj hHs_bij hTrans hFlat0 hG_lift hG0_of hcz_bd hNear using hPull
  have hEuc (l : Qv.Q.S.κ) := swFinalInstC01_param_euc_poleToUnell_flat0
    (hαH0 l) (hrH0 l) (hHs_cd l) (hHs0 l) (hHs_bij l) (hHs_inj l) (hTrans l) (hFlat0 l)
  choose α_cut0 r_pole R_col r_unell L_φ L_αv b_q b_w_base φ_str
    hαcut0 hαcut_le hrpole0 hRcol_eq hrunell0 hrunell_lt hLφ0 hLαv0 hφ0_zero hLφ_bd hLαv_bd hφ_cd hCore_gr hEucBuild using hEuc
  obtain ⟨Z_far, hZfar_cl, hZfar_sub, hZfar_whitney, _, hZfar_cont⟩ :=
    swP1MidJ_exists_extAngularReserveUnion Qv hLift hFull (fun l => r_unell l / 2)
      (fun l => half_pos (hrunell0 l)) (fun l => by have := (hrunell_lt l).trans_le (min_le_right _ _); linarith)
  have hδfar_ex (l : Qv.Q.S.κ) : ∃ δ_f : ℝ, 0 < δ_f ∧ δ_f ≤ δ_W l ∧ δ_f ≤ 1 ∧
      Disjoint ((Qv.Q.S.whitney l).extMap '' ball (mk4 ((x₀ l).1, 0)) δ_f) Z_far := by
    let W := Qv.Q.S.whitney l
    have hmiss : W.extMap (mk4 ((x₀ l).1, 0)) ∉ Z_far := by
      rw [show W.extMap (mk4 ((x₀ l).1, 0)) = W.core (x₀ l) from W.extMap_eq (x₀ l, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact disjoint_left.mp (hZfar_whitney l) ⟨x₀ l, rfl⟩
    obtain ⟨δ_f, hδf0, hδf⟩ := isOpen_iff.mp ((hZfar_cl.isOpen_compl.preimage W.contMDiff_extMap.continuous).inter isOpen_ball)
      _ ⟨hmiss, mem_ball_self (hδW0 l)⟩
    refine ⟨min (min δ_f (δ_W l)) 1, lt_min (lt_min hδf0 (hδW0 l)) one_pos, (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, ?_⟩
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hZ; exact (hδf (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).1 hZ
  choose δ_far hδfar0 hδfar_le hδfar_le1 hδfar_disj using hδfar_ex
  have hNear_far (l : Qv.Q.S.κ) := hNear l (δ_far l / 4) (div_pos (hδfar0 l) (by norm_num))
  choose α_near hαnear0 hαnear_le hαnear_spec using hNear_far
  let α_cut : Qv.Q.S.κ → ℝ := fun l => min (min (α_cut0 l) (α_near l)) (1 / 200)
  have hαcut_pos (l : Qv.Q.S.κ) : 0 < α_cut l := lt_min (lt_min (hαcut0 l) (hαnear0 l)) (by norm_num)
  have hαcut_le_0 (l : Qv.Q.S.κ) : α_cut l ≤ α_cut0 l := (min_le_left _ _).trans (min_le_left _ _)
  have hαcut_le_n (l : Qv.Q.S.κ) : α_cut l ≤ α_near l := (min_le_left _ _).trans (min_le_right _ _)
  have hαcut_le_200 (l : Qv.Q.S.κ) : α_cut l ≤ 1 / 200 := min_le_right _ _
  have hTdon_zero_eq : ∀ (l : Qv.Q.S.κ) {α w_don : ℝ} (hα16 : |α| ≤ 1 / 16) (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
      (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32), α ∈ ball (0 : ℝ) (1 / 16) →
      T_don.torusMap (torusChordMap 0) = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α 0) :=
    fun l {_ _} hα16 hw0 hw32 T_don hαm => by
      rw [T_don.torusMap_eq, swP1MidJ_02D_torusChordMap_zero, swarmParTorusMap_puncture_center false hα16 hw0 hw32, hFmod_center _ hαm]
  refine ⟨α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_str, ⟨?_, ?_⟩, ?_⟩
  · intro l
    refine ⟨hαcut_pos l, hαcut_le_200 l, hrpole0 l, hRcol_eq l, hrunell0 l, (hrunell_lt l).trans_le (min_le_right _ _),
      hδfar0 l, hδfar_le l, hδW_le l, hcz0 l, hLφ0 l, hLαv0 l, hW_inj l, hφ0_zero l,
      fun α hα => hLφ_bd l α (ball_subset_ball (hαcut_le_0 l) hα),
      fun α₁ hα₁ α₂ hα₂ => hLαv_bd l α₁ (ball_subset_ball (hαcut_le_0 l) hα₁) α₂ (ball_subset_ball (hαcut_le_0 l) hα₂), ?_, ?_⟩
    · intro α hα0 hαlt hα16 w_don hw0 hw32 T_don z_α hhit
      have hαm : α ∈ ball (0 : ℝ) (1 / 16) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; linarith [hαcut_le_200 l]
      have hαn : α ∈ ball (0 : ℝ) (α_near l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hαlt.trans_le (hαcut_le_n l)
      exact hαnear_spec l α hαn z_α (hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hαm))
    · intro α₁ α₂ hα10 hα1lt hα20 hα2lt hα1 hα2 w₁ w₂ hw10 hw132 hw20 hw232 T₁ T₂ z₁ z₂ hhit₁ hhit₂
      have hα1m : α₁ ∈ ball (0 : ℝ) (1 / 16) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα10]; linarith [hαcut_le_200 l]
      have hα2m : α₂ ∈ ball (0 : ℝ) (1 / 16) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα20]; linarith [hαcut_le_200 l]
      have hα1n : α₁ ∈ ball (0 : ℝ) (α_near l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα10]; exact hα1lt.trans_le (hαcut_le_n l)
      have hα2n : α₂ ∈ ball (0 : ℝ) (α_near l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα20]; exact hα2lt.trans_le (hαcut_le_n l)
      have hz1 := hαnear_spec l α₁ hα1n z₁ (hhit₁.trans (hTdon_zero_eq l hα1 hw10 hw132 T₁ hα1m))
      have hz2 := hαnear_spec l α₂ hα2n z₂ (hhit₂.trans (hTdon_zero_eq l hα2 hw20 hw232 T₂ hα2m))
      exact hcz_bd l α₁ (ball_subset_ball (hαnear_le l) hα1n) α₂ (ball_subset_ball (hαnear_le l) hα2n)
        z₁ z₂ (by linarith [hδfar_le l, hδfar0 l]) (by linarith [hδfar_le l, hδfar0 l])
        (hhit₁.trans (hTdon_zero_eq l hα1 hw10 hw132 T₁ hα1m)) (hhit₂.trans (hTdon_zero_eq l hα2 hw20 hw232 T₂ hα2m))
  · intro l α w_don hα0 hα_lt hw0 hw_le hα16 hw32 T_don z_α hhit flipW b_pole R_in R_sync R_mid r_exp d_thin
      hRin0 hRis hRsm hRmc hRmid_ρg hRmid_far hLR hak_small hr_exp_lo hr_exp_hi hd0 hd1
    have hα_c0 : α ∈ ball (0 : ℝ) (α_cut0 l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_0 l)
    have hα_n : α ∈ ball (0 : ℝ) (α_near l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_n l)
    have hα_H : α ∈ ball (0 : ℝ) (α_H l) := ball_subset_ball (hαcut_le l) hα_c0
    have hα_16 : α ∈ ball (0 : ℝ) (1 / 16) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; linarith [hαcut_le_200 l]
    have hhit_F : (Qv.Q.S.whitney l).core z_α = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α 0) :=
      hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hα_16)
    have hz_near : ‖z_α.1 - (x₀ l).1‖ < δ_far l / 4 := hαnear_spec l α hα_n z_α hhit_F
    have hF0_eq_q : (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod 0 0) = Qv.Q.q l := by
      obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l; rw [hFmod00, hq_cl]
    have hz_sep0 : c_z l * α ≤ ‖z_α.1 - (x₀ l).1‖ := by
      have h1 := hcz_bd l α hα_H 0 (mem_ball_self (hαH0 l)) z_α (x₀ l) (by linarith [hδfar_le l, hδfar0 l]) (by simp [hδW0 l])
        hhit_F ((hx₀_eq l).trans hF0_eq_q.symm)
      simpa [sub_zero, abs_of_pos hα0] using h1
    exact swFinalInstC01_straightened_delayed_poleToDonor_corner Qv hLift l (hx₀_eq l) (hδ₀0 l) (hx₀_band l)
      (hak_cd l) (hak_0 l) (hGraph l) (hδW0 l) ((hδW_le l).trans (min_le_right _ _)) (hδfar0 l) (hδfar_le l) (hδfar_le1 l)
      (hrH0 l) (hrunell0 l) (hrunell_lt l) (hcz0 l) (hLφ0 l) (hLαv0 l) (hW_inj l) (hW_bij l) (hHs_eq l) (hG_ball l) (hG_lift l)
      (hφ0_zero l) (hLφ_bd l) (hLαv_bd l) (hδfar_disj l) hZfar_sub
      (fun {_ _} h1 h2 h3 h4 h5 h6 T {_} hz1 hz2 hz3 => hZfar_cont l false h1 h2 h3 h4 h5 h6 T hz1 (by linarith) (by linarith))
      (hEucBuild l) hα0 (hα_lt.le.trans (hαcut_le_200 l)) hα_c0 hα_H hw0 hw_le hα16 hw32 T_don z_α hz_near hz_sep0
      (hG0_of l α hα_H z_α (by linarith [hδfar_le l, hδfar0 l]) hhit_F) flipW b_pole hRin0 hRis hRsm hRmc hRmid_ρg
      hRmid_far hLR hak_small hr_exp_lo hr_exp_hi hd0 hd1
  · refine ⟨fun l α hα => (hφ_cd l α (ball_subset_ball (hαcut_le_0 l) hα)).continuous, hW_bij, ?_, Z_far, hδfar_disj, ?_⟩
    · intro l α w_don hα0 hα_lt hα16 hw0 hw32 T_don z_α hhit
      have hα_c0 : α ∈ ball (0 : ℝ) (α_cut0 l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_0 l)
      have hα_n : α ∈ ball (0 : ℝ) (α_near l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_n l)
      have hα_H : α ∈ ball (0 : ℝ) (α_H l) := ball_subset_ball (hαcut_le l) hα_c0
      have hα_16 : α ∈ ball (0 : ℝ) (1 / 16) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; linarith [hαcut_le_200 l]
      have hhit_F := hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hα_16)
      have hz_near := hαnear_spec l α hα_n z_α hhit_F
      have hF0_eq_q : (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod 0 0) = Qv.Q.q l := by
        obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l; rw [hFmod00, hq_cl]
      have h1 := hcz_bd l α hα_H 0 (mem_ball_self (hαH0 l)) z_α (x₀ l) (by linarith [hδfar_le l, hδfar0 l]) (by simp [hδW0 l])
        hhit_F ((hx₀_eq l).trans hF0_eq_q.symm)
      rw [sub_zero, abs_of_pos hα0] at h1; exact (mul_pos (hcz0 l) hα0).trans_le h1
    · intro l α w_don hα0 hα_lt hw0 hw_le hα16 hw32 T_don z_α hhit q hq14
      by_cases hqr : r_unell l / 2 ≤ ‖q‖
      · left; refine ⟨hqr, ?_⟩
        have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq14).trans (by norm_num)
        have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq14).trans (by norm_num)
        have hsc : torusNormalScale (1 / 2) (torusChordMap (mk4 (q, 0))) = torusChordMap (mk4 (q, 0)) := by
          unfold torusChordMap
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) (by rw [norm_zero]; norm_num), smul_zero]
        dsimp only [Function.comp_apply]; rw [hsc]
        exact hZfar_cont l false hα0 (hα_lt.le.trans (hαcut_le_200 l)) hw0 hw_le hα16 hw32 T_don
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hqr)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num)
      · right; push Not at hqr
        have hα_c0 : α ∈ ball (0 : ℝ) (α_cut0 l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_0 l)
        have hα_n : α ∈ ball (0 : ℝ) (α_near l) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_n l)
        have hα_H : α ∈ ball (0 : ℝ) (α_H l) := ball_subset_ball (hαcut_le l) hα_c0
        have hα_16 : α ∈ ball (0 : ℝ) (1 / 16) := by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; linarith [hαcut_le_200 l]
        have hhit_F := hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hα_16)
        have hz_near := hαnear_spec l α hα_n z_α hhit_F
        have hG0 : G l α 0 = mk4 (z_α.1, 0) := hG0_of l α hα_H z_α (by linarith [hδfar_le l, hδfar0 l]) hhit_F
        have hq_u : ‖q‖ < r_unell l := by linarith [hrunell0 l]
        have hq_rH : mk4 (q, 0) ∈ ball (0 : Euc4) (r_H l) := by
          rw [mem_ball_zero_iff]; have h1 := swP1MidJ_02D2_norm_prod q 0; rw [norm_zero, add_zero] at h1
          have h2 : r_unell l < r_H l / 2 := (hrunell_lt l).trans_le (min_le_left _ _); linarith [hrH0 l]
        have hq_8 : ‖q‖ < 1 / 8 := hq_u.trans ((hrunell_lt l).trans_le (min_le_right _ _))
        let T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα16 (by norm_num) le_rfl :=
          SwarmV5.swarmLiftParTorus Qv hLift l false hα16 (by norm_num) le_rfl
        have hunit := swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref (q := q) (u := 0) hq_8 (by rw [norm_zero]; positivity)
        rw [swP1MidJ_normReparam_zero] at hunit
        set w_i := G l α (mk4 (q, 0))
        have hΦz0 : (Φ_l l).toEquiv.symm (mk4 (z_α.1, 0)) = mk4 (z_α.1, 0) := by
          change mk4 (euc4FstCLM (mk4 (z_α.1, 0)) - (a_k l (euc4SndCLM (mk4 (z_α.1, 0))) - (x₀ l).1), euc4SndCLM (mk4 (z_α.1, 0))) = _
          rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, hak_0 l, sub_self, sub_zero]
        have hsym_eq : (Φ_l l).toEquiv.symm w_i = mk4 (z_α.1, 0) + H_loc_str l α (mk4 (q, 0)) := by
          rw [hHs_eq l α (mk4 (q, 0)), hG0, hΦz0, add_sub_cancel]
        have hsnd_eq : (pr4 (H_loc_str l α (mk4 (q, 0)))).2 = (pr4 w_i).2 := by
          have h1 : (pr4 ((Φ_l l).toEquiv.symm w_i)).2 = (pr4 w_i).2 := by
            change (pr4 (mk4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          rw [← h1, hsym_eq]; change _ = euc4SndCLM (mk4 (z_α.1, 0) + H_loc_str l α (mk4 (q, 0)))
          rw [map_add, swP1MidJ_02D2_snd_mk, zero_add]; rfl
        have hfst_sym : (pr4 ((Φ_l l).toEquiv.symm w_i)).1 = z_α.1 + φ_str l α (pr4 w_i).2 := by
          have hfst_eq : (pr4 ((Φ_l l).toEquiv.symm w_i)).1 = z_α.1 + (pr4 (H_loc_str l α (mk4 (q, 0)))).1 := by
            rw [hsym_eq]; change euc4FstCLM (mk4 (z_α.1, 0) + H_loc_str l α (mk4 (q, 0))) = _
            rw [map_add, swP1MidJ_02D2_fst_mk]; rfl
          rw [hfst_eq, hCore_gr l α hα_c0 q hq_u, hsnd_eq]
        refine ⟨w_i, ball_subset_ball (half_le_self (hδW0 l).le) (hG_ball l α hα_H _ hq_rH), ?_, hfst_sym, ?_⟩
        · dsimp only [Function.comp_apply] at hunit ⊢; rw [hunit, T_ref.torusMap_eq]; exact (hG_lift l α hα_H _ hq_rH).symm
        · have h1 : (pr4 ((Φ_l l).toEquiv.symm w_i)).1 = (pr4 w_i).1 - (a_k l (pr4 w_i).2 - (x₀ l).1) := by
            change (pr4 (mk4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          rw [← sub_add_cancel (pr4 w_i).1 (a_k l (pr4 w_i).2 - (x₀ l).1), ← h1, hfst_sym]

/-- **Main `SwFinal_InstC_01` All-Corners Package (`swFinalInstC01_straightened_delayed_poleToDonor_package`)**. -/
theorem swFinalInstC01_straightened_delayed_poleToDonor_package
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph δ_req : Qv.Q.S.κ → ℝ} {a_k : Qv.Q.S.κ → Euc 2 → Euc 2}
    (hx₀_eq : ∀ l, (Qv.Q.S.whitney l).core (x₀ l) = Qv.Q.q l)
    (hδ₀0 : ∀ l, 0 < δ₀ l) (hρg0 : ∀ l, 0 < ρ_graph l) (hδreq0 : ∀ l, 0 < δ_req l)
    (hx₀_band : ∀ l, ‖(x₀ l : Euc 2)‖ + 4 * δ₀ l < Qv.Q.bandStart l)
    (hak_cd : ∀ l, ContDiff ℝ ∞ (a_k l)) (hak_0 : ∀ l, a_k l 0 = (x₀ l).1)
    (hGraph : ∀ l (u v : Euc 2), ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph l →
      ((Qv.Q.S.whitney l).extMap (mk4 (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k l v)) :
    ∃ (α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (b_q b_w_base : Qv.Q.S.κ → Bool) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
      SwFinalInstC01PkgBody Qv x₀ δ₀ ρ_graph δ_req a_k hak_cd α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv b_q b_w_base φ_str := by
  obtain ⟨α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_str, hBody, _⟩ :=
    swFinalInstC01_straightened_delayed_poleToDonor_package_ext Qv hLift hFull hx₀_eq hδ₀0 hρg0 hδreq0 hx₀_band hak_cd hak_0 hGraph
  exact ⟨α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_str, hBody⟩

end SwFinalInstC01

#print axioms swFinalInstC01_straightened_delayed_poleToDonor_package_ext
#print axioms swFinalInstC01_straightened_delayed_poleToDonor_package

end Poincare4DModern.Core
