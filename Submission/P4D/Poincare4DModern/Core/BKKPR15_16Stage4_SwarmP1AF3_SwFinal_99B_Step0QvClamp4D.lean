/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01_MidJ02DConcretePack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 0 Pure-`Qv` Parameter/Graph/Guard/CoreGraph Clamp (`SwFinal_99B_Step0QvClamp4D`, `CLAUDE-CMD-45`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0QvClamp4D`)

Unconditional pure-`Qv` existence of final `SwFinal_99B.SwFinal99BQvGraphClamp` (all 8 fields,
including `hRetBase_clear`, `hRetCyl_clear`, and straightened delayed 4-zone `hBuild_02D`) together
with the 4 pure-`Qv` core-graph witnesses (`hφ_cont`, `hW_bij`, `hzp_pos`, `hZfar_str`) eliminating
`hCG` in `SwFinal_99B_Step0Uncond4D` (`≤ 30 KiB`, strictly `[propext, Classical.choice, Quot.sound]`).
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

section Step0QvClamp

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Unconditional pure-`Qv` existence of final `SwFinal_99B.SwFinal99BQvGraphClamp` together with
all 4 straightened core-graph witnesses (`hφ_cont`, `hW_bij`, `hzp_pos`, `hZfar_str`) for direct
zero-`hCG` plug-in into `SwFinal_99B_Step0Uncond4D`. -/
theorem swFinal99B_step0_qvGraphClamp_and_coreGraph_exists
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (b_q b_w_base : Qv.Q.S.κ → Bool) (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
      (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
      SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
        δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_str ∧
      ((∀ l, ∀ α ∈ ball (0 : ℝ) (α_cut l), Continuous (φ_str l α)) ∧
       (∀ l, ∀ w ∈ ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l),
          Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w)) ∧
       (∀ l {α w : ℝ}, 0 < α → α ≤ cut_extra l →
          ∀ (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw : w ≤ 1 / 32)
            (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw) (z : ClosedD2),
            (Qv.Q.S.whitney l).core z = T.torusMap (torusChordMap 0) → 0 < ‖z.1 - (x₀ l).1‖) ∧
       ∃ Z_far : Set M,
         (∀ l, Disjoint ((Qv.Q.S.whitney l).extMap '' ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_far l)) Z_far) ∧
         (∀ l {α w : ℝ}, 0 < α → α ≤ cut_extra l →
           ∀ (hw0 : 0 < w), w ≤ α / 8 → ∀ (hα : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
             (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw32) (z_α : ClosedD2),
             (Qv.Q.S.whitney l).core z_α = T.torusMap (torusChordMap 0) →
             ∀ q : Euc 2, ‖q‖ ≤ 1 / 4 →
               let y := ((T.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) (euc2ProdToEuc4 (q, 0))
               (r_res l ≤ ‖q‖ ∧ y ∈ Z_far) ∨
               (∃ w_i ∈ ball (euc2ProdToEuc4 ((x₀ l).1, 0)) (δ_W l),
                 y = (Qv.Q.S.whitney l).extMap w_i ∧
                 (euc4ToEuc2Prod w_i).1 =
                   z_α.1 + φ_str l α (euc4ToEuc2Prod w_i).2 + (a_k l (euc4ToEuc2Prod w_i).2 - (x₀ l).1)))) := by
  classical
  -- Step 1: `S2B_03B` exact-neck local graph `(x₀, δ₀, ρ_graph, a_k)` and initial injectivity ball `δ_W₀`.
  choose x₀ δ₀ ρ_graph a_k hx₀_eq _ _ hδ₀0 hρg0 hρg_le hx₀_band hx₀_punc hak_cd hak_0 hak_δ₀ hGraph using
    fun l : Qv.Q.S.κ => s2b_exactNeck_local_graph_in_whitney Qv hLift l
  have hPull₀ (l : Qv.Q.S.κ) := swFinalInstC01_straightened_pullback_germ Qv l
    (hx₀_eq l) (hδ₀0 l) (hρg0 l) (hδ₀0 l) (hx₀_band l) (hak_cd l) (hak_0 l) (hGraph l)
  choose δ_W₀ _ _ _ _ _ hδW0 _ _ _ _ _ _ hInjW₀ _ using hPull₀
  -- Step 2: Pure-`Qv` retained-base & retained-cylinder guard `(δ_safe, ρ_safe)` on `ball (x₀, 0) δ_safe`.
  choose δ_safe ρ_safe hδs0 _ _ hρs0 hRetGuard hCylGuard using fun l : Qv.Q.S.κ =>
    swFinalInstC_exists_pureQv_retCylAndBaseGuard Qv hLift l (x₀ l) (hx₀_eq l) (hδ₀0 l) (hδW0 l)
      (hx₀_band l) (hInjW₀ l)
  -- Step 3: Call `SwFinal_InstC_01` `_ext` with `δ_req := δ_safe` so `δ_W l ≤ min (δ_safe l) (δ₀ l)`.
  obtain ⟨α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_str,
      ⟨hProp, hBuild⟩, hφ_cont, hW_bij, hzp_pos₀, Z_far, hZfar_disj, hZfar_core₀⟩ :=
    swFinalInstC01_straightened_delayed_poleToDonor_package_ext Qv hLift hEx.toFull
      hx₀_eq hδ₀0 hρg0 hδs0 hx₀_band hak_cd hak_0 hGraph
  have hαcut0 (l : Qv.Q.S.κ) : 0 < α_cut l := (hProp l).1
  have hαcut_le (l : Qv.Q.S.κ) : α_cut l ≤ 1 / 200 := (hProp l).2.1
  have hrpole0 (l : Qv.Q.S.κ) : 0 < r_pole l := (hProp l).2.2.1
  have hRcol_eq (l : Qv.Q.S.κ) : R_col l = (59 / 64 : ℝ) * r_pole l := (hProp l).2.2.2.1
  have hrunell0 (l : Qv.Q.S.κ) : 0 < r_unell l := (hProp l).2.2.2.2.1
  have hrunell_lt (l : Qv.Q.S.κ) : r_unell l < 1 / 8 := (hProp l).2.2.2.2.2.1
  have hδfar0 (l : Qv.Q.S.κ) : 0 < δ_far l := (hProp l).2.2.2.2.2.2.1
  have hδfar_le (l : Qv.Q.S.κ) : δ_far l ≤ δ_W l := (hProp l).2.2.2.2.2.2.2.1
  have hδW_min (l : Qv.Q.S.κ) : δ_W l ≤ min (δ_safe l) (δ₀ l) := (hProp l).2.2.2.2.2.2.2.2.1
  have hδW_safe (l : Qv.Q.S.κ) : δ_W l ≤ δ_safe l := (hδW_min l).trans (min_le_left _ _)
  have hδW_δ₀ (l : Qv.Q.S.κ) : δ_W l ≤ δ₀ l := (hδW_min l).trans (min_le_right _ _)
  have hcz0 (l : Qv.Q.S.κ) : 0 < c_z l := (hProp l).2.2.2.2.2.2.2.2.2.1
  have hLφ0 (l : Qv.Q.S.κ) : 0 < L_φ l := (hProp l).2.2.2.2.2.2.2.2.2.2.1
  have hLαv0 (l : Qv.Q.S.κ) : 0 < L_αv l := (hProp l).2.2.2.2.2.2.2.2.2.2.2.1
  have hInjW (l : Qv.Q.S.κ) := (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφ_bd (l : Qv.Q.S.κ) := (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφ_lip (l : Qv.Q.S.κ) := (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcz_sep := fun l => (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hρak_ex (l : Qv.Q.S.κ) : ∃ ρ_ak : ℝ, 0 < ρ_ak ∧
      ∀ v : Euc 2, ‖v‖ ≤ ρ_ak → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8 := by
    obtain ⟨r_a, hra0, hra⟩ := Metric.continuousAt_iff.mp (hak_cd l).continuous.continuousAt
      (δ_far l / 8) (by linarith [hδfar0 l])
    refine ⟨r_a / 2, half_pos hra0, fun v hv => ?_⟩
    have h1 := hra (show dist v 0 < r_a by rw [dist_zero_right]; linarith)
    rw [dist_eq_norm, hak_0 l] at h1; exact h1.le
  choose ρ_ak hρak0 hρak_bd using hρak_ex
  let r_res : Qv.Q.S.κ → ℝ := fun l => r_unell l / 2
  let cut_extra : Qv.Q.S.κ → ℝ := fun l => α_cut l / 2
  let ρ_user : Qv.Q.S.κ → ℝ := fun l =>
    min (min (1 / 4 : ℝ) (min (ρ_graph l / 2) (min (ρ_ak l / 2) (ρ_safe l / 2))))
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l))))
  have hP0 := swFinal03_tighten_midJ02D_qvParams (Qv := Qv) hαcut0 hαcut_le
    hrpole0 hRcol_eq hrunell0 hrunell_lt hδfar0 hδfar_le hcz0 hLφ0 hLαv0
  have hρ_p0 (l : Qv.Q.S.κ) : ρ_user l ≤ min (1 / 4 : ℝ)
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l)))) :=
    le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
  have hρ_g (l : Qv.Q.S.κ) : ρ_user l ≤ ρ_graph l / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_ak (l : Qv.Q.S.κ) : ρ_user l ≤ ρ_ak l / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_sf (l : Qv.Q.S.κ) : ρ_user l ≤ ρ_safe l / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP : SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv := {
    hr_pos := hP0.hr_pos, hr_le := hP0.hr_le, hr_eq := hP0.hr_eq
    hρ_pos := fun l => lt_min (lt_min (by norm_num) (lt_min (half_pos (hρg0 l)) (lt_min (half_pos (hρak0 l)) (half_pos (hρs0 l)))))
      (mul_pos (by norm_num) (lt_min (lt_min (by have := hrpole0 l; rw [hRcol_eq l]; positivity)
        (div_pos (hcz0 l) (by linarith [hLαv0 l]))) (div_pos (hδfar0 l) (by linarith [hLφ0 l]))))
    hρ_le_quarter := fun l => (min_le_left _ _).trans (min_le_left _ _)
    hRcol_bd := fun l => by linarith [hρ_p0 l, hP0.hRcol_bd l]
    hcz_bd := fun l => by nlinarith [hρ_p0 l, hP0.hcz_bd l, hLαv0 l]
    hδfar_bd := fun l => by nlinarith [hρ_p0 l, hP0.hδfar_bd l, hLφ0 l]
    hcut_pos := fun l => half_pos (hαcut0 l)
    hcut_lt_αcut := fun l => half_lt_self (hαcut0 l)
    hαcut_le := hP0.hαcut_le, hrpole_pos := hP0.hrpole_pos, hRcol_eq := hP0.hRcol_eq,
    hrunell_pos := hP0.hrunell_pos, hrunell_lt := hP0.hrunell_lt, hδfar_pos := hδfar0,
    hδfar_le := hP0.hδfar_le, hcz_pos := hP0.hcz_pos, hLφ_pos := hP0.hLφ_pos, hLαv_pos := hP0.hLαv_pos }
  refine ⟨r_res, ρ_user, cut_extra, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
    b_q, b_w_base, x₀, δ₀, ρ_graph, a_k, φ_str, {
    hP := hP
    hS2B := fun l => ⟨hx₀_eq l, hδ₀0 l, hρg0 l, hρg_le l, hx₀_band l, hx₀_punc l,
      hak_cd l, hak_0 l, hak_δ₀ l, hGraph l⟩
    hClamp := fun l => ⟨(hδfar_le l).trans (hδW_δ₀ l), by linarith [hδW_δ₀ l, hδ₀0 l],
      by linarith [hρ_g l, hρg0 l], fun v hv => hρak_bd l v (by linarith [hρ_ak l, hρak0 l]),
      hInjW l, hφ_bd l, hφ_lip l⟩
    hcz_sep := hcz_sep
    hz_near := fun l α w hα0 hαle hα16 hw0 hw32 T z hhit =>
      (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hα0 (hαle.trans_lt (half_lt_self (hαcut0 l))) hα16 hw0 hw32 T z hhit
    hRetBase_clear := fun l S1 hρS1 z hz hv =>
      hRetGuard l S1 (by linarith [hρS1, hρ_sf l, hρs0 l]) z (ball_subset_ball (hδW_safe l) hz) hv
    hRetCyl_clear := fun l R hR z hz hv =>
      hCylGuard l R (by linarith [hR, hρ_sf l, hρs0 l]) z (ball_subset_ball (hδW_safe l) hz) hv
    hBuild_02D := hBuild },
    hφ_cont, hW_bij,
    fun l α w hα0 hαle hα16 hw0 hw32 T z hhit =>
      hzp_pos₀ l hα0 (hαle.trans_lt (half_lt_self (hαcut0 l))) hα16 hw0 hw32 T z hhit,
    Z_far, hZfar_disj,
    fun l α w hα0 hαle hw0 hw_le hα16 hw32 T z hhit q hq => by
      rcases hZfar_core₀ l hα0 (hαle.trans_lt (half_lt_self (hαcut0 l))) hw0 hw_le hα16 hw32 T z hhit q hq
        with h1 | ⟨w_i, hwb, hwy, _, hwu⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w_i, hwb, hwy, hwu⟩⟩

/-- Verbatim pure-`Qv` existence of final `SwFinal_99B.SwFinal99BQvGraphClamp`. -/
theorem swFinal99B_step0_qvGraphClamp_exists
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (b_q b_w_base : Qv.Q.S.κ → Bool) (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
      (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_str : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
      SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
        δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_str := by
  obtain ⟨r_res, ρ_user, cut_extra, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
    b_q, b_w_base, x₀, δ₀, ρ_graph, a_k, φ_str, hClamp, _⟩ :=
    swFinal99B_step0_qvGraphClamp_and_coreGraph_exists hEx
  exact ⟨r_res, ρ_user, cut_extra, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
    b_q, b_w_base, x₀, δ₀, ρ_graph, a_k, φ_str, hClamp⟩

end Step0QvClamp

#print axioms Poincare4DModern.Core.swFinal99B_step0_qvGraphClamp_and_coreGraph_exists
#print axioms Poincare4DModern.Core.swFinal99B_step0_qvGraphClamp_exists

end Poincare4DModern.Core
