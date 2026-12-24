/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04_GuidedArcTubeChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_07_EmptyBandRealWallDocks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_06_SimultaneousCleanChordTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_04_MultiPatchRealWallReframe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_07_FiberImageSourceLocalV3BBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` B-Partner Two-Patch Finger Push, Empty-Band Docking & `SwBBPush_04` Reframing (`SwV3BGlue_05`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_05_BPartnerTwoPatchPushAndFlanks4D`)

Compact (`≤ 22 KB`) Link A bridge built strictly on ALREADY-COMPILED `.olean`s (`SwV3BGlue_04A/04`,
`Sub24Seal_06/07`, `SwAlphaBody_06`, `SwRootWire_06`, `SwBBPush_04`, `SwCaseAAlt_07`), uniting the
two-patch real-wall finger-push route into `SwV3BSub32_02.SwV3BSub32P1Good`:

1. **`swV3BGlue05_realWallModel_scale_e`** & **`swV3BGlue05_twoPatch_finger_in_emptyBandDock`**:
   Embeds `swV3BGlue04_realWall_twoPatch_finger_diffeo` (`e' = e_dock / 2`, `η = δ_r / 2`) literally
   inside any `Sub24Seal_07` empty-band dock `B_dock` (automatically pairwise disjoint across all
   crossings, locally finite, `sub24Seal07AllDockObstacles`-free, and donor-bank-`D/E`-free!) with
   both untouched `v6StepDKbB Qv`-clear exit-flank balls `closedBall ![±15/32, 0] (1/64)`.
2. **`swV3BGlue05_halfOffset_signMatched_preWall_shift`**:
   `GPT-V3B-39` (`SwRootWire_06`) + `GPT-V3B-40` sign-matched (`e_sgn = ±α/2`, ruling out
   `audit_opposite_label_collision`) rigid pre-wall `z₃`-shift `4*arcsin(-8α) → 4*arcsin(-4α)`
   inside `swCaseAAltRealWallChart Qv l_y 0 θ₀ (1/4)` at `r_u = 1 - η < 1` (100% `v6StepDKbB`-clear).
3. **`swV3BGlue05_simultaneous_guidedTube_dockSlides`**:
   Simultaneous `SwAlphaBody_06` + `SwV3BGlue_04A` rigid pre-wall docking slides across ALL
   crossings `p : S2BPuncIdx Sel` (both `x ≠ y` and self-hits `x = y`), stopping strictly at
   `s_dock = 1 - δ_tip < 1` inside pairwise-disjoint, locally finite, `s2bZopen`- & `s2bZcore`-free
   4D tubes with `extra05_r1WhitRadius η_fill` control diameter.
4. **`swV3BGlue05PatchChart_regular`** & **`swV3BGlue05_twoPatch_reframe_to_convexFiberImages`**:
   Certifies `Sub24Seal_06` regularity of the two rescaled finger patches `cP_u, cM_u` and wires
   them directly into `SwBBPush_04.swBBPush04_iter_reframe_smoothCap_fin` + `SwCaseAAlt_07`
   (`GPT-V3B-38` convex signed-wall fiber-image patches + automatic blending-collar & flank
   `v6StepDKbB Qv` clearance, ready for `SwV3BSub32_02.SwV3BSub32P1Good`).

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

/-! ## Section 1: Empty-Band Dock Containment & Sign-Matched Pre-Wall Rigid `z₃`-Shift -/

section EmptyBandAndPreWallShift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_c : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_c) K ι}

/-- Exact `e`-rescaling identity in `swCaseAAltRealWallModel`: scaling `e ↦ c * e` is identical
to scaling the two normal coordinates `(n₀, n₁) ↦ (c * n₀, c * n₁)`. -/
theorem swV3BGlue05_realWallModel_scale_e (θ θ₀ e c r_u w n₀ n₁ : ℝ) :
    swCaseAAltRealWallModel θ θ₀ (c * e) (WithLp.toLp 2 ![r_u, w, n₀, n₁]) =
      swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![r_u, w, c * n₀, c * n₁]) := by
  unfold swCaseAAltRealWallModel
  dsimp only
  congr 1; congr 1; apply Prod.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val]
    congr 1; congr 1; ring
  · ext i; fin_cases i
    · change w * (Real.cos (θ + c * e * n₁) / Real.cos θ) =
        w * (Real.cos (θ + e * (c * n₁)) / Real.cos θ)
      congr 2; congr 1; ring
    · change Real.sin (θ + c * e * n₁) = Real.sin (θ + e * (c * n₁))
      congr 1; ring

private def swV3BGlue05Swap03 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 3, z 1, z 2, z 0]
      invFun := fun z => WithLp.toLp 2 ![z 3, z 1, z 2, z 0]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  contDiff_toFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)
  contDiff_invFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)

/-- **Two-Patch Finger Push Contained Strictly Inside Any `Sub24Seal_07` Empty-Band Dock**:
Instantiates `swV3BGlue04_realWall_twoPatch_finger_diffeo` at `e' = e_dock / 2`, `η = δ_r / 2`,
proving its ENTIRE support lies inside `swCaseAAltRealWallChart Qv l_y θ_y θ₀ e_dock '' sub24Seal07Box δ_r`
and preserving BOTH untouched exit-flank balls `closedBall ![±15/32, 0] (1/64)` inside the dock
and disjoint from `v6StepDKbB Qv`! -/
theorem swV3BGlue05_twoPatch_finger_in_emptyBandDock
    (Qv : P1APreparedStage3Output_v5 η_c P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ_y θ₀ e_dock δ_r : ℝ}
    (hθy : |θ_y| ≤ 5 / 8) (he0 : e_dock ≠ 0) (he : |e_dock| ≤ 1 / 4)
    (hδ0 : 0 < δ_r) (hδ14 : δ_r < 1 / 4) :
    let e := (1 / 2 : ℝ) * e_dock
    let η := δ_r / 2
    let F_wall := swCaseAAltRealWallChart Qv l_y θ_y θ₀ e
    let B_dock := swCaseAAltRealWallChart Qv l_y θ_y θ₀ e_dock '' sub24Seal07Box δ_r
    let B_finger : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (1 - 2 * η) (1 + 2 * η) ∧ |z 1| < 7 / 4 ∧ |z 2| < 1 / 2 ∧ |z 3| < 15 / 16}
    let cP : Euc 2 := WithLp.toLp 2 ![0, 1 / 2]
    let cM : Euc 2 := WithLp.toLp 2 ![0, -(1 / 2)]
    let θP : ℝ := θ_y + e / 2
    let θM : ℝ := θ_y - e / 2
    let ruP : Euc 2 → ℝ := fun u => 1 - (8 * η / 3) * (u 1 - 1 / 2)
    let ruM : Euc 2 → ℝ := fun u => 1 + (8 * η / 3) * (u 1 + 1 / 2)
    let wP : Euc 2 → ℝ := fun u => (4 * u 0) * (Real.cos θP / Real.cos θ_y)
    let wM : Euc 2 → ℝ := fun u => (4 * u 0) * (Real.cos θM / Real.cos θ_y)
    ∃ Φ_finger : SmoothDiffeo4D M,
      F_wall '' B_finger ⊆ B_dock ∧
      (∀ x : M, x ∉ F_wall '' B_finger → Φ_finger x = x) ∧
      |θP| ≤ 3 / 4 ∧ |θM| ≤ 3 / 4 ∧
      (∀ u ∈ closedBall cP (5 / 16), 0 < ruP u ∧ ruP u ≤ 3 / 2 ∧ |wP u| ≤ 2 ∧
        Φ_finger (F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])) =
          swCaseAAltRealWallChart Qv l_y θP θ₀ e (WithLp.toLp 2 ![ruP u, wP u, 0, 0])) ∧
      (∀ u ∈ closedBall cM (5 / 16), 0 < ruM u ∧ ruM u ≤ 3 / 2 ∧ |wM u| ≤ 2 ∧
        Φ_finger (F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])) =
          swCaseAAltRealWallChart Qv l_y θM θ₀ e (WithLp.toLp 2 ![ruM u, wM u, 0, 0])) ∧
      Convex ℝ {u : Euc 2 | u ∈ closedBall cP (5 / 16) ∧ ruP u = 1 ∧ wP u ^ 2 + Real.sin θP ^ 2 ≤ 1} ∧
      Convex ℝ {u : Euc 2 | u ∈ closedBall cM (5 / 16) ∧ ruM u = 1 ∧ wM u ^ 2 + Real.sin θM ^ 2 ≤ 1} ∧
      (∀ u : Euc 2, |4 * u 0| < 2 → |u 1| < 1 →
        u ∉ closedBall cP (5 / 16) → u ∉ closedBall cM (5 / 16) →
        Φ_finger (F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])) ∉ v6StepDKbB Qv) ∧
      (∀ (s_fl : ℝ), (s_fl = 1 ∨ s_fl = -1) →
        ∀ u ∈ closedBall (WithLp.toLp 2 ![s_fl * (15 / 32), 0]) (1 / 64),
          let pt := F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])
          Φ_finger pt = pt ∧ pt ∈ B_dock ∧ pt ∉ v6StepDKbB Qv) := by
  intro e η F_wall B_dock B_finger cP cM θP θM ruP ruM wP wM
  have he0' : e ≠ 0 := mul_ne_zero (by norm_num) he0
  have he' : |e| ≤ 1 / 4 := by
    dsimp only [e]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hη0 : 0 < η := half_pos hδ0
  have hη1 : η ≤ 1 / 6 := by dsimp only [η]; linarith
  obtain ⟨Φ_finger, hΦ_out, hθP, hθM, hP, hM, hconvP, hconvM, hclear⟩ :=
    swV3BGlue04_realWall_twoPatch_finger_diffeo Qv hLift hCorner_pw l_y hθy he0' he' hη0 hη1
  have hsub_dock : F_wall '' B_finger ⊆ B_dock := by
    rintro _ ⟨z, hz, rfl⟩
    have hη_eq : η = δ_r / 2 := rfl
    have hz0_lo : 1 - δ_r < z 0 := by linarith [hz.1.1, hη_eq]
    have hz0_hi : z 0 < 1 + δ_r := by linarith [hz.1.2, hη_eq]
    let z' : Euc4 := WithLp.toLp 2 ![z 0, z 1, (1 / 2 : ℝ) * z 2, (1 / 2 : ℝ) * z 3]
    refine ⟨z', ⟨by change |z 0 - 1| ≤ δ_r; exact abs_le.mpr ⟨by linarith, by linarith⟩,
      by change |z 1| ≤ 2; linarith [hz.2.1], ?_⟩, ?_⟩
    · change (WithLp.toLp 2 ![(1 / 2 : ℝ) * z 2, (1 / 2 : ℝ) * z 3] : Euc 2) ∈ ClosedD2
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ) * z 2, (1 / 2 : ℝ) * z 3] : Euc 2)‖ ^ 2 =
          ((1 / 2 : ℝ) * z 2) ^ 2 + ((1 / 2 : ℝ) * z 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hz2 : z 2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hz.2.2.1, abs_nonneg (z 2)]
      have hz3 : z 3 ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hz.2.2.2, abs_nonneg (z 3)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ) * z 2, (1 / 2 : ℝ) * z 3] : Euc 2)]
    · dsimp only [F_wall, swCaseAAltRealWallChart]; congr 1
      have hz_eq : z = WithLp.toLp 2 ![z 0, z 1, z 2, z 3] := by ext i; fin_cases i <;> rfl
      conv_rhs => rw [hz_eq]
      exact (swV3BGlue05_realWallModel_scale_e θ_y θ₀ e_dock (1 / 2) (z 0) (z 1) (z 2) (z 3)).symm
  obtain ⟨_, _, hFw_inj, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y (θ := θ_y) (θ₀ := θ₀) (e := e)
      (by linarith) he0' he'
  refine ⟨Φ_finger, hsub_dock, hΦ_out, hθP, hθM, hP, hM, hconvP, hconvM, hclear, ?_⟩
  intro s_fl hs_fl u hu
  have hdu : ‖u - WithLp.toLp 2 ![s_fl * (15 / 32), 0]‖ ≤ 1 / 64 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hu0 : |u 0 - s_fl * (15 / 32)| ≤ 1 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - WithLp.toLp 2 ![s_fl * (15 / 32), 0]) 0).trans hdu
    simpa using h
  have hu1 : |u 1| ≤ 1 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - WithLp.toLp 2 ![s_fl * (15 / 32), 0]) 1).trans hdu
    simpa using h
  have h4u_gt : 7 / 4 < |4 * u 0| := by
    rcases hs_fl with rfl | rfl
    · have hlo : 29 / 64 ≤ u 0 := by linarith [(abs_le.mp hu0).1]
      rw [abs_of_pos (by linarith)]; linarith
    · have hhi : u 0 ≤ -(29 / 64) := by linarith [(abs_le.mp hu0).2]
      rw [abs_of_neg (by linarith)]; linarith
  have h4u_lt : |4 * u 0| < 2 := by
    rcases hs_fl with rfl | rfl
    · have h1 := abs_le.mp hu0; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 := abs_le.mp hu0; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let z0 : Euc4 := WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1]
  have hz0_box : z0 ∈ sub24Seal06WallBox :=
    ⟨by change 0 < 1 - η; linarith, by change 1 - η < 3 / 2; linarith, h4u_lt,
      by change |(0 : ℝ)| < 3 / 2; norm_num, by change |u 1| < 3 / 2; linarith⟩
  have hnot_img : F_wall z0 ∉ F_wall '' B_finger := by
    rintro ⟨w, hwB, hwEq⟩
    have hw_box : w ∈ sub24Seal06WallBox :=
      ⟨by linarith [hwB.1.1], by linarith [hwB.1.2], by linarith [hwB.2.1],
       by linarith [hwB.2.2.1], by linarith [hwB.2.2.2]⟩
    have hEq := hFw_inj hw_box hz0_box hwEq
    have h1 := congrArg (fun x : Euc4 => x 1) hEq
    change w 1 = 4 * u 0 at h1; linarith [hwB.2.1, h1 ▸ h4u_gt]
  have hnotP : u ∉ closedBall cP (5 / 16) := fun h => by
    have hd : ‖u - cP‖ ≤ 5 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hd
    simp only [PiLp.sub_apply, cP, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith [(abs_le.mp h1).1, (abs_le.mp hu1).2]
  have hnotM : u ∉ closedBall cM (5 / 16) := fun h => by
    have hd : ‖u - cM‖ ≤ 5 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hd
    simp only [PiLp.sub_apply, cM, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith [(abs_le.mp h1).2, (abs_le.mp hu1).1]
  have hfix : Φ_finger (F_wall z0) = F_wall z0 := hΦ_out _ hnot_img
  refine ⟨hfix, ?_, hfix ▸ hclear u h4u_lt (by linarith) hnotP hnotM⟩
  refine ⟨WithLp.toLp 2 ![1 - η, 4 * u 0, 0, (1 / 2 : ℝ) * u 1],
    ⟨by change |(1 - η) - 1| ≤ δ_r; rw [show (1 - η) - 1 = -η by ring, abs_neg, abs_of_pos hη0]; dsimp only [η]; linarith,
     by change |4 * u 0| ≤ 2; exact h4u_lt.le, ?_⟩, ?_⟩
  · change (WithLp.toLp 2 ![0, (1 / 2 : ℝ) * u 1] : Euc 2) ∈ ClosedD2
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![0, (1 / 2 : ℝ) * u 1] : Euc 2)‖ ^ 2 = ((1 / 2 : ℝ) * u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        zero_pow two_ne_zero, zero_add]
    have hu1_sq : u 1 ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, (1 / 2 : ℝ) * u 1] : Euc 2)]
  · dsimp only [F_wall, swCaseAAltRealWallChart]; congr 1
    simpa [z0, e] using (swV3BGlue05_realWallModel_scale_e θ_y θ₀ e_dock (1 / 2) (1 - η) (4 * u 0) 0 (u 1)).symm

/-- **`GPT-V3B-39` + `GPT-V3B-40` Sign-Matched Pre-Wall Rigid `z₃`-Shift**:
On any Stage-1 `.parallelTorus l_y sgn α ρ` branch, choosing sign-matched `e_sgn = ±α/2` strictly
rules out `GPT-V3B-40`'s `audit_opposite_label_collision`, avoids the own B-attaching boundary via
`SwRootWire_06`, and yields a `v6StepDKbB Qv`-clear global `SmoothDiffeo4D M` rigidly translating
`4 * arcsin(-8α) → 4 * arcsin(-4α)` inside `swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)`! -/
theorem swV3BGlue05_halfOffset_signMatched_preWall_shift
    (Qv : P1APreparedStage3Output_v5 η_c P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (k : Qv.Q.S.κ) (j_t : Fin (S1.T k).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k (j_t.cast (hG_eq k)) = .parallelTorus l_y sgn α ρ hα hρ hρ' hA hB)
    (hpar : S1.isParTorus k (j_t.cast (hG_eq k)))
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    {θ₀ η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 6) :
    let e_sgn : ℝ := if sgn then -(α / 2) else α / 2
    let θ_orig : ℝ := Real.arcsin (-(8 * α))
    let θ_half : ℝ := Real.arcsin (-(4 * α))
    let F_master := swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)
    let B_pre : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (1 - 2 * η) (1 - η / 2) ∧ |z 1| < 1 / 2 ∧ |z 2| < 3 / 8 ∧ |z 3| < 7 / 8}
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      0 < (if sgn then -ρ else ρ) * (Real.cos θ_half * Real.sin (e_sgn * q))) ∧
    (∀ (ru w : ℝ) (n : ClosedD2), 0 < ru → ru ≤ 3 / 2 → |w| ≤ 2 →
      swCaseAAltRealWallChart Qv l_y θ_half θ₀ e_sgn (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1]) ∉
        range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inr j_t, hpar⟩).map) ∧
    ∃ Φ_pre : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F_master '' B_pre → Φ_pre x = x) ∧
      Disjoint (F_master '' B_pre) (v6StepDKbB Qv) ∧
      (∀ w n₀ n₁ : ℝ, |w| ≤ 1 / 4 → |n₀| ≤ 1 / 4 → |n₁| ≤ 1 / 4 →
        Φ_pre (F_master (WithLp.toLp 2 ![1 - η, w, n₀, 4 * θ_orig + n₁])) =
          F_master (WithLp.toLp 2 ![1 - η, w, n₀, 4 * θ_half + n₁])) := by
  intro e_sgn θ_orig θ_half F_master B_pre
  have hpi := Real.pi_gt_three
  have he_le : |e_sgn| ≤ α := by
    obtain ⟨_, _, hαeq, _⟩ := S1.parTorus_eq_of_kind k (j_t.cast (hG_eq k)) hk hpar
    have hαpos : 0 < α := hαeq ▸ (hClear.1 ⟨k, _, hpar⟩).1
    dsimp only [e_sgn]; cases sgn <;> simp [abs_of_pos (half_pos hαpos)] <;> linarith
  obtain ⟨hα0, hα200, _, hθh_34, _, _⟩ := swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k
    (j_t.cast (hG_eq k)) l_y sgn hk hClear he_le
  have hθh_eq : θ_half = Real.arcsin (-(8 * (α / 2))) := by dsimp [θ_half]; congr 1; ring
  have hθh_le34 : |θ_half| ≤ 3 / 4 := hθh_eq.symm ▸ hθh_34
  have hcos_h : 0 < Real.cos θ_half := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_half)
    have h2 : θ_half ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hθh_le34, abs_nonneg θ_half]
    linarith
  have hno_coll : ∀ q : ℝ, 0 < q → q ≤ 1 →
      0 < (if sgn then -ρ else ρ) * (Real.cos θ_half * Real.sin (e_sgn * q)) := by
    intro q hq0 hq1
    have hq_pos : 0 < (α / 2) * q := mul_pos (half_pos hα0) hq0
    have hq_lt : (α / 2) * q < Real.pi := by nlinarith
    have hsin_pos : 0 < Real.sin ((α / 2) * q) := Real.sin_pos_of_pos_of_lt_pi hq_pos hq_lt
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, e_sgn]
      exact mul_pos hρ (mul_pos hcos_h hsin_pos)
    · simp only [↓reduceIte, e_sgn, neg_mul, Real.sin_neg]
      nlinarith [mul_pos hρ (mul_pos hcos_h hsin_pos)]
  have havoid : ∀ (ru w : ℝ) (n : ClosedD2), 0 < ru → ru ≤ 3 / 2 → |w| ≤ 2 →
      swCaseAAltRealWallChart Qv l_y θ_half θ₀ e_sgn (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1]) ∉
        range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inr j_t, hpar⟩).map := by
    intro ru w n hru0 hru32 hw2
    have h := (swRootWire_halfOffset_fullFiber_avoids_parBdry_B Qv hLift hCorner_pw S1 k j_t l_y sgn hk
      hClear (θ₀ := θ₀) he_le hru0 hru32 hw2 n hpar).2.2
    simpa only [show (8 * (α / 2) : ℝ) = 4 * α by ring] using h
  have hθ_bd (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 25) : |Real.arcsin (-a)| ≤ 1 / 16 := by
    have hsin : Real.sin (Real.arcsin (-a)) = -a := Real.sin_arcsin (by linarith) (by linarith)
    have hmem : Real.arcsin (-a) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)
    apply abs_le.mpr; constructor
    · by_contra! h
      have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ h
      rw [Real.sin_neg, hsin] at ht; linarith
    · by_contra! h
      have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem h
      rw [hsin] at ht; linarith
  have hθo_le : |θ_orig| ≤ 1 / 16 := hθ_bd (8 * α) (by linarith) (by linarith)
  have hθh_le : |θ_half| ≤ 1 / 16 := hθ_bd (4 * α) (by linarith) (by linarith)
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let b3 : ℝ → ℝ := swV3BGlue04Bump1D (-(5 / 8)) (5 / 8) (1 / 4)
  let b0 : ℝ → ℝ := swV3BGlue04Bump1D (1 - 3 * η / 2) (1 - 3 * η / 4) (η / 4)
  let b1 : ℝ → ℝ := swV3BGlue04Bump1D (-(1 / 4)) (1 / 4) (1 / 4)
  let b2 : ℝ → ℝ := swV3BGlue04Bump1D (-(1 / 4)) (1 / 4) (1 / 8)
  let A_sh : Euc4 → ℝ := fun z => b0 (z 3) * b1 (z 1) * b2 (z 2)
  have hAsh_cd : ContDiff ℝ ∞ A_sh :=
    (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 3)).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1))).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2))
  have hAsh_bd (z : Euc4) : |A_sh z| ≤ 1 := by
    have h1 := swV3BGlue04Bump1D_bounds (1 - 3 * η / 2) (1 - 3 * η / 4) (η / 4) (z 3)
    have h2 := swV3BGlue04Bump1D_bounds (-(1 / 4)) (1 / 4) (1 / 4) (z 1)
    have h3 := swV3BGlue04Bump1D_bounds (-(1 / 4)) (1 / 4) (1 / 8) (z 2)
    have hnn : 0 ≤ A_sh z := mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
    rw [abs_of_nonneg hnn]; dsimp only [A_sh]; nlinarith [mul_nonneg h1.1 h2.1]
  let Δ : ℝ := 4 * (θ_half - θ_orig)
  obtain ⟨g0, _, hg0_fix, _, hg0_plat⟩ := swV3BGlue04_coord0_iterShift_diffeo
    (bx := b3) (a := -(7 / 8)) (b := 7 / 8) (by norm_num)
    (swV3BGlue04Bump1D_contDiff _ _ _) (swV3BGlue04Bump1D_bounds _ _ _)
    (fun t ht => swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases ht with h | h <;> [left; right] <;> linarith))
    hAsh_cd hAsh_bd (fun z₁ z₂ h1 h2 h3 => by simp [A_sh, h1, h2, h3]) Δ
  let g_pre : SmoothEucDiffeo 4 := (swV3BGlue05Swap03.trans g0).trans swV3BGlue05Swap03
  have hg_id : ∀ z : Euc4, z ∉ B_pre → g_pre.toEquiv z = z := fun z hz => by
    have hcase : ¬ (z 0 ∈ Set.Ioo (1 - 2 * η) (1 - η / 2)) ∨ 1 / 2 ≤ |z 1| ∨ 3 / 8 ≤ |z 2| ∨ 7 / 8 ≤ |z 3| := by
      by_contra hall; push Not at hall; exact hz hall
    change swV3BGlue05Swap03.toEquiv (g0.toEquiv (swV3BGlue05Swap03.toEquiv z)) = z
    have hfix : g0.toEquiv (swV3BGlue05Swap03.toEquiv z) = swV3BGlue05Swap03.toEquiv z := hg0_fix _ (by
      rcases hcase with h0 | h1 | h2 | h3
      · right; simp only [Set.mem_Ioo, not_and_or, not_lt] at h0
        have hb0 : b0 (z 0) = 0 := swV3BGlue04Bump1D_eq_zero (by linarith)
          (by rcases h0 with h | h <;> [left; right] <;> linarith)
        simp [A_sh, swV3BGlue05Swap03, hb0]
      · right; have hb1 : b1 (z 1) = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith)
        simp [A_sh, swV3BGlue05Swap03, hb1]
      · right; have hb2 : b2 (z 2) = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h2 with h | h <;> [right; left] <;> linarith)
        simp [A_sh, swV3BGlue05Swap03, hb2]
      · left; change b3 (z 3) = 0
        exact swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h3 with h | h <;> [right; left] <;> linarith))
    rw [hfix]; exact swV3BGlue05Swap03.toEquiv.left_inv z
  let K_pre : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (1 - 2 * η) (1 - η / 2) ∧ |z 1| ≤ 1 / 2 ∧ |z 2| ≤ 3 / 8 ∧ |z 3| ≤ 7 / 8}
  have hB_open : IsOpen B_pre :=
    (isOpen_Ioo.preimage (hproj 0).continuous).inter
      ((isOpen_lt (hproj 1).continuous.abs continuous_const).inter
        ((isOpen_lt (hproj 2).continuous.abs continuous_const).inter
          (isOpen_lt (hproj 3).continuous.abs continuous_const)))
  have hK_cpt : IsCompact K_pre := by
    have hEq : K_pre = (EuclideanSpace.equiv (Fin 4) ℝ).symm '' Set.pi Set.univ (fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => Set.Icc (1 - 2 * η) (1 - η / 2)
        | ⟨1, _⟩ => Set.Icc (-(1 / 2)) (1 / 2)
        | ⟨2, _⟩ => Set.Icc (-(3 / 8)) (3 / 8)
        | ⟨3, _⟩ => Set.Icc (-(7 / 8)) (7 / 8)) := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩
        refine ⟨fun i => z i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i; exact h0; exact abs_le.mp h1; exact abs_le.mp h2; exact abs_le.mp h3
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hv 0 (mem_univ _), abs_le.mpr (hv 1 (mem_univ _)),
          abs_le.mpr (hv 2 (mem_univ _)), abs_le.mpr (hv 3 (mem_univ _))⟩
    rw [hEq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  have hBK : B_pre ⊆ K_pre := fun _ h => ⟨Set.Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_pre ⊆ sub24Seal06WallBox := fun _ h =>
    ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  obtain ⟨hFw_cd, hFw_bij, hFw_inj, _, hFw_iff⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y
      (θ := 0) (θ₀ := θ₀) (e := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Φ_pre, hΦ_on, hΦ_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    sub24Seal06WallBox_isOpen hB_open hK_cpt hBK hKU hFw_cd hFw_bij hFw_inj g_pre hg_id
  refine ⟨hno_coll, havoid, Φ_pre, hΦ_out, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    let n : ClosedD2 := ⟨WithLp.toLp 2 ![z 2, z 3], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![z 2, z 3] : Euc 2)‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hz2 : z 2 ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hz.2.2.1, abs_nonneg (z 2)]
      have hz3 : z 3 ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hz.2.2.2, abs_nonneg (z 3)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2, z 3] : Euc 2)]⟩
    exact absurd hmem (by
      have hz_eq : z = WithLp.toLp 2 ![z 0, z 1, n.1 0, n.1 1] := by ext i; fin_cases i <;> rfl
      rw [hz_eq, hFw_iff (z 0) (z 1) n (by linarith [hz.1.1]) (by linarith [hz.1.2]) (by linarith [hz.2.1])]
      intro h; linarith [h.1, hz.1.2])
  · intro w n₀ n₁ hw hn₀ hn₁
    let z0 : Euc4 := WithLp.toLp 2 ![1 - η, w, n₀, 4 * θ_orig + n₁]
    have hz0K : z0 ∈ K_pre :=
      ⟨⟨by change 1 - 2 * η ≤ 1 - η; linarith, by change 1 - η ≤ 1 - η / 2; linarith⟩,
       by change |w| ≤ 1 / 2; linarith, by change |n₀| ≤ 3 / 8; linarith,
       by change |4 * θ_orig + n₁| ≤ 7 / 8
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)⟩
    rw [hΦ_on z0 hz0K]
    have hA1 : A_sh (swV3BGlue05Swap03.toEquiv z0) = 1 := by
      have h0 : b0 (1 - η) = 1 := swV3BGlue04Bump1D_eq_one (by linarith) (by linarith) (by linarith)
      have h1 : b1 w = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hw).1 (abs_le.mp hw).2
      have h2 : b2 n₀ = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hn₀).1 (abs_le.mp hn₀).2
      change b0 (1 - η) * b1 w * b2 n₀ = 1; rw [h0, h1, h2]; ring
    have hp := hg0_plat (-(5 / 8)) (5 / 8)
      (fun t ht => swV3BGlue04Bump1D_eq_one (by norm_num) ht.1 ht.2)
      (swV3BGlue05Swap03.toEquiv z0)
      (by change -(5 / 8) ≤ 4 * θ_orig + n₁; linarith [(abs_le.mp hθo_le).1, (abs_le.mp hn₁).1])
      (by change 4 * θ_orig + n₁ ≤ 5 / 8; linarith [(abs_le.mp hθo_le).2, (abs_le.mp hn₁).2])
      (by change -(5 / 8) ≤ 4 * θ_orig + n₁ + Δ * A_sh (swV3BGlue05Swap03.toEquiv z0)
          rw [hA1, mul_one]; dsimp [Δ]; linarith [(abs_le.mp hθh_le).1, (abs_le.mp hn₁).1])
      (by change 4 * θ_orig + n₁ + Δ * A_sh (swV3BGlue05Swap03.toEquiv z0) ≤ 5 / 8
          rw [hA1, mul_one]; dsimp [Δ]; linarith [(abs_le.mp hθh_le).2, (abs_le.mp hn₁).2])
    change F_master (swV3BGlue05Swap03.toEquiv (g0.toEquiv (swV3BGlue05Swap03.toEquiv z0))) = _
    rw [hp, hA1]; congr 1; ext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · change 4 * θ_orig + n₁ + 4 * (θ_half - θ_orig) * 1 = 4 * θ_half + n₁; ring

end EmptyBandAndPreWallShift

/-! ## Section 2: Simultaneous `SwAlphaBody_06` + `SwV3BGlue_04A` Guided-Tube Pre-Wall Docking Slides -/

section SimultaneousGuidedSlides

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Simultaneous Guided-Tube Pre-Wall Docking Slides (`swV3BGlue05_simultaneous_guidedTube_dockSlides`)**:
Across ALL crossings `p : S2BPuncIdx Sel` simultaneously (both distinct `x ≠ y` and self-hits `x = y`),
stops strictly before `s = 1` at `s_dock = 1 - δ_tip ∈ (0, 1)`, building pairwise-disjoint, locally
finite, `s2bZopen Qv S1`- & `s2bZcore sep (y p)`-free global `SmoothDiffeo4D M` slides `Φ_slide p`
with automatic `extra05_r1WhitRadius η_fill` control diameter. -/
theorem swV3BGlue05_simultaneous_guidedTube_dockSlides
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ)
    (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p)
    {δ_tip : ℝ} (hδ0 : 0 < δ_tip) (hδ1 : δ_tip < 1) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let K_int : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (1 - δ_tip) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2)
      (t_max ε_int δ_box : S2BPuncIdx Sel → ℝ)
      (Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4)
      (Φ_slide : S2BPuncIdx Sel → SmoothDiffeo4D M),
      (∀ i, ‖d i‖ = 1) ∧ (∀ p, 0 < t_max p) ∧ (∀ p, 0 < ε_int p) ∧ (∀ p, 0 < δ_box p) ∧
      let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
      let U_int : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε_int p) K_int
      Pairwise (Disjoint on fun p => Φ_tube p '' U_int p) ∧
      LocallyFinite (fun p => Φ_tube p '' U_int p) ∧
      (∀ p, HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (G.C (y p)).disc.framing ∪ Φ_tube p '' U_int p)) ∧
      (∀ p, Disjoint (Φ_tube p '' U_int p) (s2bZcore sep (y p))) ∧
      (∀ p, Disjoint (Φ_tube p '' U_int p) (s2bZopen Qv S1)) ∧
      (∀ p x, x ∉ Φ_tube p '' U_int p → Φ_slide p x = x) ∧
      (∀ p, Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C p.1).disc.core p.2.1) ∧
      (∀ p (t y₁ : ℝ) (w : Euc 2), |t| ≤ δ_box p → |y₁| ≤ δ_box p → ‖w‖ ≤ δ_box p →
        Φ_slide p (Φ_tube p (WithLp.toLp 2 ![t, y₁, w 0, w 1])) =
          Φ_tube p (WithLp.toLp 2 ![(1 - δ_tip) + t, y₁, w 0, w 1])) := by
  classical
  intro y K_int
  obtain ⟨d, t_max, ε, ε_int, _, Ψ_aff, hd, ht0, _, hεint, _, _, hcd, hbij, hinj,
      hpw, hlf, hdiam, hZc, hInt, _, h0, _⟩ :=
    swAlphaBody06_actual_simultaneous_straightTubeCharts hFull G Sel r_src r_ch hr_src hr_ch hδ0 hδ1
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let U_int : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε_int p) K_int
  have hslide_ex : ∀ p : S2BPuncIdx Sel, ∃ Φ_s : SmoothDiffeo4D M,
      (∀ x, x ∉ Φ_tube p '' U_int p → Φ_s x = x) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ ε_int p / 16 → |y₁| ≤ ε_int p / 16 → ‖w‖ ≤ ε_int p / 16 →
        Φ_s (Φ_tube p (WithLp.toLp 2 ![t, y₁, w 0, w 1])) =
          Φ_tube p (WithLp.toLp 2 ![(1 - δ_tip) + t, y₁, w 0, w 1])) := by
    intro p
    have hεp : 0 < ε_int p := (hεint p).1
    have hsub : U_int p ⊆ Metric.thickening (ε p)
        {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := (hInt p).1
    have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - ε_int p / 8 - ε_int p / 8)
        ((1 - δ_tip) + ε_int p / 8 + ε_int p / 8) ∧
        z 1 ∈ Set.Icc (-(3 * (ε_int p / 16))) (3 * (ε_int p / 16)) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ε_int p / 4} ⊆ U_int p := by
      intro z hz
      rw [Metric.mem_thickening_iff]
      let t₀ : ℝ := max 0 (min (1 - δ_tip) (z 0))
      refine ⟨WithLp.toLp 2 ![t₀, 0, 0, 0], ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
        rfl, rfl, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have h0_le : |z 0 - t₀| ≤ ε_int p / 4 := by
        dsimp only [t₀]
        by_cases hlo : z 0 ≤ 0
        · rw [min_eq_right (by linarith), max_eq_left hlo]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
        · by_cases hhi : 1 - δ_tip ≤ z 0
          · rw [min_eq_left hhi, max_eq_right (by linarith)]; exact abs_le.mpr ⟨by linarith, by linarith [hz.1.2]⟩
          · rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo), sub_self, abs_zero]; linarith
      have h1_le : |z 1| ≤ 3 * (ε_int p / 16) := abs_le.mpr hz.2.1
      have h23_sq : z 2 ^ 2 + z 3 ^ 2 ≤ (ε_int p / 4) ^ 2 := by
        have hn : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ (ε_int p / 4) ^ 2 := by
          nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
        simpa [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] using hn
      have hsq : ‖z - WithLp.toLp 2 ![t₀, 0, 0, 0]‖ ^ 2 = (z 0 - t₀) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [Real.norm_eq_abs, sq_abs]
      have h0sq : (z 0 - t₀) ^ 2 ≤ (ε_int p / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - t₀)]
      have h1sq : z 1 ^ 2 ≤ (3 * (ε_int p / 16)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      nlinarith [norm_nonneg (z - WithLp.toLp 2 ![t₀, 0, 0, 0])]
    obtain ⟨Φ_s, hΦ_out, _, hΦ_sh⟩ := swV3BGlue04_guidedTube_slide_diffeo Metric.isOpen_thickening
      ((hcd p).mono hsub) (fun z hz => hbij p z (hsub hz)) ((hinj p).mono hsub)
      (s₀ := 0) (s₁ := 1 - δ_tip) (r_t := ε_int p / 8) (δ_t := ε_int p / 8)
      (r_s := 3 * (ε_int p / 16)) (r_in := ε_int p / 16) (r_out := ε_int p / 4)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hK_sub
    refine ⟨Φ_s, fun x hx => hΦ_out x fun ⟨z, hz, hzEq⟩ => hx ⟨z, hK_sub ⟨Set.Ioo_subset_Icc_self hz.1,
      Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩, hzEq⟩, fun t y₁ w ht hy₁ hw => ?_⟩
    simpa only [zero_add] using hΦ_sh t y₁ w (by linarith) (by linarith) hw
  choose Φ_slide hslide_out hslide_sh using hslide_ex
  refine ⟨d, t_max, ε_int, fun p => ε_int p / 16, Ψ_aff, Φ_slide, hd, ht0,
    fun p => (hεint p).1, fun p => by linarith [(hεint p).1], ?_, ?_, ?_, ?_, ?_, hslide_out, h0, hslide_sh⟩
  · intro p q hpq
    exact (hpw hpq).mono (Set.image_mono (hInt p).1) (Set.image_mono (hInt q).1)
  · exact hlf.subset fun p => Set.image_mono (hInt p).1
  · intro p
    exact (hdiam p).mono (Set.union_subset_union_right _ (Set.image_mono (hInt p).1))
  · intro p
    exact (hZc p).mono_left (Set.image_mono (hInt p).1)
  · exact fun p => (hInt p).2

end SimultaneousGuidedSlides

/-! ## Section 3: Rescaled Two-Patch `SwV3BGlue_04` Charts → `SwBBPush_04` Reframing & Convex Fiber Images -/

section TwoPatchReframeToV3B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_c : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_c) K ι}

/-- Affine 4D map turning local source coordinates `(u, n)` around `c₀` (scale `R_loc`) into the
`(r_u, w, n₀, n₁)` parameters of the top (`isM = false`) or bottom (`isM = true`) `SwV3BGlue_04` wall patch. -/
def swV3BGlue05PatchAff (θ_y e η R_loc : ℝ) (c₀ : Euc 2) (isM : Bool) (z : Euc4) : Euc4 :=
  let s : ℝ := 9 / (8 * R_loc)
  let θ_s : ℝ := if isM then θ_y - e / 2 else θ_y + e / 2
  let ru_s : ℝ := if isM then 1 + (8 * η / 3) * (s * (z 1 - c₀ 1) + 1 / 2)
    else 1 - (8 * η / 3) * (s * (z 1 - c₀ 1) - 1 / 2)
  let w_s : ℝ := (4 * (s * (z 0 - c₀ 0))) * (Real.cos θ_s / Real.cos θ_y)
  WithLp.toLp 2 ![ru_s, w_s, z 2, z 3]

/-- Rescaled real-wall chart matching `SwV3BGlue_04`'s two finger patches (`isM = false` / `true`). -/
def swV3BGlue05PatchChart (Qv : P1APreparedStage3Output_v5 η_c P)
    (l_y : Qv.Q.S.κ) (θ_y θ₀ e η R_loc : ℝ) (c₀ : Euc 2) (isM : Bool) (z : Euc4) : M :=
  swCaseAAltRealWallChart Qv l_y (if isM then θ_y - e / 2 else θ_y + e / 2) θ₀ e
    (swV3BGlue05PatchAff θ_y e η R_loc c₀ isM z)

/-- `Sub24Seal_06` regularity (`IsOpen`, `ContMDiffOn ∞`, `Bijective fderiv`) of `swV3BGlue05PatchChart`
on the open preimage `swV3BGlue05PatchAff ⁻¹' sub24Seal06WallBox`! -/
theorem swV3BGlue05PatchChart_regular
    (Qv : P1APreparedStage3Output_v5 η_c P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ_y θ₀ e η R_loc : ℝ} (c₀ : Euc 2) (isM : Bool)
    (hθy : |θ_y| ≤ 5 / 8) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4) (hη0 : 0 < η) (hR0 : 0 < R_loc) :
    let L := swV3BGlue05PatchAff θ_y e η R_loc c₀ isM
    let U := L ⁻¹' sub24Seal06WallBox
    let Fw := swV3BGlue05PatchChart Qv l_y θ_y θ₀ e η R_loc c₀ isM
    IsOpen U ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Fw U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Fw z) ∘ Fw) z)) := by
  intro L U Fw
  let θ_s : ℝ := if isM then θ_y - e / 2 else θ_y + e / 2
  have hθs_le : |θ_s| ≤ 3 / 4 := by
    have he2 : |e / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    dsimp only [θ_s]; cases isM
    · exact (abs_add_le θ_y (e / 2)).trans (by linarith)
    · exact (abs_sub θ_y (e / 2)).trans (by linarith)
  have hcos_pos (t : ℝ) (ht : |t| ≤ 3 / 4) : 0 < Real.cos t := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    linarith
  have hcos_y : Real.cos θ_y ≠ 0 := (hcos_pos θ_y (by linarith)).ne'
  have hcos_s : Real.cos θ_s ≠ 0 := (hcos_pos θ_s hθs_le).ne'
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hL_cd : ContDiff ℝ ∞ L := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · dsimp only [L, swV3BGlue05PatchAff]; cases isM
      · exact contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul ((hproj 1).sub contDiff_const)).sub contDiff_const))
      · exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul ((hproj 1).sub contDiff_const)).add contDiff_const))
    · dsimp only [L, swV3BGlue05PatchAff]
      exact (contDiff_const.mul (contDiff_const.mul ((hproj 0).sub contDiff_const))).mul contDiff_const
    · exact hproj 2
    · exact hproj 3
  let s : ℝ := 9 / (8 * R_loc)
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  let Linv : Euc4 → Euc4 := fun w =>
    WithLp.toLp 2 ![
      c₀ 0 + w 1 * (Real.cos θ_y / Real.cos θ_s) / (4 * s),
      c₀ 1 + (if isM then ((w 0 - 1) / (8 * η / 3) - 1 / 2) / s
        else ((1 - w 0) / (8 * η / 3) + 1 / 2) / s),
      w 2, w 3]
  have hLinv_cd : ContDiff ℝ ∞ Linv := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (((hproj 1).mul contDiff_const).div_const _)
    · dsimp only [Linv]; cases isM
      · exact contDiff_const.add ((((contDiff_const.sub (hproj 0)).div_const _).add contDiff_const).div_const _)
      · exact contDiff_const.add (((((hproj 0).sub contDiff_const).div_const _).sub contDiff_const).div_const _)
    · exact hproj 2
    · exact hproj 3
  have hLI (z : Euc4) : Linv (L z) = z := by
    ext i; fin_cases i
    · change c₀ 0 + (4 * (s * (z 0 - c₀ 0)) * (Real.cos θ_s / Real.cos θ_y)) *
        (Real.cos θ_y / Real.cos θ_s) / (4 * s) = z 0
      field_simp [hs0, hcos_y, hcos_s]; ring
    · dsimp only [Linv, L, swV3BGlue05PatchAff]
      cases isM
      · change c₀ 1 + ((1 - (1 - 8 * η / 3 * (s * (z 1 - c₀ 1) - 1 / 2))) / (8 * η / 3) + 1 / 2) / s = z 1
        field_simp [hs0, hη0.ne']; ring
      · change c₀ 1 + ((1 + 8 * η / 3 * (s * (z 1 - c₀ 1) + 1 / 2) - 1) / (8 * η / 3) - 1 / 2) / s = z 1
        field_simp [hs0, hη0.ne']; ring
    · rfl
    · rfl
  have hIL (w : Euc4) : L (Linv w) = w := by
    ext i; fin_cases i
    · dsimp only [L, swV3BGlue05PatchAff, Linv]
      cases isM
      · change 1 - 8 * η / 3 * (s * (c₀ 1 + ((1 - w 0) / (8 * η / 3) + 1 / 2) / s - c₀ 1) - 1 / 2) = w 0
        field_simp [hs0, hη0.ne']; ring
      · change 1 + 8 * η / 3 * (s * (c₀ 1 + ((w 0 - 1) / (8 * η / 3) - 1 / 2) / s - c₀ 1) + 1 / 2) = w 0
        field_simp [hs0, hη0.ne']; ring
    · change 4 * (s * (c₀ 0 + w 1 * (Real.cos θ_y / Real.cos θ_s) / (4 * s) - c₀ 0)) *
        (Real.cos θ_s / Real.cos θ_y) = w 1
      field_simp [hs0, hcos_y, hcos_s]; ring
    · rfl
    · rfl
  obtain ⟨hBase_cd, hBase_bij, _, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y hθs_le he0 he
  refine ⟨sub24Seal06WallBox_isOpen.preimage hL_cd.continuous,
    hBase_cd.comp hL_cd.contMDiff.contMDiffOn (fun _ hz => hz), fun z hz => ?_⟩
  have hL_diff : DifferentiableAt ℝ L z := hL_cd.differentiable (by simp) z
  have hI_diff : DifferentiableAt ℝ Linv (L z) := hLinv_cd.differentiable (by simp) (L z)
  have hL_bij : Function.Bijective (fderiv ℝ L z) := by
    have hcomp1 : (fderiv ℝ Linv (L z)).comp (fderiv ℝ L z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hI_diff hL_diff, show Linv ∘ L = id from funext hLI, fderiv_id]
    have hL_diff' : DifferentiableAt ℝ L (Linv (L z)) := hL_cd.differentiable (by simp) (Linv (L z))
    have hcomp2 : (fderiv ℝ L z).comp (fderiv ℝ Linv (L z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have h0 : (fderiv ℝ L (Linv (L z))).comp (fderiv ℝ Linv (L z)) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp (L z) hL_diff' hI_diff, show L ∘ Linv = id from funext hIL, fderiv_id]
      rwa [hLI] at h0
    exact ⟨Function.LeftInverse.injective (fun v => by simpa using ContinuousLinearMap.ext_iff.mp hcomp1 v),
      Function.RightInverse.surjective (fun v => by simpa using ContinuousLinearMap.ext_iff.mp hcomp2 v)⟩
  have hBase_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (swCaseAAltRealWallChart Qv l_y θ_s θ₀ e) (L z) :=
    hBase_cd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds hz)
  have hBase_diff : DifferentiableAt ℝ
      (chartAt Euc4 (swCaseAAltRealWallChart Qv l_y θ_s θ₀ e (L z)) ∘
        swCaseAAltRealWallChart Qv l_y θ_s θ₀ e) (L z) := by
    have hc := (contMDiffAt_iff.mp hBase_md).2
    simpa [extChartAt, modelWithCornersSelf_coe] using
      (hc.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hchain : fderiv ℝ (chartAt Euc4 (Fw z) ∘ Fw) z =
      (fderiv ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l_y θ_s θ₀ e (L z)) ∘
        swCaseAAltRealWallChart Qv l_y θ_s θ₀ e) (L z)).comp (fderiv ℝ L z) :=
    fderiv_comp z hBase_diff hL_diff
  rw [hchain]
  exact (hBase_bij (L z) hz).comp hL_bij

/-- **Two-Patch `SwV3BGlue_04` → `SwBBPush_04` Reframing & `SwCaseAAlt_07` Convex Fiber-Image Bridge**:
Given ANY `C_push : SmoothCap4D b` whose 2D core carries the two rescaled `SwV3BGlue_04` finger
patches on `cP_u, cM_u` (radius `(5 / 18) * R_loc` inside `ball c₀ R_loc ⊂ ball 0 R_bdy`),
automatically discharges `Sub24Seal_06` regularity AND blending-collar `v6StepDKbB Qv` clearance on
`closedBall c_± ((19/72) * R_loc) \ ball c_± ((1/4) * R_loc)`, runs `SwBBPush_04.swBBPush04_iter_reframe_smoothCap_fin`
(`m = 2`), and outputs a reframed `C' : SmoothCap4D b` with exact `GPT-V3B-38` convex signed-wall
fiber-image patches on BOTH balls + full `v6StepDKbB Qv` clearance everywhere outside (including
both untouched exit flanks)! -/
theorem swV3BGlue05_twoPatch_reframe_to_convexFiberImages
    (Qv : P1APreparedStage3Output_v5 η_c P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L_obs : Set M} (hL_cl : IsClosed L_obs) {b : FramedDiskBoundary M L_obs} (C_push : SmoothCap4D b)
    {R_bdy R_loc : ℝ} (hRb1 : R_bdy < 1) (c₀ : Euc 2) (hR0 : 0 < R_loc)
    (hc₀_in : ‖c₀‖ + R_loc < R_bdy)
    (l_y : Qv.Q.S.κ) {θ_y θ₀ e η : ℝ}
    (hθy : |θ_y| ≤ 5 / 8) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4) (hη0 : 0 < η) (hη1 : η ≤ 1 / 6)
    (r_G : Fin 2 → ℝ) (hrG : ∀ i, 0 < r_G i)
    (G : Fin 2 → Euc4 → Euc4)
    (sgn_n φ₀ : Fin 2 → ℝ) (hsgn : ∀ i, sgn_n i = 1 ∨ sgn_n i = -1) :
    let isM : Fin 2 → Bool := fun i => decide (i = 1)
    let c : Fin 2 → Euc 2 := fun i =>
      c₀ + (8 * R_loc / 9) • WithLp.toLp 2 ![0, if isM i then -(1 / 2) else 1 / 2]
    let D_r : ℝ := (1 / 4) * R_loc
    let R_mid : ℝ := (19 / 72) * R_loc
    let R_out : ℝ := (5 / 18) * R_loc
    let θ_of : Fin 2 → ℝ := fun i => if isM i then θ_y - e / 2 else θ_y + e / 2
    let Fw : Fin 2 → Euc4 → M := fun i => swV3BGlue05PatchChart Qv l_y θ_y θ₀ e η R_loc c₀ (isM i)
    let Uw : Fin 2 → Set Euc4 := fun i => swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) ⁻¹' sub24Seal06WallBox
    (∀ i, ContDiffOn ℝ ∞ (G i) {z : Euc4 | ‖euc4FstCLM z - c i‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G i}) →
    (∀ i z, ‖euc4FstCLM z - c i‖ < R_out → ‖euc4SndCLM z‖ < r_G i → G i z ∈ Uw i) →
    (∀ i z, ‖euc4FstCLM z - c i‖ < R_out → ‖euc4SndCLM z‖ < r_G i → Fw i (G i z) = C_push.disc.extMap z) →
    (∀ i (u : Euc 2), ‖u - c i‖ < R_out → G i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) →
    (∀ i (u : Euc 2), ‖u - c i‖ < R_out → 0 < sgn_n i * swBBPush03Det2 (swBBPush03NormJac (G i) u)) →
    (∀ i (u : Euc 2), ‖u - c i‖ < R_out →
      let A := swBBPush03NormJac (G i) u
      0 < Real.cos (φ₀ i) * (sgn_n i * A 0 0 + A 1 1) + Real.sin (φ₀ i) * (A 1 0 - sgn_n i * A 0 1)) →
    (∀ u : Euc 2, ‖u‖ < 1 → (∀ i : Fin 2, R_mid ≤ ‖u - c i‖) →
      ∀ v : ClosedD2, C_push.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) →
    ∃ (C' : SmoothCap4D b) (ρ_ext : Euc 2 → ℝ),
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C_push.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin 2, R_mid ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z = C_push.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      (∀ i : Fin 2, |θ_of i| ≤ 3 / 4) ∧
      (∀ i (u : Euc 2), u ∈ closedBall (c i) D_r →
        let zL := swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u, 0))
        0 < zL 0 ∧ zL 0 ≤ 3 / 2 ∧ |zL 1| ≤ 2 ∧
        ∀ v : ClosedD2, ∃ n : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
            swCaseAAltRealWallChart Qv l_y (θ_of i) θ₀ e (WithLp.toLp 2 ![zL 0, zL 1, n.1 0, n.1 1])) ∧
      (∀ i : Fin 2, Convex ℝ {u : Euc 2 | u ∈ closedBall (c i) D_r ∧
        let zL := swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u, 0))
        zL 0 = 1 ∧ zL 1 ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}) ∧
      (∀ u : Euc 2, ‖u‖ < 1 → (∀ i : Fin 2, u ∉ closedBall (c i) D_r) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  intro isM c D_r R_mid R_out θ_of Fw Uw hG_cd hG_maps hG_eq hG_core hdet hw₀ hOut_C
  have hθ_of (i : Fin 2) : |θ_of i| ≤ 3 / 4 := by
    have he2 : |e / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    dsimp only [θ_of]; cases isM i
    · exact (abs_add_le θ_y (e / 2)).trans (by linarith)
    · exact (abs_sub θ_y (e / 2)).trans (by linarith)
  have hcos_y : (3 / 4 : ℝ) < Real.cos θ_y := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_y)
    have h2 : θ_y ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ_y]
    linarith
  have hcos_s (i : Fin 2) : 0 < Real.cos (θ_of i) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_of i)
    have h2 : (θ_of i) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hθ_of i, abs_nonneg (θ_of i)]
    linarith
  have hc_norm (i : Fin 2) : ‖c i‖ + R_out < R_bdy := by
    have hci : ‖c i - c₀‖ = (4 / 9) * R_loc := by
      dsimp only [c]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnv : ‖(WithLp.toLp 2 ![0, if isM i then -(1 / 2) else 1 / 2] : Euc 2)‖ = 1 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![0, if isM i then -(1 / 2) else 1 / 2] : Euc 2)‖ ^ 2 = (1 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; cases isM i <;> simp <;> norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![0, if isM i then -(1 / 2) else 1 / 2] : Euc 2)]
      rw [hnv]; ring
    have htri := norm_add_le (c i - c₀) c₀; rw [sub_add_cancel] at htri
    dsimp only [R_out]; linarith
  have hc_disj : Pairwise fun i j : Fin 2 => R_out + R_out < ‖c i - c j‖ := by
    intro i j hij
    have hdiff : ‖c i - c j‖ = (8 / 9) * R_loc := by
      have hsq : ‖c i - c j‖ ^ 2 = ((8 / 9) * R_loc) ^ 2 := by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [c, isM, Real.norm_eq_abs, sq_abs]; ring
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [c, isM, Real.norm_eq_abs, sq_abs]; ring
        · exact False.elim (hij rfl)
      nlinarith [norm_nonneg (c i - c j)]
    dsimp only [R_out]; linarith
  have hbounds (i : Fin 2) (u : Euc 2) (hu : u ∈ closedBall (c i) R_mid) :
      let zL := swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u, 0))
      0 < zL 0 ∧ zL 0 ≤ 3 / 2 ∧ |zL 1| ≤ 2 := by
    have hdu : ‖u - c i‖ ≤ (19 / 72) * R_loc := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c₀ 0| ≤ (19 / 72) * R_loc := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c i) 0).trans hdu
      simpa [c] using h
    have hu1 : |u 1 - (c₀ 1 + (8 * R_loc / 9) * (if isM i then -(1 / 2) else 1 / 2))| ≤ (19 / 72) * R_loc := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c i) 1).trans hdu
      simpa [c] using h
    have h1_hat : |(9 / (8 * R_loc)) * (u 1 - c₀ 1) - (if isM i then -(1 / 2) else 1 / 2)| ≤ 19 / 64 := by
      have hEq : (9 / (8 * R_loc)) * (u 1 - c₀ 1) - (if isM i then -(1 / 2) else 1 / 2) =
          (9 / (8 * R_loc)) * (u 1 - (c₀ 1 + (8 * R_loc / 9) * (if isM i then -(1 / 2) else 1 / 2))) := by
        field_simp [hR0.ne']; ring
      rw [hEq, abs_mul, abs_of_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hu1 (show (0 : ℝ) ≤ 9 / (8 * R_loc) by positivity)
      have hr : (9 / (8 * R_loc)) * ((19 / 72) * R_loc) = 19 / 64 := by field_simp [hR0.ne']; ring
      linarith
    have h0_hat : |(9 / (8 * R_loc)) * (u 0 - c₀ 0)| ≤ 19 / 64 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hu0 (show (0 : ℝ) ≤ 9 / (8 * R_loc) by positivity)
      have hr : (9 / (8 * R_loc)) * ((19 / 72) * R_loc) = 19 / 64 := by field_simp [hR0.ne']; ring
      linarith
    refine ⟨?_, ?_, ?_⟩
    · cases hM : isM i
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at h1_hat
        have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ false (euc2ProdToEuc4 (u, 0))) 0 =
            1 - (8 * η / 3) * ((9 / (8 * R_loc)) * (u 1 - c₀ 1) - 1 / 2) := rfl
        rw [hEq0]; nlinarith [(abs_le.mp h1_hat).1, (abs_le.mp h1_hat).2]
      · simp only [hM, ↓reduceIte, sub_neg_eq_add] at h1_hat
        have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ true (euc2ProdToEuc4 (u, 0))) 0 =
            1 + (8 * η / 3) * ((9 / (8 * R_loc)) * (u 1 - c₀ 1) + 1 / 2) := rfl
        rw [hEq0]; nlinarith [(abs_le.mp h1_hat).1, (abs_le.mp h1_hat).2]
    · cases hM : isM i
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at h1_hat
        have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ false (euc2ProdToEuc4 (u, 0))) 0 =
            1 - (8 * η / 3) * ((9 / (8 * R_loc)) * (u 1 - c₀ 1) - 1 / 2) := rfl
        rw [hEq0]; nlinarith [(abs_le.mp h1_hat).1, (abs_le.mp h1_hat).2]
      · simp only [hM, ↓reduceIte, sub_neg_eq_add] at h1_hat
        have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ true (euc2ProdToEuc4 (u, 0))) 0 =
            1 + (8 * η / 3) * ((9 / (8 * R_loc)) * (u 1 - c₀ 1) + 1 / 2) := rfl
        rw [hEq0]; nlinarith [(abs_le.mp h1_hat).1, (abs_le.mp h1_hat).2]
    · dsimp only [swV3BGlue05PatchAff, euc2ProdToEuc4]
      change |4 * (9 / (8 * R_loc) * (u 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y)| ≤ 2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_div,
        abs_of_pos (hcos_s i), abs_of_pos (by linarith : 0 < Real.cos θ_y)]
      have hrat : Real.cos (θ_of i) / Real.cos θ_y ≤ 4 / 3 := by
        rw [div_le_iff₀ (by linarith : 0 < Real.cos θ_y)]; linarith [Real.cos_le_one (θ_of i)]
      nlinarith [abs_nonneg (9 / (8 * R_loc) * (u 0 - c₀ 0)), hcos_s i,
        div_nonneg (hcos_s i).le (by linarith : (0 : ℝ) ≤ Real.cos θ_y)]
  -- Automatic blending-collar clearance on `closedBall (c i) R_mid \ ball (c i) D_r`:
  have hwall_col : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) R_mid \ ball (c i) D_r → C_push.disc.core u ∉ v6StepDKbB Qv := by
    intro i u hu hmem
    have hu_out : ‖u.1 - c i‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) (by dsimp [R_mid, R_out]; linarith)
    have hfst0 : euc4FstCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = u.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).1 = u.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd0 : euc4SndCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hGe := hG_eq i (euc2ProdToEuc4 (u.1, 0))
      (by rw [hfst0]; exact hu_out) (by rw [hsnd0, norm_zero]; exact hrG i)
    have hce : C_push.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = C_push.disc.core u :=
      C_push.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hG_core i u.1 hu_out, hce] at hGe
    rw [← hGe] at hmem
    obtain ⟨hr0, hr32, hw2⟩ := hbounds i u.1 hu.1
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hiff := (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y
      (θ₀ := θ₀) (hθ_of i) he hr0 hr32 hw2 z0).mp (by
        have hEq : Fw i (euc2ProdToEuc4 (u.1, 0)) = swCaseAAltRealWallChart Qv l_y (θ_of i) θ₀ e
            (WithLp.toLp 2 ![(swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u.1, 0))) 0,
              (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u.1, 0))) 1, z0.1 0, z0.1 1]) := by
          dsimp only [Fw, swV3BGlue05PatchChart, θ_of]; congr 1
        rwa [← hEq])
    have hu1_eq : u.1 1 = c i 1 := by
      have hru := hiff.1
      cases hM : isM i
      · have hru' : 1 - (8 * η / 3) * ((9 / (8 * R_loc)) * (u.1 1 - c₀ 1) - 1 / 2) = 1 := by
          have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u.1, 0))) 0 =
              1 - (8 * η / 3) * ((9 / (8 * R_loc)) * (u.1 1 - c₀ 1) - 1 / 2) := by
            rw [hM]; rfl
          rwa [← hEq0]
        have h0 : 9 / (8 * R_loc) * (u.1 1 - c₀ 1) - 1 / 2 = 0 := by nlinarith
        have h' := congrArg (fun t => t * (8 * R_loc / 9)) h0
        field_simp [hR0.ne'] at h'
        dsimp only [c]
        simp only [hM, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      · have hru' : 1 + (8 * η / 3) * ((9 / (8 * R_loc)) * (u.1 1 - c₀ 1) + 1 / 2) = 1 := by
          have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (u.1, 0))) 0 =
              1 + (8 * η / 3) * ((9 / (8 * R_loc)) * (u.1 1 - c₀ 1) + 1 / 2) := by
            rw [hM]; rfl
          rwa [← hEq0]
        have h0 : 9 / (8 * R_loc) * (u.1 1 - c₀ 1) + 1 / 2 = 0 := by nlinarith
        have h' := congrArg (fun t => t * (8 * R_loc / 9)) h0
        field_simp [hR0.ne'] at h'
        dsimp only [c]
        simp only [hM, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    have hw_sq : (4 * (9 / (8 * R_loc) * (u.1 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y)) ^ 2 ≤
        Real.cos (θ_of i) ^ 2 := by
      have hiff2 : (4 * (9 / (8 * R_loc) * (u.1 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y)) ^ 2 +
          Real.sin (θ_of i) ^ 2 ≤ 1 := hiff.2
      have hcs := Real.sin_sq_add_cos_sq (θ_of i); linarith
    have hw_abs : |4 * (9 / (8 * R_loc) * (u.1 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y)| ≤ Real.cos (θ_of i) :=
      abs_le_of_sq_le_sq hw_sq (hcos_s i).le
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_div,
      abs_of_pos (hcos_s i), abs_of_pos (by linarith : 0 < Real.cos θ_y)] at hw_abs
    have h4u : 4 * |9 / (8 * R_loc) * (u.1 0 - c₀ 0)| ≤ Real.cos θ_y := by
      have h1 : 4 * |9 / (8 * R_loc) * (u.1 0 - c₀ 0)| * (Real.cos (θ_of i) / Real.cos θ_y) ≤
          Real.cos (θ_of i) := hw_abs
      have h2 : 4 * |9 / (8 * R_loc) * (u.1 0 - c₀ 0)| * Real.cos (θ_of i) ≤
          Real.cos (θ_of i) * Real.cos θ_y := by
        have h := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.cos θ_y)
        rwa [mul_assoc, div_mul_cancel₀ _ (by linarith : Real.cos θ_y ≠ 0)] at h
      nlinarith [hcos_s i]
    have hu0_le : |u.1 0 - c i 0| ≤ (2 / 9) * R_loc := by
      have hc0 : c i 0 = c₀ 0 := by simp [c]
      rw [hc0]
      have h1 : |9 / (8 * R_loc) * (u.1 0 - c₀ 0)| ≤ 1 / 4 := by linarith [Real.cos_le_one θ_y]
      rw [abs_mul, abs_of_pos (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * R_loc / 9 by positivity)
      have hr1 : (8 * R_loc / 9) * ((9 / (8 * R_loc)) * |u.1 0 - c₀ 0|) = |u.1 0 - c₀ 0| := by
        field_simp [hR0.ne']
      linarith
    have hnorm_eq : ‖u.1 - c i‖ = |u.1 0 - c i 0| := by
      have hsq : ‖u.1 - c i‖ ^ 2 = |u.1 0 - c i 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hu1_eq, Real.norm_eq_abs]
      nlinarith [norm_nonneg (u.1 - c i), abs_nonneg (u.1 0 - c i 0)]
    have hge_D : D_r ≤ ‖u.1 - c i‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.2
    dsimp only [D_r] at hge_D; linarith
  have hreg (i : Fin 2) := swV3BGlue05PatchChart_regular Qv hLift hCorner_pw l_y (θ₀ := θ₀) c₀ (isM i) hθy he0 he hη0 hR0
  obtain ⟨C', scale, ρ_ext, _, hsc_bd, _, hρ_bd, hρ_bdy, hcore', halign', hcol', hext'⟩ :=
    swBBPush04_iter_reframe_smoothCap_fin hL_cl C_push hRb1 (bdyV2_v6StepDKbB_isClosed Qv) 2
      c (fun _ => D_r) (fun _ => R_mid) (fun _ => R_out) r_G
      (fun _ => by dsimp [D_r]; positivity) (fun _ => by dsimp [D_r, R_mid]; linarith)
      (fun _ => by dsimp [R_mid, R_out]; linarith) hc_norm hrG hc_disj
      Uw Fw (fun i => (hreg i).1) (fun i => (hreg i).2.1) (fun i => (hreg i).2.2)
      G hG_cd hG_maps hG_eq hG_core sgn_n φ₀ hsgn hdet hw₀ hwall_col
  refine ⟨C', ρ_ext, hρ_bd, hρ_bdy, hcore', hext', hθ_of, ?_, ?_, ?_⟩
  · intro i u hu
    obtain ⟨hr0, hr32, hw2⟩ := hbounds i u (Metric.closedBall_subset_closedBall (by dsimp [D_r, R_mid]; linarith) hu)
    refine ⟨hr0, hr32, hw2, fun v => ?_⟩
    have hu1 : ‖u‖ < 1 := by
      have h1 : ‖u - c i‖ ≤ D_r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have h2 := norm_add_le (u - c i) (c i); rw [sub_add_cancel] at h2
      have h3 := hc_norm i; dsimp only [D_r, R_out] at h1 h3; linarith
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    have hfr := halign' i uD hu v
    rw [← C'.disc.extMap_eq (uD, v)] at hfr
    have hsgn_abs : |sgn_n i| ≤ 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
    obtain ⟨n, hn0, hn1⟩ := swCaseAAlt07_contractive_normal_mem_closedD2 v (s₁ := 1) hsgn_abs (by norm_num)
      (hsc_bd i u).1.le (hsc_bd i u).2
    refine ⟨n, ?_⟩
    change C'.disc.extMap (handleToEuc4 (uD, v)) = _
    rw [hfr]; dsimp only [Fw, swV3BGlue05PatchChart, θ_of]; congr 1
    ext k; fin_cases k
    · rfl
    · rfl
    · simpa [swV3BGlue05PatchAff, euc2ProdToEuc4, uD] using hn0.symm
    · simpa [swV3BGlue05PatchAff, euc2ProdToEuc4, uD, one_mul] using hn1.symm
  · intro i u hu v hv a b ha hb hab
    refine ⟨convex_closedBall (c i) D_r hu.1 hv.1 ha hb hab, ?_, ?_⟩
    · have hru_eq (x : Euc 2) (hx : (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (x, 0))) 0 = 1) :
          x 1 = c i 1 := by
        cases hM : isM i
        · have hru' : 1 - (8 * η / 3) * ((9 / (8 * R_loc)) * (x 1 - c₀ 1) - 1 / 2) = 1 := by
            have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (x, 0))) 0 =
                1 - (8 * η / 3) * ((9 / (8 * R_loc)) * (x 1 - c₀ 1) - 1 / 2) := by
              rw [hM]; rfl
            rwa [← hEq0]
          have h0 : 9 / (8 * R_loc) * (x 1 - c₀ 1) - 1 / 2 = 0 := by nlinarith
          have h' := congrArg (fun t => t * (8 * R_loc / 9)) h0; field_simp [hR0.ne'] at h'
          dsimp only [c]
          simp only [hM, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
        · have hru' : 1 + (8 * η / 3) * ((9 / (8 * R_loc)) * (x 1 - c₀ 1) + 1 / 2) = 1 := by
            have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (x, 0))) 0 =
                1 + (8 * η / 3) * ((9 / (8 * R_loc)) * (x 1 - c₀ 1) + 1 / 2) := by
              rw [hM]; rfl
            rwa [← hEq0]
          have h0 : 9 / (8 * R_loc) * (x 1 - c₀ 1) + 1 / 2 = 0 := by nlinarith
          have h' := congrArg (fun t => t * (8 * R_loc / 9)) h0; field_simp [hR0.ne'] at h'
          dsimp only [c]
          simp only [hM, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      have hu1 := hru_eq u hu.2.1; have hv1 := hru_eq v hv.2.1
      have hcomb : (a • u + b • v) 1 = c i 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hv1]
        linear_combination c i 1 * hab
      cases hM : isM i
      · have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ false (euc2ProdToEuc4 (a • u + b • v, 0))) 0 =
            1 - (8 * η / 3) * ((9 / (8 * R_loc)) * ((a • u + b • v) 1 - c₀ 1) - 1 / 2) := rfl
        rw [hEq0, hcomb]
        simp only [c, hM, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hR0.ne']; ring
      · have hEq0 : (swV3BGlue05PatchAff θ_y e η R_loc c₀ true (euc2ProdToEuc4 (a • u + b • v, 0))) 0 =
            1 + (8 * η / 3) * ((9 / (8 * R_loc)) * ((a • u + b • v) 1 - c₀ 1) + 1 / 2) := rfl
        rw [hEq0, hcomb]
        simp only [c, hM, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hR0.ne']; ring
    · let w_fn : Euc 2 → ℝ := fun x =>
        (swV3BGlue05PatchAff θ_y e η R_loc c₀ (isM i) (euc2ProdToEuc4 (x, 0))) 1
      have hw_aff : w_fn (a • u + b • v) = a * w_fn u + b * w_fn v := by
        change 4 * (9 / (8 * R_loc) * ((a • u + b • v) 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y) =
          a * (4 * (9 / (8 * R_loc) * (u 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y)) +
          b * (4 * (9 / (8 * R_loc) * (v 0 - c₀ 0)) * (Real.cos (θ_of i) / Real.cos θ_y))
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : (a * u 0 + b * v 0) - c₀ 0 = a * (u 0 - c₀ 0) + b * (v 0 - c₀ 0) := by
          linear_combination c₀ 0 * hab
        rw [h1]; ring
      change w_fn (a • u + b • v) ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1
      rw [hw_aff]
      have hdiff : a * w_fn u ^ 2 + b * w_fn v ^ 2 - (a * w_fn u + b * w_fn v) ^ 2 =
          a * b * (w_fn u - w_fn v) ^ 2 := by linear_combination -(a * w_fn u ^ 2 + b * w_fn v ^ 2) * hab
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (w_fn u - w_fn v)), hu.2.2, hv.2.2]
  · intro u hu1 hout v
    by_cases hmid : ∃ i : Fin 2, ‖u - c i‖ ≤ R_mid
    · rcases hmid with ⟨i, hi⟩
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
      have hcol_m : uD.1 ∈ closedBall (c i) R_mid \ ball (c i) D_r :=
        ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,
         fun hb => hout i (Metric.ball_subset_closedBall hb)⟩
      have h1 := hcol' i uD hcol_m v
      rwa [← C'.disc.extMap_eq (uD, v)] at h1
    · push Not at hmid
      have hge : ∀ i : Fin 2, R_mid ≤ ‖u - c i‖ := fun i => (hmid i).le
      have hfst : euc4FstCLM (euc2ProdToEuc4 (u, v.1)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd : euc4SndCLM (euc2ProdToEuc4 (u, v.1)) = v.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).2 = v.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hext' (euc2ProdToEuc4 (u, v.1)) (fun i => by rw [hfst]; exact hge i), hfst, hsnd]
      let v' : ClosedD2 := ⟨ρ_ext u • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd u).1.le]
        nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρ_bd u).2]⟩
      exact hOut_C u hu1 hge v'

end TwoPatchReframeToV3B

#print axioms swV3BGlue05_realWallModel_scale_e
#print axioms swV3BGlue05_twoPatch_finger_in_emptyBandDock
#print axioms swV3BGlue05_halfOffset_signMatched_preWall_shift
#print axioms swV3BGlue05_simultaneous_guidedTube_dockSlides
#print axioms swV3BGlue05PatchChart_regular
#print axioms swV3BGlue05_twoPatch_reframe_to_convexFiberImages

end Poincare4DModern.Core
