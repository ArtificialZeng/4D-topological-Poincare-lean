/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_08_CapBCollarUnderpassDock4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_06_ActualBranch2DCoreToV3BBase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01A_ParSubCapPrimitivesAndStatic4D

/-!
# Path Alpha Link A — `SwP1LinkA_02`: Empty-Band `Sub24Seal_07` Single-Patch Push, Underpass Composition, `SwBBPush_06` `P₁` Base & Two-Flank Exit Disks
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_02_EmptyBand3StepPushAndFlankRims4D`)

Compact (`≤20 KB`) generalization of `SwP1LinkA_01` to ANY `Sub24Seal_07` empty-band real-wall dock
`B_dock = swCaseAAltRealWallChart Qv l_y (arcsin (-8 α_dock)) θ₀ e_dock '' sub24Seal07Box δ_r`
(`0 < α_dock ≤ 1/200`, ANY signed `e_dock ≠ 0`, `|e_dock| ≤ 1/4`, `0 < δ_r < 1/4`):
1. `swP1LinkA02_emptyBandDock_stretchPush_diffeo4D`: compactly-supported global `SmoothDiffeo4D M`
   `Φ_dockPush` supported strictly inside `F_dock '' U_in ⊆ B_dock` (hence AUTOMATICALLY pairwise
   disjoint across all `p : J`, locally finite, disjoint from `sub24Seal07AllDockObstacles sep`,
   and disjoint from both donor banks `D & E`!), performing the pre-wall linear `z₁`-stretch
   (`|w| ≤ η_w → |w| ≤ 7/4`) + rigid `z₀`-push across `r_u = 1` onto a SINGLE diagonal patch
   `swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) (swP1LinkA02DiagMat s_r s_w) c`
   (zero matrix flip!) with automatic `hseg_strict` and full-width `v6StepDKbB Qv` iff;
2. `swP1LinkA02_twoFlank_exitDisks_in_emptyBandDock`: TWO explicit mutually-disjoint flank exit
   disks `closedBall c_± (R_out / 28) ⊆ ball c r_wall` with `|w| ∈ [5/4, 7/4]`, 100% disjoint from
   `v6StepDKbB Qv` and contained in `B_dock` (hence clearing `sub24Seal07AllDockObstacles sep` &
   both donor banks `D & E`);
3. `swP1LinkA02_bPartner_underpass_plus_emptyBandPush_diffeo4D`: composes `Sub24Seal_08`'s
   pre-wall underpass slide `4*arcsin(-8 α_y) → 4*arcsin(-8 α_dock)` (`Φ_slide`) with `Φ_dockPush`
   into ONE global `SmoothDiffeo4D M` clearing `sub24Seal07AllDockObstacles sep` & donor banks;
4. `swP1LinkA02_emptyBand_actualParBranch_to_P1Base_and_flanks`: feeds `m` single-patch empty-band
   docks directly into `SwBBPush_06.swBBPush06_actualParBranch_pure2DCore_to_P1Base`, emitting the
   full `V3B` pre-puncture `P₁` base cap `C'` + ALL `2m` `|w| ∈ [5/4, 7/4]` flank exit disks!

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

section Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η η_fill : ControlRadius}

/-- Diagonal `2×2` affine scaling matrix `diag(s_r, s_w)` for single-patch empty-band real-wall docks. -/
def swP1LinkA02DiagMat (s_r s_w : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![ ![s_r, 0], ![0, s_w] ]

private lemma swP1LinkA02_abs_arcsin_neg8_le {α : ℝ} (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) :
    |Real.arcsin (-(8 * α))| ≤ 16 * α := by
  have hpi := Real.pi_gt_three
  have hsin : Real.sin (Real.arcsin (-(8 * α))) = -(8 * α) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have h1 : Real.sin (16 * α) ≥ 8 * α := by
    have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 16 * α by positivity)
    have hcb : (16 * α) ^ 3 / 4 ≤ 8 * α := by nlinarith [sq_nonneg α]
    linarith
  have hmem : Real.arcsin (-(8 * α)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  apply abs_le.mpr; constructor
  · by_contra! hlt
    have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ hlt
    rw [hsin, Real.sin_neg] at ht; linarith
  · by_contra! hgt
    have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem hgt
    rw [hsin] at ht; linarith

/-- Exact normal-scale halving identity inside `swCaseAAltRealWallChart`: halving `e` scales `(n₀, n₁)`
by `1 / 2`, keeping full `ClosedD2` fibers strictly inside the half-radius core of `sub24Seal07Box`. -/
lemma swP1LinkA02_realWallChart_halfE
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ)
    (θ θ₀ e r_u w n₀ n₁ : ℝ) :
    swCaseAAltRealWallChart Qv l_y θ θ₀ (e / 2) (WithLp.toLp 2 ![r_u, w, n₀, n₁]) =
      swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀ / 2, n₁ / 2]) := by
  unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
  apply congrArg (Qv.Q.cornerChart l_y).chart.scaledEmbed
  apply congrArg swarmMeridianBExt
  apply congrArg euc2ProdToEuc4
  apply Prod.ext
  · change r_u • rotAngle2D (θ₀ + e / 2 * n₀) torusBaseE0 =
      r_u • rotAngle2D (θ₀ + e * (n₀ / 2)) torusBaseE0
    congr 2; ring
  · ext i; fin_cases i
    · change w * (Real.cos (θ + e / 2 * n₁) / Real.cos θ) =
        w * (Real.cos (θ + e * (n₁ / 2)) / Real.cos θ)
      congr 3; ring
    · change Real.sin (θ + e / 2 * n₁) = Real.sin (θ + e * (n₁ / 2))
      congr 1; ring

/-- Every branch's `SwBBPush_06` `P₁` obstacle union `swBBPush06ParBranchP1Obs sep x` is contained in
`Sub24Seal_07`'s dock-obstacle union `sub24Seal07AllDockObstacles sep`. -/
lemma swP1LinkA02_parBranchP1Obs_sub_allDockObstacles
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    swBBPush06ParBranchP1Obs sep x ⊆ sub24Seal07AllDockObstacles sep := by
  intro q hq
  unfold sub24Seal07AllDockObstacles swM1Donor_staticObs
  rcases hq with (((((hT | hLoc) | hOwnC) | hForC) | hDual) | hCres)
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l.1, hl⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion S1 hLoc)))))
  · rcases hOwnC with ⟨p, _, rfl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, p, rfl⟩))))
  · rcases Set.mem_iUnion.mp hForC with ⟨l, hl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l.1, hl⟩))))
  · rcases Set.mem_iUnion.mp hDual with ⟨m, hm⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)
  · exact Or.inl (Or.inr hCres)

private lemma swP1LinkA02_diagAffineWall_eq_halfE
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ)
    (θ θ₀ e s_r s_w : ℝ) (c u v : Euc 2) :
    swBBPush06GenAffineWall Qv l_y θ θ₀ (e / 2) (swP1LinkA02DiagMat s_r s_w) c (euc2ProdToEuc4 (u, v)) =
      swCaseAAltRealWallChart Qv l_y θ θ₀ e
        (WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), v 0 / 2, v 1 / 2]) := by
  unfold swBBPush06GenAffineWall
  have hvec : WithLp.toLp 2
      ![1 + swP1LinkA02DiagMat s_r s_w 0 0 * ((euc2ProdToEuc4 (u, v)) 0 - c 0) +
          swP1LinkA02DiagMat s_r s_w 0 1 * ((euc2ProdToEuc4 (u, v)) 1 - c 1),
        swP1LinkA02DiagMat s_r s_w 1 0 * ((euc2ProdToEuc4 (u, v)) 0 - c 0) +
          swP1LinkA02DiagMat s_r s_w 1 1 * ((euc2ProdToEuc4 (u, v)) 1 - c 1),
        (euc2ProdToEuc4 (u, v)) 2, (euc2ProdToEuc4 (u, v)) 3] =
      WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), v 0, v 1] := by
    ext i; fin_cases i
    · change 1 + s_r * (u 0 - c 0) + 0 * (u 1 - c 1) = 1 + s_r * (u 0 - c 0); ring
    · change 0 * (u 0 - c 0) + s_w * (u 1 - c 1) = s_w * (u 1 - c 1); ring
    · rfl
    · rfl
  rw [hvec, swP1LinkA02_realWallChart_halfE]

private lemma swP1LinkA02_halfN_mem_closedD2 (n : ClosedD2) :
    (WithLp.toLp 2 ![n.1 0 / 2, n.1 1 / 2] : Euc 2) ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff]
  have h1 : (WithLp.toLp 2 ![n.1 0 / 2, n.1 1 / 2] : Euc 2) = (1 / 2 : ℝ) • n.1 := by
    ext i; fin_cases i
    · change n.1 0 / 2 = (1 / 2 : ℝ) * n.1 0; ring
    · change n.1 1 / 2 = (1 / 2 : ℝ) * n.1 1; ring
  rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [mem_closedBall_zero_iff.mp n.2]

private lemma swP1LinkA02_diag_hseg_strict {θ R_out r_wall s_r : ℝ}
    (hsr0 : 0 < s_r) (hRo0 : 0 < R_out) (hfit : (7 / 8 : ℝ) * R_out ≤ r_wall) :
    let s_w : ℝ := (7 / 4 : ℝ) / R_out
    let A := swP1LinkA02DiagMat s_r s_w
    Real.sqrt ((1 - Real.sin θ ^ 2) * (A 0 0 ^ 2 + A 0 1 ^ 2)) / |swBBPush03Det2 A| < r_wall := by
  intro s_w A
  have hsw0 : 0 < s_w := div_pos (by norm_num) hRo0
  have hdet : swBBPush03Det2 A = s_r * s_w := by
    unfold swBBPush03Det2 A swP1LinkA02DiagMat; simp
  have hA0 : A 0 0 ^ 2 + A 0 1 ^ 2 = s_r ^ 2 := by
    dsimp only [A, swP1LinkA02DiagMat]; simp
  rw [hdet, hA0, abs_of_pos (mul_pos hsr0 hsw0)]
  have hsq : Real.sqrt ((1 - Real.sin θ ^ 2) * s_r ^ 2) ≤ s_r := by
    rw [Real.sqrt_mul (by nlinarith [Real.sin_sq_le_one θ]), Real.sqrt_sq hsr0.le]
    have hle1 : Real.sqrt (1 - Real.sin θ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg (Real.sin θ)]
    nlinarith
  calc Real.sqrt ((1 - Real.sin θ ^ 2) * s_r ^ 2) / (s_r * s_w)
      ≤ s_r / (s_r * s_w) := div_le_div_of_nonneg_right hsq (mul_pos hsr0 hsw0).le
    _ = (4 / 7 : ℝ) * R_out := by dsimp only [s_w]; field_simp [hsr0.ne', hRo0.ne']
    _ < r_wall := by linarith

private lemma swP1LinkA02_norm_e1 (t : ℝ) :
    ‖(WithLp.toLp 2 ![0, t] : Euc 2)‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_abs, Real.sqrt_sq_eq_abs]

private lemma swP1LinkA02_diagWall_mem_dockBox
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ)
    {θ θ₀ e δ_r η_r R_out : ℝ} {c u : Euc 2}
    (hRo0 : 0 < R_out) (hηr0 : 0 < η_r) (hηr_le : η_r ≤ δ_r)
    (hu : u ∈ Metric.closedBall c R_out) (n : ClosedD2) :
    swBBPush06GenAffineWall Qv l_y θ θ₀ (e / 2)
      (swP1LinkA02DiagMat (η_r / R_out) ((7 / 4 : ℝ) / R_out)) c (euc2ProdToEuc4 (u, n.1)) ∈
      swCaseAAltRealWallChart Qv l_y θ θ₀ e '' sub24Seal07Box δ_r := by
  rw [swP1LinkA02_diagAffineWall_eq_halfE]
  refine ⟨WithLp.toLp 2 ![1 + (η_r / R_out) * (u 0 - c 0), ((7 / 4 : ℝ) / R_out) * (u 1 - c 1),
    n.1 0 / 2, n.1 1 / 2], ?_, rfl⟩
  have hnorm : ‖u - c‖ ≤ R_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hu0 : |u 0 - c 0| ≤ R_out :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (0 : Fin 2)).trans hnorm
  have hu1 : |u 1 - c 1| ≤ R_out :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (1 : Fin 2)).trans hnorm
  have hsr0 : 0 < η_r / R_out := div_pos hηr0 hRo0
  have hsw0 : 0 < (7 / 4 : ℝ) / R_out := div_pos (by norm_num) hRo0
  refine ⟨?_, ?_, ?_⟩
  · change |(1 + (η_r / R_out) * (u 0 - c 0)) - 1| ≤ δ_r
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hsr0]
    have hmul : (η_r / R_out) * |u 0 - c 0| ≤ η_r := by
      calc (η_r / R_out) * |u 0 - c 0| ≤ (η_r / R_out) * R_out :=
            mul_le_mul_of_nonneg_left hu0 hsr0.le
        _ = η_r := div_mul_cancel₀ _ hRo0.ne'
    linarith
  · change |((7 / 4 : ℝ) / R_out) * (u 1 - c 1)| ≤ 2
    rw [abs_mul, abs_of_pos hsw0]
    have hmul : ((7 / 4 : ℝ) / R_out) * |u 1 - c 1| ≤ 7 / 4 := by
      calc ((7 / 4 : ℝ) / R_out) * |u 1 - c 1| ≤ ((7 / 4 : ℝ) / R_out) * R_out :=
            mul_le_mul_of_nonneg_left hu1 hsw0.le
        _ = 7 / 4 := div_mul_cancel₀ _ hRo0.ne'
    linarith
  · exact swP1LinkA02_halfN_mem_closedD2 n

end Helpers

/-! ## Section 1: Empty-Band Dock Stretch+Push Diffeomorphism & Two-Flank Exit Disks -/

section EmptyBandDockPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Empty-Band Single-Patch Stretch + Push Diffeomorphism (`swP1LinkA02_emptyBandDock_stretchPush_diffeo4D`)**:
Inside ANY `Sub24Seal_07` empty-band real-wall dock `B_dock = F_dock '' sub24Seal07Box δ_r`
(`0 < α_dock ≤ 1/200`, ANY signed `e_dock ≠ 0`, `|e_dock| ≤ 1/4`, `0 < δ_r < 1/4`, `1 - δ_r < r_dock < 1`),
constructs a compactly-supported global `SmoothDiffeo4D M` `Φ_dockPush` supported strictly inside
`F_dock '' U_in ⊆ B_dock` that stretches `|w| ≤ η_w` linearly to `|w| ≤ 7/4` pre-wall and pushes
rigidly across `r_u = 1` onto the SINGLE diagonal patch `swBBPush06GenAffineWall` (`e_eff = e_dock / 2`,
`A = diag(s_r, s_w)`) over all `closedBall c R_out × ClosedD2` with automatic `hseg_strict` and
full-width `v6StepDKbB Qv` iff! -/
theorem swP1LinkA02_emptyBandDock_stretchPush_diffeo4D
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (l_y : Qv.Q.S.κ)
    {α_dock θ₀ e_dock δ_r r_dock η_w : ℝ}
    (hα0 : 0 < α_dock) (hα200 : α_dock ≤ 1 / 200)
    (he0 : e_dock ≠ 0) (he_le : |e_dock| ≤ 1 / 4)
    (_hδ0 : 0 < δ_r) (hδ14 : δ_r < 1 / 4)
    (hr_lo : 1 - δ_r < r_dock) (hr_hi : r_dock < 1)
    (hηw0 : 0 < η_w) (hηw_lt : η_w < 7 / 4)
    {c : Euc 2} {r_wall R_mid R_out : ℝ}
    (_hrw0 : 0 < r_wall) (hrwM : r_wall < R_mid) (hMRo : R_mid < R_out)
    (hfit : (7 / 8 : ℝ) * R_out ≤ r_wall) :
    let θ_dock := Real.arcsin (-(8 * α_dock))
    let F_dock := swCaseAAltRealWallChart Qv l_y θ_dock θ₀ e_dock
    let η_r := min ((1 - r_dock) / 4) ((r_dock - (1 - δ_r)) / 4)
    let s_r := η_r / R_out
    let s_w := (7 / 4 : ℝ) / R_out
    let A_diag := swP1LinkA02DiagMat s_r s_w
    ∃ (U_in : Set Euc4) (Φ_dockPush : SmoothDiffeo4D M),
      IsOpen U_in ∧ U_in ⊆ sub24Seal07Box δ_r ∧ U_in ⊆ sub24Seal06WallBox ∧
      (∀ x : M, x ∉ F_dock '' U_in → Φ_dockPush x = x) ∧
      MapsTo Φ_dockPush (F_dock '' U_in) (F_dock '' U_in) ∧
      |θ_dock| ≤ 3 / 4 ∧ e_dock / 2 ≠ 0 ∧ |e_dock / 2| ≤ 1 / 4 ∧
      swBBPush03Det2 A_diag ≠ 0 ∧
      Real.sqrt ((1 - Real.sin θ_dock ^ 2) * (A_diag 0 0 ^ 2 + A_diag 0 1 ^ 2)) /
        |swBBPush03Det2 A_diag| < r_wall ∧
      Φ_dockPush (F_dock (WithLp.toLp 2 ![r_dock, 0, 0, 0])) =
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (c, 0)) ∧
      (∀ u ∈ Metric.closedBall c R_out, ∀ n : ClosedD2,
        Φ_dockPush (F_dock (WithLp.toLp 2
            ![r_dock + s_r * (u 0 - c 0), (η_w / R_out) * (u 1 - c 1), n.1 0 / 2, n.1 1 / 2])) =
          swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1))) ∧
      (∀ u ∈ Metric.closedBall c R_out,
        euc2ProdToEuc4 (u, 0) ∈ swBBPush06GenAffineBox A_diag c ∧
        ∀ n : ClosedD2,
          swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∈
            F_dock '' sub24Seal07Box δ_r ∧
          (swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∈
              v6StepDKbB Qv ↔
            u 0 = c 0 ∧ (s_w * (u 1 - c 1)) ^ 2 + Real.sin θ_dock ^ 2 ≤ 1)) := by
  intro θ_dock F_dock η_r s_r s_w A_diag
  have hRo0 : 0 < R_out := by linarith
  have hηr0 : 0 < η_r := lt_min (by linarith) (by linarith)
  have hηr_hi : η_r ≤ (1 - r_dock) / 4 := min_le_left _ _
  have hηr_lo : η_r ≤ (r_dock - (1 - δ_r)) / 4 := min_le_right _ _
  have hsr0 : 0 < s_r := div_pos hηr0 hRo0
  have hsw0 : 0 < s_w := div_pos (by norm_num) hRo0
  have hθ_bd : |θ_dock| ≤ 3 / 4 := (swP1LinkA02_abs_arcsin_neg8_le hα0 hα200).trans (by linarith)
  have he2_ne : e_dock / 2 ≠ 0 := div_ne_zero he0 (by norm_num)
  have he2_le : |e_dock / 2| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hdet_ne : swBBPush03Det2 A_diag ≠ 0 := by
    unfold swBBPush03Det2 A_diag swP1LinkA02DiagMat; simp; exact ⟨hsr0.ne', hsw0.ne'⟩
  have hseg : Real.sqrt ((1 - Real.sin θ_dock ^ 2) * (A_diag 0 0 ^ 2 + A_diag 0 1 ^ 2)) /
      |swBBPush03Det2 A_diag| < r_wall :=
    swP1LinkA02_diag_hseg_strict hsr0 hRo0 hfit
  let lam : ℝ := η_w / (7 / 4 : ℝ)
  have hlam0 : 0 < lam := div_pos hηw0 (by norm_num)
  have hlam1 : lam < 1 := (div_lt_one (by norm_num)).mpr hηw_lt
  obtain ⟨g_stretch, _, hgst_id, hgst_plat⟩ :=
    swP1LinkA_coord1_preWall_stretch_euc4 hlam0 hlam1 (R_b := 7 / 4) (R_c := 31 / 16)
      (by norm_num) (by norm_num) hηr0 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 8)
      (a₀ := r_dock - η_r) (b₀ := r_dock + η_r)
      (a₂ := -(1 / 2)) (b₂ := 1 / 2) (a₃ := -(1 / 2)) (b₃ := 1 / 2)
  let A_push : Euc4 → ℝ := fun z =>
    swV3BGlue04Bump1D (-(7 / 4)) (7 / 4) (3 / 16) (z 1) *
      swV3BGlue04Bump1D (-(1 / 2)) (1 / 2) (1 / 8) (z 2) *
      swV3BGlue04Bump1D (-(1 / 2)) (1 / 2) (1 / 8) (z 3)
  have hAp_cd : ContDiff ℝ ∞ A_push :=
    (((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hAp_bd : ∀ z : Euc4, |A_push z| ≤ 1 := fun z => by
    have h1 := swV3BGlue04Bump1D_bounds (-(7 / 4)) (7 / 4) (3 / 16) (z 1)
    have h2 := swV3BGlue04Bump1D_bounds (-(1 / 2)) (1 / 2) (1 / 8) (z 2)
    have h3 := swV3BGlue04Bump1D_bounds (-(1 / 2)) (1 / 2) (1 / 8) (z 3)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
    exact (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)
  obtain ⟨g_push, _, hgp_fix, _, hgp_plat⟩ :=
    swV3BGlue04_coord0_iterShift_diffeo (a := r_dock - 2 * η_r) (b := 1 + 2 * η_r) (by linarith)
      (swV3BGlue04Bump1D_contDiff (r_dock - η_r) (1 + η_r) η_r)
      (swV3BGlue04Bump1D_bounds _ _ _)
      (fun t ht => swV3BGlue04Bump1D_eq_zero hηr0
        (by rcases ht with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]))
      hAp_cd hAp_bd (fun z₁ z₂ h1 h2 h3 => by simp [A_push, h1, h2, h3]) (1 - r_dock)
  let g_tot : SmoothEucDiffeo 4 := g_stretch.trans g_push
  let U_in : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (r_dock - 2 * η_r) (1 + 2 * η_r) ∧
      |z 1| < 31 / 16 ∧ |z 2| < 5 / 8 ∧ |z 3| < 5 / 8}
  let K_in : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (r_dock - 2 * η_r) (1 + 2 * η_r) ∧
      |z 1| ≤ 31 / 16 ∧ |z 2| ≤ 5 / 8 ∧ |z 3| ≤ 5 / 8}
  have hUin_open : IsOpen U_in := by
    have hc (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_Ioo.preimage (hc 0)).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter
        ((isOpen_lt (hc 2).abs continuous_const).inter (isOpen_lt (hc 3).abs continuous_const)))
  have hKin_cpt : IsCompact K_in := by
    let S : Set (Fin 4 → ℝ) := Set.pi Set.univ fun i : Fin 4 =>
      match i with
      | 0 => Set.Icc (r_dock - 2 * η_r) (1 + 2 * η_r)
      | 1 => Set.Icc (-(31 / 16 : ℝ)) (31 / 16)
      | 2 => Set.Icc (-(5 / 8 : ℝ)) (5 / 8)
      | 3 => Set.Icc (-(5 / 8 : ℝ)) (5 / 8)
    have hEq : K_in = (EuclideanSpace.equiv (Fin 4) ℝ).symm '' S := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩
        refine ⟨fun i => z i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · exact h0
        · exact abs_le.mp h1
        · exact abs_le.mp h2
        · exact abs_le.mp h3
      · rintro ⟨f, hf, rfl⟩
        exact ⟨hf 0 (Set.mem_univ _), abs_le.mpr (hf 1 (Set.mem_univ _)),
          abs_le.mpr (hf 2 (Set.mem_univ _)), abs_le.mpr (hf 3 (Set.mem_univ _))⟩
    rw [hEq]
    refine (isCompact_univ_pi fun i => ?_).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.continuous
    fin_cases i <;> exact isCompact_Icc
  have hUK : U_in ⊆ K_in := fun z ⟨h0, h1, h2, h3⟩ => ⟨⟨h0.1.le, h0.2.le⟩, h1.le, h2.le, h3.le⟩
  have hKin_box7 : K_in ⊆ sub24Seal07Box δ_r := fun z ⟨h0, h1, h2, h3⟩ => by
    refine ⟨abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith, ?_⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![z 2, z 3] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      nlinarith [abs_nonneg (z 2), abs_nonneg (z 3)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2, z 3] : Euc 2)]
  have hKin_box6 : K_in ⊆ sub24Seal06WallBox := fun z ⟨h0, h1, h2, h3⟩ =>
    ⟨by linarith [h0.1], by linarith [h0.2], by linarith, by linarith, by linarith⟩
  have hgtot_fix_out : ∀ z : Euc4, z ∉ U_in → g_tot.toEquiv z = z := by
    intro z hz
    have hst : g_stretch.toEquiv z = z := by
      apply hgst_id; intro hm; apply hz
      exact ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, hm.2.1,
        abs_lt.mpr ⟨by linarith [hm.2.2.1.1], by linarith [hm.2.2.1.2]⟩,
        abs_lt.mpr ⟨by linarith [hm.2.2.2.1], by linarith [hm.2.2.2.2]⟩⟩
    have hpu : g_push.toEquiv z = z := by
      apply hgp_fix
      by_cases h0 : z 0 ≤ r_dock - 2 * η_r ∨ 1 + 2 * η_r ≤ z 0
      · left; exact swV3BGlue04Bump1D_eq_zero hηr0
          (by rcases h0 with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)])
      · right
        have h0' : r_dock - 2 * η_r < z 0 ∧ z 0 < 1 + 2 * η_r := by simpa only [not_or, not_le] using h0
        by_cases h1 : |z 1| < 31 / 16
        · by_cases h2 : |z 2| < 5 / 8
          · have h3z : swV3BGlue04Bump1D (-(1 / 2)) (1 / 2) (1 / 8) (z 3) = 0 :=
              swV3BGlue04Bump1D_eq_zero (by norm_num) (by
                have hn : ¬ |z 3| < 5 / 8 := fun h => hz ⟨h0', h1, h2, h⟩
                rcases le_abs.mp (not_lt.mp hn) with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)])
            dsimp only [A_push]; rw [h3z, mul_zero]
          · have h2z : swV3BGlue04Bump1D (-(1 / 2)) (1 / 2) (1 / 8) (z 2) = 0 :=
              swV3BGlue04Bump1D_eq_zero (by norm_num) (by
                rcases le_abs.mp (not_lt.mp h2) with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)])
            dsimp only [A_push]; rw [h2z, mul_zero, zero_mul]
        · have h1' : z 1 ≤ -(7 / 4) - 3 / 16 ∨ (7 / 4 : ℝ) + 3 / 16 ≤ z 1 := by
            rcases le_abs.mp (not_lt.mp h1) with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
          simp [A_push, swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 3 / 16) h1']
    change g_push.toEquiv (g_stretch.toEquiv z) = z
    rw [hst, hpu]
  obtain ⟨hFd_cd, hFd_bij, hFd_inj, _, hFd_bB⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l_y hθ_bd he0 he_le
  obtain ⟨Φ_dockPush, hΦ_on, hΦ_out, hΦ_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported sub24Seal06WallBox_isOpen hUin_open hKin_cpt
      hUK hKin_box6 hFd_cd hFd_bij hFd_inj g_tot hgtot_fix_out
  have hPush_all : ∀ u ∈ Metric.closedBall c R_out, ∀ n : ClosedD2,
      Φ_dockPush (F_dock (WithLp.toLp 2
          ![r_dock + s_r * (u 0 - c 0), (η_w / R_out) * (u 1 - c 1), n.1 0 / 2, n.1 1 / 2])) =
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) := by
    intro u hu n
    have hnorm : ‖u - c‖ ≤ R_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c 0| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (0 : Fin 2)).trans hnorm
    have hu1 : |u 1 - c 1| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (1 : Fin 2)).trans hnorm
    have hn0 : |n.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp n.2)
    have hn1 : |n.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp n.2)
    have hdx0 : |s_r * (u 0 - c 0)| ≤ η_r := by
      rw [abs_mul, abs_of_pos hsr0]; dsimp only [s_r]
      calc (η_r / R_out) * |u 0 - c 0| ≤ (η_r / R_out) * R_out := mul_le_mul_of_nonneg_left hu0 hsr0.le
        _ = η_r := div_mul_cancel₀ _ hRo0.ne'
    have hdw1 : |(η_w / R_out) * (u 1 - c 1)| ≤ η_w := by
      rw [abs_mul, abs_of_pos (div_pos hηw0 hRo0)]
      calc (η_w / R_out) * |u 1 - c 1| ≤ (η_w / R_out) * R_out :=
            mul_le_mul_of_nonneg_left hu1 (div_pos hηw0 hRo0).le
        _ = η_w := div_mul_cancel₀ _ hRo0.ne'
    have hsw1 : |s_w * (u 1 - c 1)| ≤ 7 / 4 := by
      rw [abs_mul, abs_of_pos hsw0]; dsimp only [s_w]
      calc ((7 / 4 : ℝ) / R_out) * |u 1 - c 1| ≤ ((7 / 4 : ℝ) / R_out) * R_out :=
            mul_le_mul_of_nonneg_left hu1 hsw0.le
        _ = 7 / 4 := div_mul_cancel₀ _ hRo0.ne'
    let z0 : Euc4 := WithLp.toLp 2 ![r_dock + s_r * (u 0 - c 0), (η_w / R_out) * (u 1 - c 1), n.1 0 / 2, n.1 1 / 2]
    let z1 : Euc4 := WithLp.toLp 2 ![r_dock + s_r * (u 0 - c 0), s_w * (u 1 - c 1), n.1 0 / 2, n.1 1 / 2]
    let z2 : Euc4 := WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), n.1 0 / 2, n.1 1 / 2]
    have hz0_K : z0 ∈ K_in :=
      ⟨⟨by change r_dock - 2 * η_r ≤ r_dock + s_r * (u 0 - c 0); linarith [(abs_le.mp hdx0).1],
        by change r_dock + s_r * (u 0 - c 0) ≤ 1 + 2 * η_r; linarith [(abs_le.mp hdx0).2]⟩,
       by change |(η_w / R_out) * (u 1 - c 1)| ≤ 31 / 16; linarith,
       by change |n.1 0 / 2| ≤ 5 / 8; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith,
       by change |n.1 1 / 2| ≤ 5 / 8; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith⟩
    have hstep1 : g_stretch.toEquiv z0 = z1 := by
      have hst := hgst_plat z0
        ⟨by change r_dock - η_r ≤ r_dock + s_r * (u 0 - c 0); linarith [(abs_le.mp hdx0).1],
         by change r_dock + s_r * (u 0 - c 0) ≤ r_dock + η_r; linarith [(abs_le.mp hdx0).2]⟩
        (by change |(η_w / R_out) * (u 1 - c 1)| ≤ lam * (7 / 4 : ℝ)
            have : lam * (7 / 4 : ℝ) = η_w := by dsimp only [lam]; field_simp
            linarith)
        ⟨by change -(1 / 2 : ℝ) ≤ n.1 0 / 2; linarith [(abs_le.mp hn0).1],
         by change n.1 0 / 2 ≤ 1 / 2; linarith [(abs_le.mp hn0).2]⟩
        ⟨by change -(1 / 2 : ℝ) ≤ n.1 1 / 2; linarith [(abs_le.mp hn1).1],
         by change n.1 1 / 2 ≤ 1 / 2; linarith [(abs_le.mp hn1).2]⟩
      rw [hst]; ext i; fin_cases i
      · rfl
      · change lam⁻¹ * ((η_w / R_out) * (u 1 - c 1)) = s_w * (u 1 - c 1)
        dsimp only [lam, s_w]; field_simp [hηw0.ne', hRo0.ne']
      · rfl
      · rfl
    have hstep2 : g_push.toEquiv z1 = z2 := by
      have hAz1 : A_push z1 = 1 := by
        change swV3BGlue04Bump1D (-(7 / 4)) (7 / 4) (3 / 16) (s_w * (u 1 - c 1)) *
          swV3BGlue04Bump1D (-(1 / 2)) (1 / 2) (1 / 8) (n.1 0 / 2) *
          swV3BGlue04Bump1D (-(1 / 2)) (1 / 2) (1 / 8) (n.1 1 / 2) = 1
        rw [swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hsw1).1 (abs_le.mp hsw1).2,
          swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hn0).1]) (by linarith [(abs_le.mp hn0).2]),
          swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hn1).1]) (by linarith [(abs_le.mp hn1).2]),
          mul_one, mul_one]
      have hpu := hgp_plat (r_dock - η_r) (1 + η_r)
        (fun t ht => swV3BGlue04Bump1D_eq_one hηr0 ht.1 ht.2) z1
        (by change r_dock - η_r ≤ r_dock + s_r * (u 0 - c 0); linarith [(abs_le.mp hdx0).1])
        (by change r_dock + s_r * (u 0 - c 0) ≤ 1 + η_r; linarith [(abs_le.mp hdx0).2])
        (by change r_dock - η_r ≤ (r_dock + s_r * (u 0 - c 0)) + (1 - r_dock) * A_push z1
            rw [hAz1]; linarith [(abs_le.mp hdx0).1])
        (by change (r_dock + s_r * (u 0 - c 0)) + (1 - r_dock) * A_push z1 ≤ 1 + η_r
            rw [hAz1]; linarith [(abs_le.mp hdx0).2])
      rw [hpu]; ext i; fin_cases i
      · change (r_dock + s_r * (u 0 - c 0)) + (1 - r_dock) * A_push z1 = 1 + s_r * (u 0 - c 0)
        rw [hAz1]; ring
      · rfl
      · rfl
      · rfl
    change Φ_dockPush (F_dock z0) = _
    rw [hΦ_on z0 hz0_K, show g_tot.toEquiv z0 = z2 by change g_push.toEquiv (g_stretch.toEquiv z0) = z2; rw [hstep1, hstep2]]
    exact (swP1LinkA02_diagAffineWall_eq_halfE Qv l_y θ_dock θ₀ e_dock s_r s_w c u n.1).symm
  refine ⟨U_in, Φ_dockPush, hUin_open, hUK.trans hKin_box7, hUK.trans hKin_box6,
    hΦ_out, hΦ_maps, hθ_bd, he2_ne, he2_le, hdet_ne, hseg, ?_, hPush_all, ?_⟩
  · have hc0 := hPush_all c (Metric.mem_closedBall_self hRo0.le) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    simpa only [sub_self, mul_zero, add_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_div] using hc0
  · intro u hu
    have hnorm : ‖u - c‖ ≤ R_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c 0| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (0 : Fin 2)).trans hnorm
    have hu1 : |u 1 - c 1| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (1 : Fin 2)).trans hnorm
    have hdx0 : |s_r * (u 0 - c 0)| ≤ η_r := by
      rw [abs_mul, abs_of_pos hsr0]; dsimp only [s_r]
      calc (η_r / R_out) * |u 0 - c 0| ≤ (η_r / R_out) * R_out := mul_le_mul_of_nonneg_left hu0 hsr0.le
        _ = η_r := div_mul_cancel₀ _ hRo0.ne'
    have hsw1 : |s_w * (u 1 - c 1)| ≤ 7 / 4 := by
      rw [abs_mul, abs_of_pos hsw0]; dsimp only [s_w]
      calc ((7 / 4 : ℝ) / R_out) * |u 1 - c 1| ≤ ((7 / 4 : ℝ) / R_out) * R_out :=
            mul_le_mul_of_nonneg_left hu1 hsw0.le
        _ = 7 / 4 := div_mul_cancel₀ _ hRo0.ne'
    refine ⟨?_, fun n => ⟨swP1LinkA02_diagWall_mem_dockBox Qv l_y hRo0 hηr0 (by linarith) hu n, ?_⟩⟩
    · refine ⟨?_, ?_, ?_, by change |(0 : ℝ)| < 3 / 2; norm_num, by change |(0 : ℝ)| < 3 / 2; norm_num⟩
      · change 0 < 1 + s_r * (u 0 - c 0) + 0 * (u 1 - c 1); linarith [(abs_le.mp hdx0).1]
      · change 1 + s_r * (u 0 - c 0) + 0 * (u 1 - c 1) < 3 / 2; linarith [(abs_le.mp hdx0).2]
      · change |0 * (u 0 - c 0) + s_w * (u 1 - c 1)| < 2; rw [zero_mul, zero_add]; linarith
    · rw [swP1LinkA02_diagAffineWall_eq_halfE]
      let nh : ClosedD2 := ⟨WithLp.toLp 2 ![n.1 0 / 2, n.1 1 / 2], swP1LinkA02_halfN_mem_closedD2 n⟩
      have hiff := hFd_bB (1 + s_r * (u 0 - c 0)) (s_w * (u 1 - c 1)) nh
        (by linarith [(abs_le.mp hdx0).1]) (by linarith [(abs_le.mp hdx0).2]) (by linarith)
      refine hiff.trans ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1, sub_self, mul_zero, add_zero], h2⟩⟩
      have hm : s_r * (u 0 - c 0) = 0 := by linarith
      rcases mul_eq_zero.mp hm with hs0 | hsub
      · exact (hsr0.ne' hs0).elim
      · linarith

/-- **Two-Flank `|w| ∈ [5/4, 7/4]` `v6StepDKbB`-Clear Exit Disks inside an Empty-Band Dock
(`swP1LinkA02_twoFlank_exitDisks_in_emptyBandDock`)**:
Inside `ball c r_wall` (`(7/8) * R_out ≤ r_wall`), produces TWO explicit mutually-disjoint exit
disks `closedBall c_plus (R_out / 28)` and `closedBall c_minus (R_out / 28)` where `|w| ∈ [5/4, 7/4]`
(`w² ≥ 25/16 > 1`), hence 100% disjoint from `v6StepDKbB Qv` across ALL `n : ClosedD2` and 100%
contained in `F_dock '' sub24Seal07Box δ_r` (clearing `sub24Seal07AllDockObstacles sep` & both donor
banks `D & E`)! -/
theorem swP1LinkA02_twoFlank_exitDisks_in_emptyBandDock
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (l_y : Qv.Q.S.κ)
    {α_dock θ₀ e_dock δ_r η_r r_wall R_out : ℝ} {c : Euc 2}
    (hα0 : 0 < α_dock) (hα200 : α_dock ≤ 1 / 200)
    (he0 : e_dock ≠ 0) (he_le : |e_dock| ≤ 1 / 4)
    (hδ14 : δ_r < 1 / 4) (hηr0 : 0 < η_r) (hηr_le : η_r ≤ δ_r)
    (hRo0 : 0 < R_out) (hfit : (7 / 8 : ℝ) * R_out ≤ r_wall) (hrwRo : r_wall < R_out) :
    let θ_dock := Real.arcsin (-(8 * α_dock))
    let s_r := η_r / R_out
    let s_w := (7 / 4 : ℝ) / R_out
    let A_diag := swP1LinkA02DiagMat s_r s_w
    let c_plus : Euc 2 := c + WithLp.toLp 2 ![0, (11 / 14 : ℝ) * R_out]
    let c_minus : Euc 2 := c + WithLp.toLp 2 ![0, -((11 / 14 : ℝ) * R_out)]
    let ρ_flank : ℝ := R_out / 28
    0 < ρ_flank ∧
    Metric.closedBall c_plus ρ_flank ⊆ Metric.ball c r_wall ∧
    Metric.closedBall c_minus ρ_flank ⊆ Metric.ball c r_wall ∧
    Disjoint (Metric.closedBall c_plus ρ_flank) (Metric.closedBall c_minus ρ_flank) ∧
    (∀ u ∈ Metric.closedBall c_plus ρ_flank,
      s_w * (u 1 - c 1) ∈ Set.Icc (5 / 4 : ℝ) (7 / 4) ∧
      ∀ n : ClosedD2,
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∈
          swCaseAAltRealWallChart Qv l_y θ_dock θ₀ e_dock '' sub24Seal07Box δ_r ∧
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∉
          v6StepDKbB Qv) ∧
    (∀ u ∈ Metric.closedBall c_minus ρ_flank,
      s_w * (u 1 - c 1) ∈ Set.Icc (-(7 / 4 : ℝ)) (-(5 / 4)) ∧
      ∀ n : ClosedD2,
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∈
          swCaseAAltRealWallChart Qv l_y θ_dock θ₀ e_dock '' sub24Seal07Box δ_r ∧
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∉
          v6StepDKbB Qv) := by
  intro θ_dock s_r s_w A_diag c_plus c_minus ρ_flank
  have hθ_bd : |θ_dock| ≤ 3 / 4 := (swP1LinkA02_abs_arcsin_neg8_le hα0 hα200).trans (by linarith)
  obtain ⟨_, _, _, _, hFd_bB⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l_y hθ_bd he0 he_le
  have hcp_dist : dist c_plus c = (11 / 14 : ℝ) * R_out := by
    rw [dist_eq_norm, add_sub_cancel_left, swP1LinkA02_norm_e1, abs_of_pos (by positivity)]
  have hcm_dist : dist c_minus c = (11 / 14 : ℝ) * R_out := by
    rw [dist_eq_norm, add_sub_cancel_left, swP1LinkA02_norm_e1, abs_neg, abs_of_pos (by positivity)]
  have hsub_p : Metric.closedBall c_plus ρ_flank ⊆ Metric.ball c r_wall := fun u hu => by
    rw [Metric.mem_ball]
    have h1 := Metric.mem_closedBall.mp hu
    have htri := dist_triangle u c_plus c
    dsimp only [ρ_flank] at h1; linarith
  have hsub_m : Metric.closedBall c_minus ρ_flank ⊆ Metric.ball c r_wall := fun u hu => by
    rw [Metric.mem_ball]
    have h1 := Metric.mem_closedBall.mp hu
    have htri := dist_triangle u c_minus c
    dsimp only [ρ_flank] at h1; linarith
  have hdisj : Disjoint (Metric.closedBall c_plus ρ_flank) (Metric.closedBall c_minus ρ_flank) := by
    rw [Set.disjoint_left]
    intro u hp hm
    have h1 : |u 1 - c_plus 1| ≤ ρ_flank :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_plus) (1 : Fin 2)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp)
    have h2 : |u 1 - c_minus 1| ≤ ρ_flank :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_minus) (1 : Fin 2)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hm)
    have hcp1 : c_plus 1 = c 1 + (11 / 14 : ℝ) * R_out := by simp [c_plus]
    have hcm1 : c_minus 1 = c 1 - (11 / 14 : ℝ) * R_out := by simp [c_minus, sub_eq_add_neg]
    dsimp only [ρ_flank] at h1 h2
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have hsr0 : 0 < s_r := div_pos hηr0 hRo0
  have hsw0 : 0 < s_w := div_pos (by norm_num) hRo0
  have hnot_bB : ∀ u ∈ Metric.closedBall c R_out, (5 / 4 : ℝ) ≤ |s_w * (u 1 - c 1)| →
      |s_w * (u 1 - c 1)| ≤ 7 / 4 → ∀ n : ClosedD2,
        swBBPush06GenAffineWall Qv l_y θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (u, n.1)) ∉
          v6StepDKbB Qv := by
    intro u hu hw_lo hw_hi n hm
    have hu0 : |u 0 - c 0| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (0 : Fin 2)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
    have hdx0 : |s_r * (u 0 - c 0)| ≤ η_r := by
      rw [abs_mul, abs_of_pos hsr0]; dsimp only [s_r]
      calc (η_r / R_out) * |u 0 - c 0| ≤ (η_r / R_out) * R_out := mul_le_mul_of_nonneg_left hu0 hsr0.le
        _ = η_r := div_mul_cancel₀ _ hRo0.ne'
    rw [swP1LinkA02_diagAffineWall_eq_halfE] at hm
    let nh : ClosedD2 := ⟨WithLp.toLp 2 ![n.1 0 / 2, n.1 1 / 2], swP1LinkA02_halfN_mem_closedD2 n⟩
    have h2 := (hFd_bB (1 + s_r * (u 0 - c 0)) (s_w * (u 1 - c 1)) nh
      (by linarith [(abs_le.mp hdx0).1]) (by linarith [(abs_le.mp hdx0).2]) (by linarith)).mp hm
    have hsq : (25 / 16 : ℝ) ≤ (s_w * (u 1 - c 1)) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (s_w * (u 1 - c 1))]
    nlinarith [sq_nonneg (Real.sin θ_dock), h2.2]
  refine ⟨by positivity, hsub_p, hsub_m, hdisj, ?_, ?_⟩
  · intro u hu
    have hu_Ro : u ∈ Metric.closedBall c R_out :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hsub_p hu)).trans hrwRo).le
    have h1 : |u 1 - c_plus 1| ≤ R_out / 28 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_plus) (1 : Fin 2)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm, ρ_flank] using hu)
    have hcp1 : c_plus 1 = c 1 + (11 / 14 : ℝ) * R_out := by simp [c_plus]
    have hu1_lo : (3 / 4 : ℝ) * R_out ≤ u 1 - c 1 := by linarith [(abs_le.mp h1).1]
    have hu1_hi : u 1 - c 1 ≤ (23 / 28 : ℝ) * R_out := by linarith [(abs_le.mp h1).2]
    have hw_lo : (5 / 4 : ℝ) ≤ s_w * (u 1 - c 1) := by
      have : s_w * ((3 / 4 : ℝ) * R_out) = 21 / 16 := by dsimp only [s_w]; field_simp [hRo0.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hu1_lo hsw0.le]
    have hw_hi : s_w * (u 1 - c 1) ≤ 7 / 4 := by
      have : s_w * ((23 / 28 : ℝ) * R_out) = 23 / 16 := by dsimp only [s_w]; field_simp [hRo0.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hu1_hi hsw0.le]
    refine ⟨⟨hw_lo, hw_hi⟩, fun n => ⟨swP1LinkA02_diagWall_mem_dockBox Qv l_y hRo0 hηr0 hηr_le hu_Ro n,
      hnot_bB u hu_Ro (by rw [abs_of_pos (by linarith)]; exact hw_lo)
        (by rw [abs_of_pos (by linarith)]; exact hw_hi) n⟩⟩
  · intro u hu
    have hu_Ro : u ∈ Metric.closedBall c R_out :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hsub_m hu)).trans hrwRo).le
    have h1 : |u 1 - c_minus 1| ≤ R_out / 28 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_minus) (1 : Fin 2)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm, ρ_flank] using hu)
    have hcm1 : c_minus 1 = c 1 - (11 / 14 : ℝ) * R_out := by simp [c_minus, sub_eq_add_neg]
    have hu1_hi : u 1 - c 1 ≤ -((3 / 4 : ℝ) * R_out) := by linarith [(abs_le.mp h1).2]
    have hu1_lo : -((23 / 28 : ℝ) * R_out) ≤ u 1 - c 1 := by linarith [(abs_le.mp h1).1]
    have hw_hi : s_w * (u 1 - c 1) ≤ -(5 / 4 : ℝ) := by
      have : s_w * (-((3 / 4 : ℝ) * R_out)) = -(21 / 16) := by dsimp only [s_w]; field_simp [hRo0.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hu1_hi hsw0.le]
    have hw_lo : -(7 / 4 : ℝ) ≤ s_w * (u 1 - c 1) := by
      have : s_w * (-((23 / 28 : ℝ) * R_out)) = -(23 / 16) := by dsimp only [s_w]; field_simp [hRo0.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hu1_lo hsw0.le]
    refine ⟨⟨hw_lo, hw_hi⟩, fun n => ⟨swP1LinkA02_diagWall_mem_dockBox Qv l_y hRo0 hηr0 hηr_le hu_Ro n,
      hnot_bB u hu_Ro (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith) n⟩⟩

end EmptyBandDockPush

/-! ## Section 2: Underpass + Empty-Band Push Composition & `SwBBPush_06` Actual-Branch `P₁` Base + Flanks -/

section UnderpassAndP1Base

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Composed Underpass (`Sub24Seal_08`) + Empty-Band Single-Patch Push (`swP1LinkA02_bPartner_underpass_plus_emptyBandPush_diffeo4D`)**:
Composes `Sub24Seal_08`'s pre-wall underpass slide `4*arcsin(-8 α_y) → 4*arcsin(-8 α_dock)` (`Φ_slide`)
with `swP1LinkA02_emptyBandDock_stretchPush_diffeo4D` (`Φ_dockPush`) into ONE global `SmoothDiffeo4D M`
`Φ_total := Φ_slide.trans Φ_dockPush` supported inside `(Φ_underpass '' boxOpen) ∪ (F_dock '' U_in)`
(100% disjoint from `sub24Seal07AllDockObstacles sep` and both donor banks when `B_dock` is from
`Sub24Seal_07`!) that transports `(G.C y).disc.core u_stop` straight onto the center of the
`SwBBPush_06` diagonal single-patch wall chart `swBBPush06GenAffineWall`! -/
theorem swP1LinkA02_bPartner_underpass_plus_emptyBandPush_diffeo4D
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_rest : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ Z_rest) ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (hp : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (u_stop : ClosedD2) (φ₀ : ℝ)
    {α_dock θ₀ e_dock δ_r η_w r_lo r_hi : ℝ}
    (hα0 : 0 < α_dock) (hα200 : α_dock ≤ 1 / 200)
    (hα_lt : α_dock < S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hp)
    (he0 : e_dock ≠ 0) (he_le : |e_dock| ≤ 1 / 4)
    (hδ0 : 0 < δ_r) (hδ14 : δ_r < 1 / 4)
    (hηw0 : 0 < η_w) (hηw_lt : η_w < 7 / 4)
    (hcol_le : G.r_col ⟨k, ⟨.inr j, hp⟩⟩ ≤ ‖u_stop.1‖)
    (hxu_eq : swarmPuncDiskDiffeo2D.toEquiv u_stop.1 = ‖u_stop.1‖ • rotAngle2D φ₀ torusBaseE0)
    (hr_lo_gt : (1 / 2 : ℝ) < r_lo) (hr_in_lo : r_lo < ‖u_stop.1‖)
    (hr_in_hi : ‖u_stop.1‖ < r_hi) (hr_hi_lt : r_hi < 1)
    {c : Euc 2} {r_wall R_mid R_out : ℝ}
    (hrw0 : 0 < r_wall) (hrwM : r_wall < R_mid) (hMRo : R_mid < R_out)
    (hfit : (7 / 8 : ℝ) * R_out ≤ r_wall) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j, hp⟩⟩
    let l : Qv.Q.S.κ := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let r_lane : ℝ := ‖u_stop.1‖
    let θ_dock := Real.arcsin (-(8 * α_dock))
    let F_dock := swCaseAAltRealWallChart Qv l θ_dock θ₀ e_dock
    let η_r := min ((1 - r_lane) / 4) ((r_lane - (1 - δ_r)) / 4)
    let A_diag := swP1LinkA02DiagMat (η_r / R_out) ((7 / 4 : ℝ) / R_out)
    ∃ (δ_pre : ℝ), 0 < δ_pre ∧ δ_pre ≤ 1 / 4 ∧
      (1 - min δ_pre δ_r ≤ r_lo →
        ∃ (U_tube boxOpen U_in : Set Euc4) (Φ_underpass : Euc4 → M) (Φ_total : SmoothDiffeo4D M),
          IsOpen U_tube ∧ IsOpen boxOpen ∧ boxOpen ⊆ U_tube ∧
          IsOpen U_in ∧ U_in ⊆ sub24Seal07Box δ_r ∧
          (∀ z ∈ U_tube,
            Φ_underpass z ∉ v6StepDKbB Qv ∧
            Φ_underpass z ∉ sub24Seal07AllDockObstacles sep ∧
            (∀ (m : Qv.Q.S.κ) (sgn : Bool) {a v : ℝ} (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
              Φ_underpass z ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap ''
                swarmFullThickTorus4D)) ∧
          (∀ x : M, x ∉ (Φ_underpass '' boxOpen) ∪ (F_dock '' U_in) → Φ_total x = x) ∧
          Φ_total ((G.C y).disc.core u_stop) =
            swBBPush06GenAffineWall Qv l θ_dock θ₀ (e_dock / 2) A_diag c (euc2ProdToEuc4 (c, 0))) := by
  intro y l r_lane θ_dock F_dock η_r A_diag
  obtain ⟨δ_pre, hδp0, hδp14, hSub08⟩ :=
    sub24Seal08_bPartner_underpass_tube_and_slide_diffeo hClear hExtra k j hp u_stop φ₀
      hα0 hα_lt hcol_le hxu_eq hr_lo_gt hr_in_lo hr_in_hi hr_hi_lt
  refine ⟨δ_pre, hδp0, hδp14, fun hr_pre => ?_⟩
  have h1 : 1 - δ_pre ≤ r_lo := by linarith [min_le_left δ_pre δ_r]
  have h2 : 1 - δ_r < r_lane := by linarith [min_le_right δ_pre δ_r]
  obtain ⟨U_tube, boxOpen, Φ_underpass, Φ_slide, hUt_o, hbo_o, hbo_sub, _, _, _, _, _, hUt_clr,
      hSl_out, _, hSl_hit⟩ := hSub08 h1
  obtain ⟨U_in, Φ_dockPush, hUin_o, hUin_7, _, hDp_out, _, _, _, _, _, _, hDp_c, _, _⟩ :=
    swP1LinkA02_emptyBandDock_stretchPush_diffeo4D Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint l
      hα0 hα200 he0 he_le hδ0 hδ14 h2 (hr_in_hi.trans hr_hi_lt) hηw0 hηw_lt
      hrw0 hrwM hMRo hfit
  let Φ_total : SmoothDiffeo4D M := Φ_slide.trans Φ_dockPush
  refine ⟨U_tube, boxOpen, U_in, Φ_underpass, Φ_total, hUt_o, hbo_o, hbo_sub, hUin_o, hUin_7,
    fun z hz => let ⟨_, _, _, _, hb, ho, hp'⟩ := hUt_clr z hz; ⟨hb, ho, hp'⟩, ?_, ?_⟩
  · intro x hx
    change Φ_dockPush (Φ_slide x) = x
    rw [hSl_out x (fun h => hx (Or.inl h)), hDp_out x (fun h => hx (Or.inr h))]
  · change Φ_dockPush (Φ_slide ((G.C y).disc.core u_stop)) = _
    rw [hSl_hit, hDp_c]

/-- **Empty-Band Single-Patch `SwBBPush_06` `P₁` Base Cap + Simultaneous `2m` Flank Exit Disks
(`swP1LinkA02_emptyBand_actualParBranch_to_P1Base_and_flanks`)**:
Directly wires `m` `Sub24Seal_07` empty-band single-patch diagonal docks (`swP1LinkA02DiagMat`) into
`SwBBPush_06.swBBPush06_actualParBranch_pure2DCore_to_P1Base`, discharging EVERY algebraic, box,
`hseg_strict`, and `hDock_clear` hypothesis automatically, and emitting:
- the full `V3B` pre-puncture `P₁` base cap `C'` (all 6 per-branch `SwV3BSub32P1Good` obstacle
  clearances + `Z_extra` + `U_env` + `extra05E_r1BodyRadius` + all 3 `V3B` pre-puncture invariants),
- AND for every patch `i : Fin m`, TWO explicit mutually-disjoint `|w| ∈ [5/4, 7/4]` `v6StepDKbB`-clear,
  `B_dock i`-contained flank exit disks `closedBall (c_plus i) (R_out i / 28)` and
  `closedBall (c_minus i) (R_out i / 28)` inside `ball (c i) (r_wall i)` where `C'.disc.core`
  matches `swBBPush06GenAffineWall` verbatim! -/
theorem swP1LinkA02_emptyBand_actualParBranch_to_P1Base_and_flanks
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x))
    {Z_extra U_env : Set M} (hZ_cl : IsClosed Z_extra) (hU_open : IsOpen U_env)
    (hU_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) U_env)
    (hC_P1 : Disjoint (Set.range C.disc.framing) (swBBPush06ParBranchP1Obs sep x ∪ Z_extra))
    (hC_U : Set.range C.disc.framing ⊆ U_env)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrM : ∀ i, r_wall i < R_mid i)
    (hMo : ∀ i, R_mid i < R_out i) (hoW : ∀ i, R_out i ≤ R_wall i)
    (hfit : ∀ i, (7 / 8 : ℝ) * R_out i ≤ r_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (α_dock θ₀_of e_dock δ_r η_r : Fin m → ℝ)
    (hα0 : ∀ i, 0 < α_dock i) (hα200 : ∀ i, α_dock i ≤ 1 / 200)
    (he0 : ∀ i, e_dock i ≠ 0) (he_le : ∀ i, |e_dock i| ≤ 1 / 4)
    (hδr14 : ∀ i, δ_r i < 1 / 4) (hηr0 : ∀ i, 0 < η_r i) (hηr_le : ∀ i, η_r i ≤ δ_r i)
    (hB_disj : ∀ i, Disjoint
      (swCaseAAltRealWallChart Qv (l_of i) (Real.arcsin (-(8 * α_dock i))) (θ₀_of i) (e_dock i) ''
        sub24Seal07Box (δ_r i))
      (sub24Seal07AllDockObstacles sep ∪ Z_extra))
    (hB_subU : ∀ i,
      swCaseAAltRealWallChart Qv (l_of i) (Real.arcsin (-(8 * α_dock i))) (θ₀_of i) (e_dock i) ''
        sub24Seal07Box (δ_r i) ⊆ U_env)
    (hcore_eq : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      swBBPush06GenAffineWall Qv (l_of i) (Real.arcsin (-(8 * α_dock i))) (θ₀_of i) (e_dock i / 2)
        (swP1LinkA02DiagMat (η_r i / R_out i) ((7 / 4 : ℝ) / R_out i)) (c i) (euc2ProdToEuc4 (u', 0)) =
      C.disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    let θ_of : Fin m → ℝ := fun i => Real.arcsin (-(8 * α_dock i))
    let A_of : Fin m → Fin 2 → Fin 2 → ℝ :=
      fun i => swP1LinkA02DiagMat (η_r i / R_out i) ((7 / 4 : ℝ) / R_out i)
    let c_plus : Fin m → Euc 2 := fun i => c i + WithLp.toLp 2 ![0, (11 / 14 : ℝ) * R_out i]
    let c_minus : Fin m → Euc 2 := fun i => c i + WithLp.toLp 2 ![0, -((11 / 14 : ℝ) * R_out i)]
    let ρ_flank : Fin m → ℝ := fun i => R_out i / 28
    ∃ (C' : SmoothCap4D (extra05E_sub25_parBdry x)) (ρ_ext : Euc 2 → ℝ),
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Set.range C'.disc.framing ⊆ U_env ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C'.disc.framing) ∧
      Disjoint (Set.range C'.disc.framing) Z_extra ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (Set.range C'.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (Set.range C'.disc.framing) (s2bLocalFillGropeUnion S1) ∧
      Disjoint (Set.range C'.disc.framing) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (Set.range C'.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ l : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv l (sep.M_B1 l))) ∧
      (∀ l : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.framing) ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) ∧
      (∀ i : Fin m,
        0 < ρ_flank i ∧
        Metric.closedBall (c_plus i) (ρ_flank i) ⊆ Metric.ball (c i) (r_wall i) ∧
        Metric.closedBall (c_minus i) (ρ_flank i) ⊆ Metric.ball (c i) (r_wall i) ∧
        Disjoint (Metric.closedBall (c_plus i) (ρ_flank i)) (Metric.closedBall (c_minus i) (ρ_flank i)) ∧
        (∀ u ∈ Metric.closedBall (c_plus i) (ρ_flank i) ∪ Metric.closedBall (c_minus i) (ρ_flank i),
          (5 / 4 : ℝ) ≤ |((7 / 4 : ℝ) / R_out i) * (u 1 - c i 1)| ∧
          |((7 / 4 : ℝ) / R_out i) * (u 1 - c i 1)| ≤ 7 / 4 ∧
          ∀ n : ClosedD2,
            swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i / 2) (A_of i) (c i)
              (euc2ProdToEuc4 (u, n.1)) ∈
                swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i) '' sub24Seal07Box (δ_r i) ∧
            swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i / 2) (A_of i) (c i)
              (euc2ProdToEuc4 (u, n.1)) ∉ v6StepDKbB Qv)) := by
  intro θ_of A_of c_plus c_minus ρ_flank
  have hRo0 (i : Fin m) : 0 < R_out i := by linarith [hr0 i, hrM i, hMo i]
  have hsr0 (i : Fin m) : 0 < η_r i / R_out i := div_pos (hηr0 i) (hRo0 i)
  have hsw0 (i : Fin m) : 0 < (7 / 4 : ℝ) / R_out i := div_pos (by norm_num) (hRo0 i)
  have hθ_of (i : Fin m) : |θ_of i| ≤ 3 / 4 :=
    (swP1LinkA02_abs_arcsin_neg8_le (hα0 i) (hα200 i)).trans (by linarith [hα200 i])
  have he0_of (i : Fin m) : e_dock i / 2 ≠ 0 := div_ne_zero (he0 i) (by norm_num)
  have he_of (i : Fin m) : |e_dock i / 2| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [he_le i]
  have hdet_of (i : Fin m) : swBBPush03Det2 (A_of i) ≠ 0 := by
    unfold swBBPush03Det2 A_of swP1LinkA02DiagMat; simp
    exact ⟨(hηr0 i).ne', (hRo0 i).ne'⟩
  have hbox_in (i : Fin m) (u' : Euc 2) (hu' : ‖u' - c i‖ < R_out i) :
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of i) (c i) := by
    have hu0 : |u' 0 - c i 0| ≤ R_out i :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - c i) (0 : Fin 2)).trans hu'.le)
    have hu1 : |u' 1 - c i 1| ≤ R_out i :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - c i) (1 : Fin 2)).trans hu'.le)
    have hdx : |(η_r i / R_out i) * (u' 0 - c i 0)| ≤ η_r i := by
      rw [abs_mul, abs_of_pos (hsr0 i)]
      calc (η_r i / R_out i) * |u' 0 - c i 0| ≤ (η_r i / R_out i) * R_out i :=
            mul_le_mul_of_nonneg_left hu0 (hsr0 i).le
        _ = η_r i := div_mul_cancel₀ _ (hRo0 i).ne'
    have hdw : |((7 / 4 : ℝ) / R_out i) * (u' 1 - c i 1)| ≤ 7 / 4 := by
      rw [abs_mul, abs_of_pos (hsw0 i)]
      calc ((7 / 4 : ℝ) / R_out i) * |u' 1 - c i 1| ≤ ((7 / 4 : ℝ) / R_out i) * R_out i :=
            mul_le_mul_of_nonneg_left hu1 (hsw0 i).le
        _ = 7 / 4 := div_mul_cancel₀ _ (hRo0 i).ne'
    refine ⟨?_, ?_, ?_, by change |(0 : ℝ)| < 3 / 2; norm_num, by change |(0 : ℝ)| < 3 / 2; norm_num⟩
    · change 0 < 1 + (η_r i / R_out i) * (u' 0 - c i 0) + 0 * (u' 1 - c i 1)
      linarith [(abs_le.mp hdx).1, hηr_le i, hδr14 i]
    · change 1 + (η_r i / R_out i) * (u' 0 - c i 0) + 0 * (u' 1 - c i 1) < 3 / 2
      linarith [(abs_le.mp hdx).2, hηr_le i, hδr14 i]
    · change |0 * (u' 0 - c i 0) + ((7 / 4 : ℝ) / R_out i) * (u' 1 - c i 1)| < 2
      rw [zero_mul, zero_add]; linarith
  have hseg_strict (i : Fin m) :
      Real.sqrt ((1 - Real.sin (θ_of i) ^ 2) * (A_of i 0 0 ^ 2 + A_of i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of i)| < r_wall i :=
    swP1LinkA02_diag_hseg_strict (hsr0 i) (hRo0 i) (hfit i)
  have hDock_clear (i : Fin m) (u' : Euc 2) (hu' : u' ∈ Metric.closedBall (c i) (r_wall i))
      (n : ClosedD2) :
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i / 2) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1)) ∉ (swBBPush06ParBranchP1Obs sep x ∪ Z_extra) ∧
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i / 2) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1)) ∈ U_env := by
    have hu'_Ro : u' ∈ Metric.closedBall (c i) (R_out i) :=
      Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu').trans (by linarith [hrM i, hMo i]))
    have hmemB := swP1LinkA02_diagWall_mem_dockBox Qv (l_of i)
      (θ := θ_of i) (θ₀ := θ₀_of i) (e := e_dock i) (hRo0 i) (hηr0 i) (hηr_le i) hu'_Ro n
    refine ⟨?_, hB_subU i hmemB⟩
    exact Set.disjoint_left.mp
      ((hB_disj i).mono_right (Set.union_subset_union_left Z_extra
        (swP1LinkA02_parBranchP1Obs_sub_allDockObstacles sep x))) hmemB
  obtain ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore', _, hSubU, hDiam, hZ', hT', hLoc', hOwnC',
      hForC', hDual', hCres', hOuter', hFiber', hPath'⟩ :=
    swBBPush06_actualParBranch_pure2DCore_to_P1Base hFull sep x C hZ_cl hU_open hU_diam hC_P1 hC_U
      hRsrc_lt hRb1 u_p δ hδ0 hu_in hu_disj c r_wall R_mid R_out R_wall hr0 hrM hMo hoW
      hc_in hc_disj hc_avoid_u l_of θ_of θ₀_of (fun i => e_dock i / 2) A_of
      hθ_of he0_of he_of hdet_of hbox_in hseg_strict hcore_eq hDock_clear hOutside_C
  refine ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore', hSubU, hDiam, hZ', hT', hLoc', hOwnC',
    hForC', hDual', hCres', hOuter', hFiber', hPath', fun i => ?_⟩
  obtain ⟨hρf0, hsp, hsm, hdj, hfl_p, hfl_m⟩ :=
    swP1LinkA02_twoFlank_exitDisks_in_emptyBandDock Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (l_of i)
      (hα0 i) (hα200 i) (he0 i) (he_le i) (hδr14 i) (hηr0 i) (hηr_le i)
      (hRo0 i) (hfit i) (by linarith [hrM i, hMo i])
  refine ⟨hρf0, hsp, hsm, hdj, fun u hu => ?_⟩
  rcases hu with hp | hm
  · obtain ⟨⟨hlo, hhi⟩, hn⟩ := hfl_p u hp
    exact ⟨by rw [abs_of_pos (by linarith)]; exact hlo,
      by rw [abs_of_pos (by linarith)]; exact hhi, hn⟩
  · obtain ⟨⟨hlo, hhi⟩, hn⟩ := hfl_m u hm
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg (by linarith)]; linarith, hn⟩

end UnderpassAndP1Base

#print axioms Poincare4DModern.Core.swP1LinkA02_realWallChart_halfE
#print axioms Poincare4DModern.Core.swP1LinkA02_parBranchP1Obs_sub_allDockObstacles
#print axioms Poincare4DModern.Core.swP1LinkA02_emptyBandDock_stretchPush_diffeo4D
#print axioms Poincare4DModern.Core.swP1LinkA02_twoFlank_exitDisks_in_emptyBandDock
#print axioms Poincare4DModern.Core.swP1LinkA02_bPartner_underpass_plus_emptyBandPush_diffeo4D
#print axioms Poincare4DModern.Core.swP1LinkA02_emptyBand_actualParBranch_to_P1Base_and_flanks

end Poincare4DModern.Core
