/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_06_ActualSingleCrossingV3BStep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_07_FiberImageSourceLocalV3BBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwCaseAAlt_08`: Universal Stage-1 + `LocalFill` + `P₁`/`P₂` Obstacle-Clear Offset Real-Wall Box
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_08_Stage1ClearOffsetWallBox4D`)

Zero-overlap companion to `SwCaseAAlt_06`, `SwRootWire_06`, and `SwM1Donor_04` extending `GPT-V3B-39`
(`#317`):

Instead of only checking avoidance of a single branch's own `basisB` attachment, we observe that at
`α' = 0, e = 0, r_u = 1, w ∈ [-1, 1]` every boundary point
`swCaseAAltRealWallChart Qv l_y 0 θ₀ 0 ![1, w, 0, 0]` belongs SIMULTANEOUSLY to `v0AllCapBdy Qv` AND
to `SwarmV5.swarmRound2ExactDualCore Qv l_y (sep.M_B1 l_y)`, hence automatically avoids the ENTIRE
closed Stage-1 + `.localFill` union `(⋃ m, (S1.T m).stage.toThickened.thickening) ∪ s2bLocalFillGropeUnion S1`!

By compactness (`generalized_tube_lemma` + `IsCompact.exists_thickening_subset_open`) combined with
compiled `SwCaseAAlt_06.swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles`, we obtain uniform
(independent of `θ₀ : ℝ`!) constants `α_cut ∈ (0, 1/200]`, `e_cut > 0`, `W_flank ∈ (1, 3/2]` such
that for EVERY `0 < α' ≤ α_cut`, `|e| ≤ min (4 * α') e_cut`, and `θ₀ : ℝ`, there exists
`δ_r ∈ (0, 1/4)` for which EVERY point of the full two-flank 4D box
`[1 - δ_r, 1 + δ_r] × [-W_flank, W_flank] × ClosedD2` under
`swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α'))) θ₀ e` simultaneously:
1. Clears ALL Stage-1 thickenings `⋃ m, (S1.T m).stage.toThickened.thickening` (including EVERY own
   and foreign attaching region `b x` — automatically satisfying `open_disj_bdy`, `hSeam`, and
   `hBody_disj_foreign_stage1` even for B self-hits `x = y`!),
2. Clears ALL `s2bLocalFillGropeUnion S1` (`hBody_disj_localFill`),
3. Clears ALL `swCaseAAlt06P1WallObstacles sep` (`stage3WhitneyObstacle`, ALL own & foreign
   `outerCollar`, ALL `extra05E_crescentUnion`, ALL `Set.range (sep.M_A1 m).disc.core`, and ALL
   `SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)`),
4. Satisfies exact full-width `v6StepDKbB Qv` membership `↔ r_u = 1 ∧ w ^ 2 + sin² θ ≤ 1`, with BOTH
   flanks `1 < |w| ≤ W_flank` 100% clear of `v6StepDKbB Qv`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stage1ClearOffsetWallBox

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Unified closed Stage-1 + `.localFill` obstacle union. -/
def swCaseAAlt08Stage1AndLocalFillObs
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪ s2bLocalFillGropeUnion S1

lemma swCaseAAlt08_isClosed_stage1AndLocalFillObs
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (swCaseAAlt08Stage1AndLocalFillObs S1) :=
  ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed).union
    (s2bLocalFillGropeUnion_isClosed S1)

/-- Every `w 1 = 0` boundary point of `b_B l_y` (`‖u₀‖ = 1`, `w ∈ [-1, 1]`) lies in `v6StepDKbB Qv`
(hence `v0AllCapBdy Qv`) AND in `SwarmV5.swarmRound2ExactDualCore Qv l_y (sep.M_B1 l_y)`, so it
automatically avoids the ENTIRE closed Stage-1 + `.localFill` union `swCaseAAlt08Stage1AndLocalFillObs S1`! -/
theorem swCaseAAlt08_bdyW1Zero_avoids_stage1AndLocalFillObs
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (hRet_clear_bdy : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) (v0AllCapBdy Qv))
    (l_y : Qv.Q.S.κ) {u₀ : Euc 2} (hu₀ : ‖u₀‖ = 1) {w : ℝ} (hw : w ∈ Set.Icc (-(1 : ℝ)) 1) :
    let x := (Qv.Q.cornerChart l_y).chart.scaledEmbed
        (swarmMeridianBExt (euc2ProdToEuc4 (u₀, WithLp.toLp 2 ![w, (0 : ℝ)])))
    x ∈ v6StepDKbB Qv ∧ x ∉ swCaseAAlt08Stage1AndLocalFillObs S1 := by
  have hw_norm : ‖(WithLp.toLp 2 ![w, (0 : ℝ)] : Euc 2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![w, (0 : ℝ)] : Euc 2)‖ ^ 2 = w ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        abs_zero, zero_pow two_ne_zero, add_zero]
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![w, (0 : ℝ)] : Euc 2)]
  let p : StandardHandle :=
    (⟨u₀, mem_closedBall_zero_iff.mpr hu₀.le⟩,
     ⟨WithLp.toLp 2 ![w, (0 : ℝ)], mem_closedBall_zero_iff.mpr hw_norm⟩)
  let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu₀⟩
  let x : M := (Qv.Q.cornerChart l_y).chart.scaledEmbed (swarmModelMeridianB.framing p)
  change x ∈ v6StepDKbB Qv ∧ x ∉ swCaseAAlt08Stage1AndLocalFillObs S1
  have hx_v6 : x ∈ v6StepDKbB Qv := by
    have hEq : x = (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map pa := by
      rw [hLift.basisB_map_eq l_y pa, ← swarmModelMeridianB.agrees_boundary pa]
    rw [hEq]
    exact Set.mem_iUnion.mpr ⟨l_y, pa, rfl⟩
  have hx_bdy : x ∈ v0AllCapBdy Qv := swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy hx_v6
  refine ⟨hx_v6, ?_⟩
  have hx_dual : x ∈ SwarmV5.swarmRound2ExactDualCore Qv l_y (sep.M_B1 l_y) := by
    have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by change (1 / 2 : ℝ) ≤ ‖u₀‖; rw [hu₀]; norm_num
    have hEq : (sep.M_B1 l_y).disc.framing p = x := sep.validMB1.hCollar l_y p hp_half
    exact Or.inl (Or.inr ⟨p, ⟨hp_half, rfl⟩, hEq⟩)
  have hx_M1 : x ∈ Set.range (sep.M_A1 l_y).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv l_y (sep.M_B1 l_y) := Or.inr hx_dual
  rintro (hS1 | hLoc)
  · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
    rw [S1.stage1_thickening_eq m] at hm
    rcases hm with hRet | hTor
    · exact Set.disjoint_left.mp (hRet_clear_bdy m) hRet hx_bdy
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor l_y m j) hj hx_M1
  · rcases Set.mem_iUnion.mp hLoc with ⟨⟨m, j⟩, hmj⟩
    cases hk : S1.kind m j with
    | parallelTorus => simp [hk] at hmj
    | localFill _ fill _ _ _ _ _ _ =>
      simp only [hk] at hmj
      have hn : ¬ S1.isParTorus m j := by
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hsub : fill.GA.carrier ∪ fill.GB.carrier ⊆
          (S1.B.base m).F (S1.ρ m) '' (handleToEuc4 ''
            {q : StandardHandle | ‖(q.1 : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j}) :=
        (union_subset fill.hGA_sub fill.hGB_sub).trans
          (Set.image_mono (Set.image_mono (by exact fun q hq => hq.1.le)))
      exact Set.disjoint_left.mp (sep.hM1_clear_localFill_closed l_y m j hn) (hsub hmj) hx_M1

private lemma swCaseAAlt08_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma swCaseAAlt08_norm_rotAngle2D_base (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]

private lemma swCaseAAlt08_uniform_tube_of_slice
    {U_open : Set (((ℝ × ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)))}
    (hU_open : IsOpen U_open)
    (hSub_U :
      (({((0 : ℝ), (0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ × ℝ)) ×ˢ Set.Icc (-(1 : ℝ)) 1) ×ˢ
        ({u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1} ×ˢ {n : ℝ × ℝ | n.1 ^ 2 + n.2 ^ 2 ≤ 1}) ⊆ U_open) :
    ∃ (α_cut e_cut δ_r0 W_flank : ℝ),
      0 < α_cut ∧ α_cut ≤ 1 / 200 ∧
      0 < e_cut ∧ e_cut ≤ 1 / 8 ∧
      0 < δ_r0 ∧ δ_r0 < 1 / 4 ∧
      1 < W_flank ∧ W_flank ≤ 3 / 2 ∧
      ∀ {α' e r_u w : ℝ},
        0 < α' → α' ≤ α_cut → |e| ≤ e_cut →
        r_u ∈ Set.Icc (1 - δ_r0) (1 + δ_r0) →
        w ∈ Set.Icc (-W_flank) W_flank →
        ∀ {u₀ n : ℝ × ℝ}, u₀.1 ^ 2 + u₀.2 ^ 2 = 1 → n.1 ^ 2 + n.2 ^ 2 ≤ 1 →
          (((α', e, r_u), w), (u₀, n)) ∈ U_open := by
  let K1 : Set ((ℝ × ℝ × ℝ) × ℝ) :=
    ({((0 : ℝ), (0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ × ℝ)) ×ˢ Set.Icc (-(1 : ℝ)) 1
  let S1_circ : Set (ℝ × ℝ) := {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1}
  let D2 : Set (ℝ × ℝ) := {n : ℝ × ℝ | n.1 ^ 2 + n.2 ^ 2 ≤ 1}
  have hS1_cpt : IsCompact S1_circ :=
    ((isCompact_Icc (a := -(1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun u hu => by
        change u.1 ^ 2 + u.2 ^ 2 = 1 at hu
        exact ⟨⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩,
          ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩⟩)
  have hD2_cpt : IsCompact D2 :=
    ((isCompact_Icc (a := -(1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun n hn => by
        change n.1 ^ 2 + n.2 ^ 2 ≤ 1 at hn
        exact ⟨⟨by nlinarith [sq_nonneg n.2], by nlinarith [sq_nonneg n.2]⟩,
          ⟨by nlinarith [sq_nonneg n.1], by nlinarith [sq_nonneg n.1]⟩⟩)
  let K2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := S1_circ ×ˢ D2
  have hK1_cpt : IsCompact K1 := isCompact_singleton.prod isCompact_Icc
  have hK2_cpt : IsCompact K2 := hS1_cpt.prod hD2_cpt
  obtain ⟨V, _, hV_open, _, hK1_V, hK2_sub, hProd_sub⟩ :=
    generalized_tube_lemma hK1_cpt hK2_cpt hU_open hSub_U
  obtain ⟨ε, hε0, hε_sub⟩ := hK1_cpt.exists_thickening_subset_open hV_open hK1_V
  let α_cut : ℝ := min (ε / 4) (1 / 200)
  let e_cut : ℝ := min (ε / 4) (1 / 8)
  let δ_r0 : ℝ := min (ε / 4) (1 / 8)
  let W_flank : ℝ := 1 + min (ε / 4) (1 / 2)
  refine ⟨α_cut, e_cut, δ_r0, W_flank,
    by dsimp only [α_cut]; positivity, min_le_right _ _,
    by dsimp only [e_cut]; positivity, min_le_right _ _,
    by dsimp only [δ_r0]; positivity,
    by dsimp only [δ_r0]; linarith [min_le_right (ε / 4) (1 / 8)],
    by dsimp only [W_flank]; linarith [lt_min (by positivity : (0 : ℝ) < ε / 4) (by norm_num : (0 : ℝ) < 1 / 2)],
    by dsimp only [W_flank]; linarith [min_le_right (ε / 4) (1 / 2)], ?_⟩
  intro α' e r_u w hα0 hα_le he_le hru_mem hw_mem u₀ n hu₀ hn
  let w' : ℝ := max (-(1 : ℝ)) (min 1 w)
  have hw'_mem : w' ∈ Set.Icc (-(1 : ℝ)) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hww' : |w - w'| ≤ ε / 4 := by
    have hW_le : W_flank ≤ 1 + ε / 4 := by dsimp only [W_flank]; linarith [min_le_left (ε / 4) (1 / 2)]
    dsimp only [w']
    by_cases h1 : w ≤ 1
    · rw [min_eq_right h1]
      by_cases h2 : -(1 : ℝ) ≤ w
      · rw [max_eq_right h2, sub_self, abs_zero]; positivity
      · rw [max_eq_left (le_of_not_ge h2), abs_le]; constructor <;> linarith [hw_mem.1]
    · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num : -(1 : ℝ) ≤ 1), abs_le]
      constructor <;> linarith [hw_mem.2]
  have hdist_lt :
      dist (((α', e, r_u), w) : (ℝ × ℝ × ℝ) × ℝ) (((0, 0, 1), w') : (ℝ × ℝ × ℝ) × ℝ) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    have hα_lt : |α' - 0| < ε := by
      rw [sub_zero, abs_of_pos hα0]; linarith [min_le_left (ε / 4) (1 / 200)]
    have he_lt : |e - 0| < ε := by
      rw [sub_zero]; linarith [min_le_left (ε / 4) (1 / 8)]
    have hru_lt : |r_u - 1| < ε := by
      have h1 : |r_u - 1| ≤ δ_r0 := abs_le.mpr ⟨by linarith [hru_mem.1], by linarith [hru_mem.2]⟩
      linarith [min_le_left (ε / 4) (1 / 8)]
    have hw_lt : |w - w'| < ε := by linarith
    exact max_lt (max_lt hα_lt (max_lt he_lt hru_lt)) hw_lt
  have hp1_V : (((α', e, r_u), w) : (ℝ × ℝ × ℝ) × ℝ) ∈ V :=
    hε_sub (Metric.mem_thickening_iff.mpr ⟨((0, 0, 1), w'), ⟨rfl, hw'_mem⟩, hdist_lt⟩)
  have hk2 : (u₀, n) ∈ K2 := ⟨hu₀, hn⟩
  exact hProd_sub (a := (((α', e, r_u), w), (u₀, n))) ⟨hp1_V, hK2_sub hk2⟩

/-- **Uniform Stage-1 + `LocalFill` + Extra Closed Obstacle Clearance (Independent of `θ₀`)**:
Produces uniform `α_cut ∈ (0, 1/200]`, `e_cut ∈ (0, 1/8]`, `δ_r0 ∈ (0, 1/4)`, and `W_flank ∈ (1, 3/2]`
such that EVERY point `swCaseAAltRealWallChart Qv l_y (arcsin(-8 α')) θ₀ e ![r_u, w, n 0, n 1]` with
`0 < α' ≤ α_cut`, `|e| ≤ e_cut`, `θ₀ : ℝ`, `r_u ∈ [1 - δ_r0, 1 + δ_r0]`, `w ∈ [-W_flank, W_flank]`,
and `n : ClosedD2` avoids `swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_extra` for ANY closed `Z_extra`
disjoint from `v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1` (which automatically holds for
`Z_extra = ∅`, thinned donor bodies, exterior tubes, top caps, AND `CdxSolUltra_03C` kept source bases!). -/
theorem swCaseAAlt08_uniform_offsetWallBox_avoids_stage1AndLocalFill
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (hRet_clear_bdy : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) (v0AllCapBdy Qv))
    (l_y : Qv.Q.S.κ)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_clear : Disjoint Z_extra (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1)) :
    ∃ (α_cut e_cut δ_r0 W_flank : ℝ),
      0 < α_cut ∧ α_cut ≤ 1 / 200 ∧
      0 < e_cut ∧ e_cut ≤ 1 / 8 ∧
      0 < δ_r0 ∧ δ_r0 < 1 / 4 ∧
      1 < W_flank ∧ W_flank ≤ 3 / 2 ∧
      ∀ {α' θ₀ e r_u w : ℝ},
        0 < α' → α' ≤ α_cut → |e| ≤ e_cut →
        r_u ∈ Set.Icc (1 - δ_r0) (1 + δ_r0) →
        w ∈ Set.Icc (-W_flank) W_flank →
        ∀ n : ClosedD2,
          swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α'))) θ₀ e
            (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∉
            swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_extra := by
  let P1 := (ℝ × ℝ × ℝ) × ℝ
  let P2 := (ℝ × ℝ) × (ℝ × ℝ)
  let S_dom : Set (P1 × P2) :=
    ((Set.Ioo (-(1 / 16 : ℝ)) (1 / 16) ×ˢ (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.Ioo (1 / 2 : ℝ) (3 / 2))) ×ˢ
      Set.univ) ×ˢ ({u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 25 / 16} ×ˢ Set.univ)
  let modMap : P1 × P2 → Euc4 := fun q =>
    let α' := q.1.1.1
    let e := q.1.1.2.1
    let r_u := q.1.1.2.2
    let w := q.1.2
    let u₀ : Euc 2 := WithLp.toLp 2 ![q.2.1.1, q.2.1.2]
    let n₀ := q.2.2.1
    let n₁ := q.2.2.2
    let θ := Real.arcsin (-(8 * α'))
    let u_vec : Euc 2 := r_u • rotAngle2D (e * n₀) u₀
    let w_vec : Euc 2 :=
      WithLp.toLp 2 ![w * (Real.cos (θ + e * n₁) / Real.cos θ), Real.sin (θ + e * n₁)]
    swarmMeridianBExt (euc2ProdToEuc4 (u_vec, w_vec))
  have hS_open : IsOpen S_dom :=
    ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).prod isOpen_univ).prod
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).prod isOpen_univ)
  have hmod_contOn : ContinuousOn modMap S_dom := by
    have hα : Continuous (fun q : P1 × P2 => q.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    have he : Continuous (fun q : P1 × P2 => q.1.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have hru : Continuous (fun q : P1 × P2 => q.1.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have hw : Continuous (fun q : P1 × P2 => q.1.2) :=
      continuous_snd.comp continuous_fst
    have hu00 : Continuous (fun q : P1 × P2 => q.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have hu01 : Continuous (fun q : P1 × P2 => q.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    have hn0 : Continuous (fun q : P1 × P2 => q.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hn1 : Continuous (fun q : P1 × P2 => q.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hθ : Continuous (fun q : P1 × P2 => Real.arcsin (-(8 * q.1.1.1))) :=
      Real.continuous_arcsin.comp (continuous_const.mul hα).neg
    have hrot : Continuous (fun q : P1 × P2 =>
        rotAngle2D (q.1.1.2.1 * q.2.2.1) (WithLp.toLp 2 ![q.2.1.1, q.2.1.2])) := by
      have hEq : (fun q : P1 × P2 =>
          rotAngle2D (q.1.1.2.1 * q.2.2.1) (WithLp.toLp 2 ![q.2.1.1, q.2.1.2])) = fun q =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![Real.cos (q.1.1.2.1 * q.2.2.1) * q.2.1.1 - Real.sin (q.1.1.2.1 * q.2.2.1) * q.2.1.2,
              Real.sin (q.1.1.2.1 * q.2.2.1) * q.2.1.1 + Real.cos (q.1.1.2.1 * q.2.2.1) * q.2.1.2] := by
        funext q; ext i; fin_cases i <;> simp [rotAngle2D]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact ((Real.continuous_cos.comp (he.mul hn0)).mul hu00).sub
          ((Real.continuous_sin.comp (he.mul hn0)).mul hu01)
      · exact ((Real.continuous_sin.comp (he.mul hn0)).mul hu00).add
          ((Real.continuous_cos.comp (he.mul hn0)).mul hu01)
    have hu_vec : Continuous (fun q : P1 × P2 =>
        q.1.1.2.2 • rotAngle2D (q.1.1.2.1 * q.2.2.1) (WithLp.toLp 2 ![q.2.1.1, q.2.1.2])) :=
      hru.smul hrot
    have hcosθ_ne : ∀ q ∈ S_dom, Real.cos (Real.arcsin (-(8 * q.1.1.1))) ≠ 0 := by
      intro q hq
      have hα_abs : |q.1.1.1| < 1 / 16 := abs_lt.mpr hq.1.1.1
      have h8 : |-(8 * q.1.1.1)| ≤ 1 / 2 := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hpos : 0 < Real.cos (Real.arcsin (-(8 * q.1.1.1))) := by
        rw [Real.cos_arcsin]
        exact Real.sqrt_pos.mpr (by nlinarith [(abs_le.mp h8).1, (abs_le.mp h8).2])
      exact hpos.ne'
    have hw_vec : ContinuousOn (fun q : P1 × P2 =>
        (WithLp.toLp 2 ![q.1.2 * (Real.cos (Real.arcsin (-(8 * q.1.1.1)) + q.1.1.2.1 * q.2.2.2) /
          Real.cos (Real.arcsin (-(8 * q.1.1.1)))),
          Real.sin (Real.arcsin (-(8 * q.1.1.1)) + q.1.1.2.1 * q.2.2.2)] : Euc 2)) S_dom := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact hw.continuousOn.mul ((Real.continuous_cos.comp (hθ.add (he.mul hn1))).continuousOn.div
          (Real.continuous_cos.comp hθ).continuousOn hcosθ_ne)
      · exact (Real.continuous_sin.comp (hθ.add (he.mul hn1))).continuousOn
    exact contDiff_swarmMeridianBExt.continuous.comp_continuousOn
      (euc2ProdToEuc4CLM.continuous.comp_continuousOn (hu_vec.continuousOn.prodMk hw_vec))
  have hmod_ball4 : ∀ q ∈ S_dom, modMap q ∈ Metric.closedBall (0 : Euc4) 4 := by
    intro q hq
    have hru_le : |q.1.1.2.2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hq.1.1.2.2.1], hq.1.1.2.2.2.le⟩
    have hu0_le : ‖(WithLp.toLp 2 ![q.2.1.1, q.2.1.2] : Euc 2)‖ ≤ 5 / 4 := by
      have hsq : ‖(WithLp.toLp 2 ![q.2.1.1, q.2.1.2] : Euc 2)‖ ^ 2 = q.2.1.1 ^ 2 + q.2.1.2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hlt : q.2.1.1 ^ 2 + q.2.1.2 ^ 2 < 25 / 16 := hq.2.1
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.2.1.1, q.2.1.2] : Euc 2)]
    have hu_le : ‖q.1.1.2.2 • rotAngle2D (q.1.1.2.1 * q.2.2.1) (WithLp.toLp 2 ![q.2.1.1, q.2.1.2])‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_rotAngle2D]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.2.1.1, q.2.1.2] : Euc 2), abs_nonneg q.1.1.2.2]
    dsimp only [modMap]
    unfold swarmMeridianBExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
    set y : ℝ := Real.sin (Real.arcsin (-(8 * q.1.1.1)) + q.1.1.2.1 * q.2.2.2) / 8
    have ha : |1 - (Real.cos y + Real.sin y) / 64| ≤ 2 :=
      abs_le.mpr ⟨by linarith [Real.cos_le_one y, Real.sin_le_one y],
        by linarith [(abs_le.mp (Real.abs_cos_le_one y)).1, (abs_le.mp (Real.abs_sin_le_one y)).1]⟩
    have hb : |1 - (Real.cos y - Real.sin y) / 64| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith [Real.cos_le_one y, (abs_le.mp (Real.abs_sin_le_one y)).1],
        by linarith [(abs_le.mp (Real.abs_cos_le_one y)).1, Real.sin_le_one y]⟩
    set v1 : Euc 2 := (1 - (Real.cos y + Real.sin y) / 64) •
        rotAngle2D (swarmShiftAngle (q.1.2 * (Real.cos (Real.arcsin (-(8 * q.1.1.1)) + q.1.1.2.1 * q.2.2.2) /
          Real.cos (Real.arcsin (-(8 * q.1.1.1)))) / 8)) torusBaseE0
    set v2 : Euc 2 := (1 - (Real.cos y - Real.sin y) / 64) •
        swarmDiskShift2D (-(q.1.1.2.2 • rotAngle2D (q.1.1.2.1 * q.2.2.1) (WithLp.toLp 2 ![q.2.1.1, q.2.1.2])))
    have hn1 : ‖v1‖ ≤ 2 := by
      dsimp only [v1]; rw [norm_smul, Real.norm_eq_abs, swCaseAAlt08_norm_rotAngle2D_base, mul_one]; exact ha
    have hn2 : ‖v2‖ ≤ 3 := by
      dsimp only [v2]; rw [norm_smul, Real.norm_eq_abs, norm_swarmDiskShift2D, norm_neg]
      nlinarith [norm_nonneg (q.1.1.2.2 • rotAngle2D (q.1.1.2.1 * q.2.2.1) (WithLp.toLp 2 ![q.2.1.1, q.2.1.2])),
        abs_nonneg (1 - (Real.cos y - Real.sin y) / 64)]
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖euc2ProdToEuc4 (v1, v2)‖ ^ 2 ≤ 4 ^ 2 := by
      have heq : ‖euc2ProdToEuc4 (v1, v2)‖ ^ 2 = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]; ring
      rw [heq]; nlinarith [norm_nonneg v1, norm_nonneg v2]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (v1, v2))]
  let F : P1 × P2 → M := fun q => (Qv.Q.cornerChart l_y).chart.scaledEmbed (modMap q)
  have hF_contOn : ContinuousOn F S_dom :=
    ((Qv.Q.cornerChart l_y).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l_y).scale_four.le).comp
      hmod_contOn hmod_ball4
  let U_open : Set (P1 × P2) := S_dom ∩ F ⁻¹' (swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_extra)ᶜ
  have hU_open : IsOpen U_open :=
    hF_contOn.isOpen_inter_preimage hS_open
      ((swCaseAAlt08_isClosed_stage1AndLocalFillObs S1).union hZ_cl).isOpen_compl
  have hSub_U :
      (({((0 : ℝ), (0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ × ℝ)) ×ˢ Set.Icc (-(1 : ℝ)) 1) ×ˢ
        ({u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = 1} ×ˢ {n : ℝ × ℝ | n.1 ^ 2 + n.2 ^ 2 ≤ 1}) ⊆ U_open := by
    rintro ⟨⟨⟨α', e, r_u⟩, w⟩, ⟨u₀, n⟩⟩ ⟨⟨h0, hw⟩, ⟨hu₀, _⟩⟩
    rw [Set.mem_singleton_iff] at h0
    rcases Prod.mk.inj h0 with ⟨rfl, h0'⟩
    rcases Prod.mk.inj h0' with ⟨rfl, rfl⟩
    have hu₀_norm : ‖(WithLp.toLp 2 ![u₀.1, u₀.2] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![u₀.1, u₀.2] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        exact hu₀
      nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀.1, u₀.2] : Euc 2)]
    refine ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, trivial⟩,
      ⟨by change u₀.1 ^ 2 + u₀.2 ^ 2 < 25 / 16; linarith [show u₀.1 ^ 2 + u₀.2 ^ 2 = 1 from hu₀], trivial⟩⟩, ?_⟩
    have hmod0 : modMap (((0, 0, 1), w), (u₀, n)) =
        swarmMeridianBExt (euc2ProdToEuc4 (WithLp.toLp 2 ![u₀.1, u₀.2], WithLp.toLp 2 ![w, (0 : ℝ)])) := by
      dsimp only [modMap]
      have hrot0 : rotAngle2D 0 (WithLp.toLp 2 ![u₀.1, u₀.2]) = WithLp.toLp 2 ![u₀.1, u₀.2] := by
        ext i; fin_cases i <;> simp [rotAngle2D]
      simp [hrot0]
    change (Qv.Q.cornerChart l_y).chart.scaledEmbed (modMap (((0, 0, 1), w), (u₀, n))) ∉
      swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_extra
    rw [hmod0]
    have ⟨hv6, hns1⟩ := swCaseAAlt08_bdyW1Zero_avoids_stage1AndLocalFillObs sep hRet_clear_bdy l_y hu₀_norm hw
    rintro (hS1 | hZ)
    · exact hns1 hS1
    · exact Set.disjoint_left.mp hZ_clear hZ ⟨hv6, hns1⟩
  obtain ⟨α_cut, e_cut, δ_r0, W_flank, hαc0, hαc200, hec0, hec8, hδ0, hδ14, hW1, hW32, hTube⟩ :=
    swCaseAAlt08_uniform_tube_of_slice hU_open hSub_U
  refine ⟨α_cut, e_cut, δ_r0, W_flank, hαc0, hαc200, hec0, hec8, hδ0, hδ14, hW1, hW32, ?_⟩
  intro α' θ₀ e r_u w hα0 hα_le he_le hru_mem hw_mem n
  let u₀ : Euc 2 := rotAngle2D θ₀ torusBaseE0
  have hu₀_sq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have h1 : ‖u₀‖ = 1 := swCaseAAlt08_norm_rotAngle2D_base θ₀
    have hsq : ‖u₀‖ ^ 2 = (u₀ 0) ^ 2 + (u₀ 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hn_sq : (n.1 0) ^ 2 + (n.1 1) ^ 2 ≤ 1 := by
    have h1 : ‖n.1‖ ≤ 1 := mem_closedBall_zero_iff.mp n.2
    have hsq : ‖n.1‖ ^ 2 = (n.1 0) ^ 2 + (n.1 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg n.1]
  have hAvoid := (hTube (u₀ := (u₀ 0, u₀ 1)) (n := (n.1 0, n.1 1))
    hα0 hα_le he_le hru_mem hw_mem hu₀_sq hn_sq).2
  have hEq : F (((α', e, r_u), w), ((u₀ 0, u₀ 1), (n.1 0, n.1 1))) =
      swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α'))) θ₀ e
        (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) := by
    dsimp only [F, modMap, swCaseAAltRealWallChart, swCaseAAltRealWallModel]
    have hu_eq : (WithLp.toLp 2 ![u₀ 0, u₀ 1] : Euc 2) = rotAngle2D θ₀ torusBaseE0 := by
      ext i; fin_cases i <;> rfl
    have hrot : rotAngle2D (e * n.1 0) (WithLp.toLp 2 ![u₀ 0, u₀ 1]) =
        rotAngle2D (θ₀ + e * n.1 0) torusBaseE0 := by
      rw [hu_eq, swCaseAAlt08_rotAngle2D_add, add_comm]
    rw [hrot]; rfl
  exact hEq ▸ hAvoid

/-- **Master Theorem (`swCaseAAlt08_universal_stage1_and_P1_clear_offsetWallBox`)**:
Combines `swCaseAAlt08_uniform_offsetWallBox_avoids_stage1AndLocalFill` with compiled
`SwCaseAAlt_06.swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles` and
`SwCaseAAlt_05.swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff`:
gives uniform `α_cut ∈ (0, 1/200]`, `e_cut > 0`, `W_flank ∈ (1, 3/2]` (independent of `θ₀`) such that
for EVERY `0 < α' ≤ α_cut`, EVERY `|e| ≤ min (4 * α') e_cut`, and EVERY `θ₀ : ℝ`, there exists
`δ_r ∈ (0, 1/4)` such that EVERY point of the full two-flank 4D box
`[1 - δ_r, 1 + δ_r] × [-W_flank, W_flank] × ClosedD2` simultaneously clears:
1. ALL `swCaseAAlt06P1WallObstacles sep` (all `P₁`/`P₂` obstacles),
2. ALL Stage-1 thickenings (hence EVERY `b x` attaching region, solving `CdxSolUltra_01B` for ALL crossings!)
   AND ALL `s2bLocalFillGropeUnion S1`,
3. ANY extra closed obstacle `Z_extra` disjoint from `v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1`
   (including thinned donor bodies, exterior tubes, top caps, AND `CdxSolUltra_03C` kept source bases!),
while preserving exact full-width `v6StepDKbB Qv` membership `↔ r_u = 1 ∧ w ^ 2 + sin² θ ≤ 1`! -/
theorem swCaseAAlt08_universal_stage1_and_P1_clear_offsetWallBox
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (hRet_clear_bdy : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) (v0AllCapBdy Qv))
    (l_y : Qv.Q.S.κ)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_clear : Disjoint Z_extra (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1)) :
    ∃ (α_cut e_cut W_flank : ℝ),
      0 < α_cut ∧ α_cut ≤ 1 / 200 ∧
      0 < e_cut ∧ e_cut ≤ 1 / 8 ∧
      1 < W_flank ∧ W_flank ≤ 3 / 2 ∧
      ∀ {α' θ₀ e : ℝ},
        0 < α' → α' ≤ α_cut → |e| ≤ min (4 * α') e_cut →
        ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < 1 / 4 ∧
          ∀ r_u ∈ Set.Icc (1 - δ_r) (1 + δ_r), ∀ w ∈ Set.Icc (-W_flank) W_flank, ∀ n : ClosedD2,
            let θ := Real.arcsin (-(8 * α'));
            let pt := swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]);
            pt ∉ swCaseAAlt06P1WallObstacles sep ∪ (swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_extra) ∧
            (pt ∈ v6StepDKbB Qv ↔ r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) := by
  obtain ⟨α_cut, e_cut, δ_r0, W_flank, hαc0, hαc200, hec0, hec8, hδ0, _, hW1, hW32, hS1_avoid⟩ :=
    swCaseAAlt08_uniform_offsetWallBox_avoids_stage1AndLocalFill sep hRet_clear_bdy l_y hZ_cl hZ_clear
  refine ⟨α_cut, e_cut, W_flank, hαc0, hαc200, hec0, hec8, hW1, hW32, ?_⟩
  intro α' θ₀ e hα0 hα_le he_le
  have hα200 : α' ≤ 1 / 200 := hα_le.trans hαc200
  have he4 : |e| ≤ 4 * α' := he_le.trans (min_le_left _ _)
  have hec : |e| ≤ e_cut := he_le.trans (min_le_right _ _)
  obtain ⟨δ_r, hδr0, hδr14, hBox⟩ :=
    swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles hFull hExtra l_y hα0 hα200 he4
      ((swCaseAAlt08_isClosed_stage1AndLocalFillObs S1).union hZ_cl)
      (fun w hw n => hS1_avoid hα0 hα_le hec ⟨by linarith, by linarith⟩ hw n)
  refine ⟨δ_r, hδr0, hδr14, fun r_u hru w hw n => ?_⟩
  have hθ34 : |Real.arcsin (-(8 * α'))| ≤ 3 / 4 := by
    have hsin : Real.sin (Real.arcsin (-(8 * α'))) = -(8 * α') :=
      Real.sin_arcsin (by linarith) (by linarith)
    have hpi := Real.pi_gt_three
    have hmem : Real.arcsin (-(8 * α')) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have h34 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)
    refine abs_le.mpr ⟨?_, ?_⟩
    · by_contra! hlt
      have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ hlt
      rw [hsin, Real.sin_neg] at ht; linarith
    · by_contra! hgt
      have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem hgt
      rw [hsin] at ht; linarith
  refine ⟨hBox r_u hru w hw n,
    swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint l_y hθ34
      (hec.trans (hec8.trans (by norm_num)))
      (by linarith [hru.1]) (by linarith [hru.2])
      (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩) n⟩

end Stage1ClearOffsetWallBox

#print axioms swCaseAAlt08_isClosed_stage1AndLocalFillObs
#print axioms swCaseAAlt08_bdyW1Zero_avoids_stage1AndLocalFillObs
#print axioms swCaseAAlt08_uniform_offsetWallBox_avoids_stage1AndLocalFill
#print axioms swCaseAAlt08_universal_stage1_and_P1_clear_offsetWallBox

end Poincare4DModern.Core
