import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B3_RawWhitneyDiscsAndCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02D_StepDFinWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 — Module 03: Assembly-First Master Reduction (`sub32V3_of_pieces`, `k = 3`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_03_Assembly_4D`)

Implements the Assembly-Theorem-First closure of Frontier #3 `Sub3.2` (`V0BdyV2Sub32FinWhitneyV3`)
and `F3-Sub3` (`V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`) by
genuinely executing EVERY compiled global stage end-to-end inside the proof body:

1. **Stage 0 (`Sub32V2_01B2` + `Sub32V2_01B3`)**:
   - `sub32_stage0_clean_topCap_family`: cleans all Stage-2 top caps `topCap0` (preserving `M_B0 := W3.toV2.M_B`).
   - `sub32_stage0_build_raw_whitney`: builds paired hits, pairwise-disjoint collars `(ρ_c, Φ_col)`,
     clean strip homeos `(φ_F, φ_G)`, full obstacle clearance `hCol_clear_fullObs` (yielding
     `hCol_disj_whitney` directly!), and raw smooth Whitney discs `W_raw i` inside `(1/10) * R`
     avoiding `v0Stage4Obs Qv ⊇ v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`.
2. **Per-disc Step C (Pass 1 + Pass 2 + `S32C_01`/`S32C_04`/`S32C_06B1`/`V0_03A`)**:
   - `sub32_pass2_of_single_branch_steps`: executes `S32C_04.s32c_finite_stage1_stage2_in_shell`,
     `V0_03A.v0_vertCorridor_of_disj_bB`, and `S32C_06B1.s32c_finite_vertCorridor_induction` over all
     finitely many near Stage-2 `(GA l j ∪ GB l j)` branches!
   - `S32C_01.s32c_outerCollar_subset_stage1Obstacle` discharges `hf_disj_collar` automatically.
3. **Step D (`S31C_02D_StepDFinWhitney4D`) & `Sub3.3`+`Sub3.4` (`V0_03B` + `BdyV2_02` + `V0_02B`)**:
   - Feeds the assembled `S31CSub32StepCHandoffFinWhitney` directly into
     `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff` → `BdyV2Round2TubedWhitneyFamily`,
   - Feeds `sub32V3_of_pieces` directly into `V0_03B.v0_sub3V3_extraFull_of_finWhitneySub32V3` →
     `V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`!

### Exact Remaining Named Hypotheses (`k = 3`, zero `sorry`, strictly standard 3 axioms):
- `P₁ : Sub32Piece1_OwnBaseProbeClear`: Obstruction-14 own-base probe clearance (`ownProbe : S2BOwnBaseProbe Qv hLift`
  with `∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe`; already placed in `Z_extra` by `Sub2`
  and being added to `V0_03C` / `V0CanonicalInv2V3`).
- `P₂ : Sub32Piece2_Pass1Stage1Clear`: Per-disc Pass-1 Stage-1 clearance (`f₀ → f₁` avoiding `v0Stage4Obs_noCapBdy ∪
  v6StepDKbB ∪ ⋃ l, S1.T l ∪ K_S2_far` inside `(1/4) * R`, exact type of `R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`).
- `P₃ : Sub32Piece3_Pass2Stage2Clear`: Per-disc Pass-2 Stage-2 clearance (`f₁ → f_core` clearing all near
  `(GA l j ∪ GB l j)` bodies inside `(9/20) * R` with literal `hf_vert_corridor`, reduced by
  `sub32_pass2_of_single_branch_steps` to single-branch clearance using `BdyV2_06A` + `S32C_06B2` + `V0_03A`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Sub32V3NamedPieces

/-- **Named Piece `P₁` (`Sub32Piece1_OwnBaseProbeClear`)**:
Obstruction-14 own-base probe clearance for Stage-1 `S1`: supplies `ownProbe : S2BOwnBaseProbe Qv hLift`
whose closed probe `Z_own_probe` is disjoint from every `S1.B.swarmRetainedBase S1.ρ m` (already put
in `Z_extra` by `Sub2` at `S24C_03A:659` and unconditionally built pre-`S1` by `S2B_03B.s2b_exists_ownBaseProbe`). -/
def Sub32Piece1_OwnBaseProbeClear : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    V0Stage1ExtClear S1 →
    ∃ ownProbe : S2BOwnBaseProbe Qv hLift,
      ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe

/-- **Named Piece `P₂` (`Sub32Piece2_Pass1Stage1Clear`)**:
Per-disc Pass-1 Stage-1 clearance (`f₀ → f₁`) matching `R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`
verbatim: clears ALL Stage-1 thickenings `(S1.T l).stage.toThickened.thickening` AND all far Stage-2
bodies `K_S2_far` (not meeting the `(11/100) * R` shell) inside the `(1/4) * R` shell while staying
globally disjoint from `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`! -/
def Sub32Piece2_Pass1Stage1Clear : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Pairwise (fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall) →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        ∀ (p₀ : M) {ρ_c : ℝ}, 0 < ρ_c → ρ_c < 1 / 4 →
        ∀ {Φ_col : Euc4 → M},
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
            Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
          Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
            (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) →
          (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
            dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) →
        ∀ {f₀ : Euc 2 → M},
          ContinuousOn f₀ parabLens2D →
          (∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
          Disjoint (f₀ '' parabLens2D) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv) →
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f₀ p)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) →
          let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
          let K_S2_far : Set M :=
            ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
              let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
              if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2
          ∃ f₁ : Euc 2 → M,
            ContinuousOn f₁ parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            Disjoint (f₁ '' parabLens2D)
              (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
                (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ K_S2_far) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * R)

/-- **Named Piece `P₃` (`Sub32Piece3_Pass2Stage2Clear`)**:
Per-disc Pass-2 Stage-2 clearance (`f₁ → f_core`) clearing all near Stage-2 `(GA l j ∪ GB l j)`
bodies inside the `(9/20) * R` shell while preserving `v0Stage4Obs_noCapBdy Qv ∪ ⋃ l, S1.T l ∪ K_S2_far`
and certifying literal `S31C_02D` / `03D2D` `c = 0` vertical corridor `hf_vert_corridor`! -/
def Sub32Piece3_Pass2Stage2Clear : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Pairwise (fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall) →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        ∀ (p₀ : M) {ρ_c : ℝ}, 0 < ρ_c → ρ_c < 1 / 4 →
        ∀ {Φ_col : Euc4 → M},
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
            Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
          Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
            (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) →
          (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
            dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) →
        ∀ (k_self : Qv.Q.S.κ) (φ_F : Euc 2 ≃ₜ Euc 2),
          ContDiff ℝ ∞ φ_F →
          ContDiff ℝ ∞ φ_F.symm →
          ∀ {δ_strip : ℝ}, 0 < δ_strip → δ_strip < ρ_c / 4 →
          φ_F '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip ∧ |p 1| ≤ δ_strip} ⊆
            Metric.ball (0 : Euc 2) (1 / 2) →
          (∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
            Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
              discCoreMap4D (W3.toV2.M_B k_self).disc (φ_F (WithLp.toLp 2 ![s, t]))) →
          (∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
            ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
            discCoreMap4D (W3.toV2.M_B k).disc v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
              k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t])) →
          (∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
            ∀ s : ℝ, |s| < 1 →
            discCoreMap4D (W3.toV2.M_B k).disc v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) →
          (∀ k, k ≠ k_self →
            Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
              (Set.range (W3.toV2.M_B k).disc.core)) →
        let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
        let K_S2_far : Set M :=
          ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
            let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
            if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2
        ∀ {f₁ : Euc 2 → M},
          ContinuousOn f₁ parabLens2D →
          (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
          Disjoint (f₁ '' parabLens2D)
            (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
              (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ K_S2_far) →
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * R) →
          ∃ f_core : Euc 2 → M,
            ContinuousOn f_core parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * R) ∧
            Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
            (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W3.toV2.M_B →
              ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_core (v0VertArcPt p τ) ∉ v6StepDKbB Qv)

end Sub32V3NamedPieces

/-! ## Section 2: Pass-2 Finite Induction Bridge (`S32C_04` + `S32C_06B1` + `V0_03A`) -/

section Pass2FiniteInductionBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Finite-Step Pass-2 Stage-2 Induction Bridge (`sub32_pass2_of_single_branch_steps`)**:
Uses compiled `S32C_04.s32c_finite_stage1_stage2_in_shell`, `V0_03A.v0_vertCorridor_of_disj_bB`, and
`S32C_06B1.s32c_finite_vertCorridor_induction` to reduce `Sub32Piece3_Pass2Stage2Clear` to a single
near Stage-2 branch step (`(l, j, isB)` with `B_s2` meeting the `(11/100) * R` shell)! -/
theorem sub32_pass2_of_single_branch_steps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (p₀ : M) {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_obs : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D)
      (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
          let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
          if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
          then ∅ else B_s2))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hSingleBranch : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
      let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
      (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty →
      ∀ (K_acc : Set M),
        IsClosed K_acc →
        (v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening)) ⊆ K_acc →
        Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc →
        ∀ (f : Euc 2 → M),
          ContinuousOn f parabLens2D →
          (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
          Disjoint (f '' parabLens2D) K_acc →
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) →
          (∀ p ∈ parabLens2D, f p ∈ v6StepDKMB Qv W3.toV2.M_B →
            ∀ τ ∈ Set.Icc (0 : ℝ) 1, f (v0VertArcPt p τ) ∉ v6StepDKbB Qv) →
          ∃ f_next : Euc 2 → M,
            ContinuousOn f_next parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f_next p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            Disjoint (f_next '' parabLens2D) (K_acc ∪ B_s2) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f_next p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
            (∀ p ∈ parabLens2D, f_next p ∈ v6StepDKMB Qv W3.toV2.M_B →
              ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_next (v0VertArcPt p τ) ∉ v6StepDKbB Qv)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
      Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W3.toV2.M_B →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_core (v0VertArcPt p τ) ∉ v6StepDKbB Qv) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let BOf (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool) : Set M :=
    if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
  let isNear (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool) : Prop :=
    (BOf l j isB ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
  let L_fin := (s32c_finite_stage1_stage2_in_shell Qv hLift S1 S2_r1 p₀).toFinset
  let nearFinset : Finset (Σ (l : Qv.Q.S.κ), Fin (S1.T l).stage.toThickened.genus × Bool) :=
    (L_fin.sigma fun l => Finset.univ ×ˢ (Finset.univ : Finset Bool)).filter fun x => isNear x.1 x.2.1 x.2.2
  have hnear_mem : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
      isNear l j isB → (⟨l, (j, isB)⟩ : Σ l, Fin (S1.T l).stage.toThickened.genus × Bool) ∈ nearFinset := by
    intro l j isB hN
    rcases hN with ⟨y, hyB, hySh⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      ⟨y, hyB, hySh⟩⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨y, ?_, ?_⟩
    · cases isB
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hyB⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hyB⟩)
    · change dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R
      linarith [show dist (r p₀) (r y) < (11 / 100 : ℝ) * R from hySh, hRpos]
  let e := nearFinset.equivFin.symm
  let N : ℕ := nearFinset.card
  let Obs : Fin N → Set M := fun k => BOf (e k).1.1 (e k).1.2.1 (e k).1.2.2
  have hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hB_cl : ∀ l j isB, IsClosed (BOf l j isB) := fun l j isB => by
    dsimp only [BOf]; cases isB
    · exact (S2_r1.GA l j).isCompact_bodyCarrier.isClosed
    · exact (S2_r1.GB l j).isCompact_bodyCarrier.isClosed
  have hS1_all_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    (hlf.subset fun l => subset_union_left.trans subset_union_left).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  let K_S2_far : Set M :=
    ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
      if isNear l j isB then ∅ else BOf l j isB
  have hKS2_far_cl : IsClosed K_S2_far := by
    refine (hlf.subset fun l => ?_).isClosed_iUnion fun l => ?_
    · rintro y hy
      rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
      rcases Set.mem_iUnion.mp hj with ⟨isB, hisB⟩
      split_ifs at hisB
      · exact hisB.elim
      · cases isB
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hisB⟩))
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hisB⟩)
    · refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun isB => ?_
      split_ifs; exact isClosed_empty; exact hB_cl l j isB
  let K₀ : Set M := v0Stage4Obs_noCapBdy Qv ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ K_S2_far
  have hK₀_cl : IsClosed K₀ :=
    ((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hS1_all_cl).union hKS2_far_cl
  have hK₀_sub_s1Obs : K₀ ⊆ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
    rintro y ((hO | hS1) | hFar)
    · exact Or.inl (Or.inl hO)
    · exact Or.inl (Or.inr hS1)
    · rcases Set.mem_iUnion.mp hFar with ⟨l, hl⟩
      rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
      rcases Set.mem_iUnion.mp hj with ⟨isB, hisB⟩
      split_ifs at hisB
      · exact hisB.elim
      · right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
        cases isB
        · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hisB⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hisB⟩)
  have hObs_sub_s1Obs : ∀ k : Fin N, Obs k ⊆ s32cStage1Obstacle Qv hLift S1 S2_r1 := fun k y hy => by
    right; refine Set.mem_iUnion.mpr ⟨(e k).1.1, ?_⟩
    dsimp only [Obs, BOf] at hy
    cases h : (e k).1.2.2
    · rw [h] at hy; exact Or.inl (Set.mem_iUnion.mpr ⟨(e k).1.2.1, hy⟩)
    · rw [h] at hy; exact Or.inr (Set.mem_iUnion.mpr ⟨(e k).1.2.1, hy⟩)
  have hStepD_cl := v6attack_stepD_obs_and_lf_4d Qv hLift S1 S2_r1 W3.toV2.M_B
    W3.toV2.validMB.hCollar W3.toV2.validMB.hSmall (extra05_topCap S2_r1) W3.toV2.hTop_small
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := hStepD_cl.2.2.2.1
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) := hStepD_cl.2.2.2.2.1
  have hf₁_disj_K₀ : Disjoint (f₁ '' parabLens2D) K₀ :=
    hf₁_disj.mono_right fun y hy => by
      rcases hy with (hO | hS1) | hF
      · exact Or.inl (Or.inl (Or.inl hO))
      · exact Or.inl (Or.inr hS1)
      · exact Or.inr hF
  have hf₁_disj_bB : Disjoint (f₁ '' parabLens2D) (v6StepDKbB Qv) :=
    hf₁_disj.mono_right fun y hy => Or.inl (Or.inl (Or.inr hy))
  have hf₁_vert : ∀ p ∈ parabLens2D, f₁ p ∈ v6StepDKMB Qv W3.toV2.M_B →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, f₁ (v0VertArcPt p τ) ∉ v6StepDKbB Qv :=
    v0_vertCorridor_of_disj_bB hf₁_disj_bB
  obtain ⟨f_core, hfc_cont, hfc_bdry, hfc_disj, hfc_shell, hfc_vert⟩ :=
    s32c_finite_vertCorridor_induction P.continuous_r (η_r2W := extra05_r2WhitRadius η_fill)
      (c := 9 / 20) (L := 1 / 12) (by norm_num) (by norm_num) (by norm_num)
      (v6attack_chain3_lipschitz_twelfth (extra05_topCapRadius η_fill))
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (fun y hy => (hΦ_shell y hy).trans (by linarith))
      hK₀_cl (hΦ_disj_obs.mono_right (hK₀_sub_s1Obs.trans subset_union_right))
      Obs (fun k => hB_cl _ _ _) (fun k => hΦ_disj_obs.mono_right ((hObs_sub_s1Obs k).trans subset_union_right))
      hKbB_cl hKMB_cl hf₁_cont hf₁_bdry hf₁_disj_K₀
      (fun p hp => (hf₁_shell p hp).trans (by linarith))
      hf₁_vert
      (fun k K_acc hKacc_cl hK₀_sub hΦ_acc f hf_c hf_b hf_d hf_sh hf_v =>
        hSingleBranch (e k).1.1 (e k).1.2.1 (e k).1.2.2
          (Finset.mem_filter.mp (e k).2).2
          K_acc hKacc_cl (subset_union_left.trans hK₀_sub) hΦ_acc f hf_c hf_b hf_d hf_sh hf_v)
  refine ⟨f_core, hfc_cont, hfc_bdry, hfc_shell, ?_, hfc_vert⟩
  refine hfc_disj.mono_right ?_
  rintro y ((hO | hS1) | hS2)
  · exact Or.inl (Or.inl (Or.inl hO))
  · exact Or.inl (Or.inl (Or.inr hS1))
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hGA | hGB⟩
    · rcases Set.mem_iUnion.mp hGA with ⟨j, hj⟩
      by_cases hN : isNear l j false
      · right
        let k : Fin N := nearFinset.equivFin ⟨⟨l, (j, false)⟩, hnear_mem l j false hN⟩
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hek : (e k).1 = ⟨l, (j, false)⟩ := congrArg Subtype.val (nearFinset.equivFin.symm_apply_apply _)
        change y ∈ BOf (e k).1.1 (e k).1.2.1 (e k).1.2.2
        rw [hek]; exact hj
      · left; right
        refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨false, ?_⟩⟩⟩
        simpa [BOf, hN] using hj
    · rcases Set.mem_iUnion.mp hGB with ⟨j, hj⟩
      by_cases hN : isNear l j true
      · right
        let k : Fin N := nearFinset.equivFin ⟨⟨l, (j, true)⟩, hnear_mem l j true hN⟩
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hek : (e k).1 = ⟨l, (j, true)⟩ := congrArg Subtype.val (nearFinset.equivFin.symm_apply_apply _)
        change y ∈ BOf (e k).1.1 (e k).1.2.1 (e k).1.2.2
        rw [hek]; exact hj
      · left; right
        refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨true, ?_⟩⟩⟩
        simpa [BOf, hN] using hj

end Pass2FiniteInductionBridge

/-! ## Section 3: Master Assembly Theorems `sub32V3_of_pieces` & `sub3V3_of_pieces` (`k = 3`) -/

section MasterAssembly

/-- **Master `Sub3.2` V3 Assembly Theorem (`sub32V3_of_pieces`, `k = 3`)**:
Executes ALL compiled global stages (`Sub32V2_01B2` + `Sub32V2_01B3` + `S32C_01` + `S31C_02D`)
end-to-end inside the proof body, reducing literal `V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred`
to the 3 explicit named hypotheses `(P₁, P₂, P₃)`. -/
theorem sub32V3_of_pieces
    (hP1 : Sub32Piece1_OwnBaseProbeClear)
    (hP2 : Sub32Piece2_Pass1Stage1Clear)
    (hP3 : Sub32Piece3_Pass2Stage2Clear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind hExt S2_r1 W3 S' hCapClear
  let W := W3.toV2
  have hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall :=
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  -- Stage 0A: Global top-cap cleanup (`Sub32V2_01B2`).
  obtain ⟨S0⟩ := sub32_stage0_clean_topCap_family Qv hLift S1 S2_r1 W
  -- Stage 0B: Global paired hits, pairwise-disjoint collars, and raw Whitney discs (`Sub32V2_01B3`).
  obtain ⟨R0⟩ := sub32_stage0_build_raw_whitney Qv hLift S1 S2_r1 W S0
  -- Stage 1 probe (`P₁`).
  obtain ⟨ownProbe, hS1_own⟩ := hP1 η_fill Qv hLift S1 hExt
  -- Per-disc Step C (`P₂` Pass 1 + `P₃` Pass 2).
  have hPerDisc : ∀ i : Sub32PairIdx S0,
      let p₀ : M := (W.M_B (R0.capBIdx i)).disc.core (R0.vPos i)
      ∃ f_core : Euc 2 → M,
        ContinuousOn f_core parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_core p = R0.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
        Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
        (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W.M_B →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv) := by
    intro i
    let p₀ : M := (W.M_B (R0.capBIdx i)).disc.core (R0.vPos i)
    have hΦ_disj : Disjoint (R0.Φ_col i '' Metric.thickening (R0.ρ_c i) parabLensBdry4D)
        (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) :=
      Disjoint.union_right (R0.hCol_clear_v0Obs i)
        ((R0.hCol_clear_fullObs i).mono_right subset_union_left)
    have hmem4 : ∀ {p : Euc 2}, p ∈ parabLens2D →
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLens4D :=
      fun {p} hp => ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩
    have hf₀_cont : ContinuousOn (R0.W_raw i).wCore parabLens2D :=
      (R0.W_raw i).contMDiffOn_Ψ.continuousOn.comp
        (by
          have hmap : Continuous (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) :=
            (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun j => by
              fin_cases j
              · exact continuous_const
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              · exact continuous_const)
          exact hmap.continuousOn)
        (fun p hp => Metric.self_subset_thickening (R0.W_raw i).hrW_pos parabLens4D (hmem4 hp))
    have hf₀_bdry : ∀ p ∈ parabLensBdry2D,
        (R0.W_raw i).wCore p = R0.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p hp => by
      unfold FramedWhitneyDiscOnCollar4D.wCore
      rcases hp.2 with hlo | hhi
      · have h1 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
            parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
          ext j; fin_cases j <;> simp [parabSheetF, hlo]
        rw [h1]
        exact (R0.W_raw i).eq_parabSheetF (p 0) 0 (by linarith [hp.1, (R0.W_raw i).hrtop_pos])
          (by simpa using div_pos (R0.W_raw i).hrtop_pos (by norm_num : (0 : ℝ) < 2))
      · have h1 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
            parabSheetG (WithLp.toLp 2 ![0, p 0]) := by
          ext j; fin_cases j <;> simp [parabSheetG, hhi]
        rw [h1]
        exact (R0.W_raw i).eq_parabSheetG 0 (p 0) (by linarith [hp.1, (R0.W_raw i).hrtop_pos])
          (by simpa using div_pos (R0.W_raw i).hrtop_pos (by norm_num : (0 : ℝ) < 2))
    have hf₀_disj_v0 : Disjoint ((R0.W_raw i).wCore '' parabLens2D) (v0Stage4Obs Qv) :=
      (R0.W_raw i).disj_K.mono_left fun _ ⟨p, hp, hEq⟩ =>
        hEq ▸ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (R0.W_raw i).hrW_pos parabLens4D (hmem4 hp), rfl⟩
    have hf₀_disj : Disjoint ((R0.W_raw i).wCore '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv) :=
      hf₀_disj_v0.mono_right (Set.union_subset (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv) fun y hy => by
        rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
    have hf₀_shell : ∀ p ∈ parabLens2D,
        dist (r p₀) (r ((R0.W_raw i).wCore p)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) :=
      fun p hp => R0.hRaw_shell i _ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening (R0.W_raw i).hrW_pos parabLens4D (hmem4 hp), rfl⟩
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_sh⟩ :=
      hP2 η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W S' hCapClear
        p₀ (R0.hρc0 i) (R0.hρc1 i) (R0.hΦ_sm i) (R0.hΦ_inj i) (R0.hΦ_bij i)
        hΦ_disj (R0.hCol_shell i) hf₀_cont hf₀_bdry hf₀_disj hf₀_shell
    obtain ⟨f_core, hfc_c, hfc_b, hfc_sh, hfc_d, hfc_v⟩ :=
      hP3 η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear
        p₀ (R0.hρc0 i) (R0.hρc1 i) (R0.hΦ_sm i) (R0.hΦ_inj i) (R0.hΦ_bij i)
        hΦ_disj (R0.hCol_shell i)
        (R0.capBIdx i) (R0.φ_F i) (R0.hφF_cd i) (R0.hφF_inv i) (R0.hδs0 i) (R0.hδs_lt i)
        (R0.hφF_ball i) (R0.hΦ_sheetF i) (R0.hF_strip_clean i) (R0.hG_arc_off_B i)
        (R0.hCol_clear_foreignMB i)
        hf₁_c hf₁_b hf₁_d hf₁_sh
    exact ⟨f_core, hfc_c, hfc_b, hfc_sh, hfc_d, hfc_v⟩
  choose f_core hf_cont hf_bdry hf_shell hf_disj_s1Obs hf_vert using hPerDisc
  -- Step D (`S31C_02D_StepDFinWhitney4D`): assemble `S31CSub32StepCHandoffFinWhitney` and invoke `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff`!
  let H : S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2_r1 :=
    { M_B0 := W.M_B
      hMB0_collar := W.validMB.hCollar
      hMB0_small := W.validMB.hSmall
      hMB0_outerCollar := W.validMB.hOuterCollarCore
      hMB0_whitney := W.validMB.hWhitneyCore
      hMB0_tor := W.hTor_clear_exact
      hMB0_s2Body := W.hS2Body_clear_exact
      hMB0_finDP := W.hMB_finDP
      hMB0_finCross := W.hMB_finCross
      topCap0 := S0.topCap0
      hTop0_finDP := S0.hTop0_finDP
      hTop0_finCross := S0.hTop0_finCross
      hTop0_small := S0.hTop0_small
      hTop0_ownBranch := S0.hTop0_ownBranch
      hTop0_otherOwn := S0.hTop0_otherOwn
      hTop0_foreignBody := S0.hTop0_foreignBody
      hTop0_ownCollar := S0.hTop0_ownCollar
      hTop0_foreignCollar := S0.hTop0_foreignCollar
      hTop0_clear_neckSlab := S0.hTop0_clear_neckSlab
      hBT_finCross := fun k t => (S0.hTop0_pair k t).finite
      Idx := Sub32PairIdx S0
      topIdx := R0.topIdx
      capBIdx := R0.capBIdx
      uPos := R0.uPos
      uNeg := R0.uNeg
      vPos := R0.vPos
      vNeg := R0.vNeg
      hHitPos := R0.hMeetPos
      hHitNeg := R0.hMeetNeg
      hOppSign := fun i => by rw [R0.hSignPos i, R0.hSignNeg i]; norm_num
      hCoverHits := fun k t u v hEq => by
        obtain ⟨i, hk, ht, hcase⟩ := R0.hCoverHits k t u v hEq
        exact ⟨i, ht, hk, hcase⟩
      ρ_c := R0.ρ_c
      hρc0 := R0.hρc0
      hρc1 := R0.hρc1
      Φ_col := R0.Φ_col
      hΦ_sm := R0.hΦ_sm
      hΦ_inj := R0.hΦ_inj
      hΦ_bij := R0.hΦ_bij
      φ_F := R0.φ_F
      φ_G := R0.φ_G
      hφF_cd := R0.hφF_cd
      hφF_inv := R0.hφF_inv
      hφG_cd := R0.hφG_cd
      hφG_inv := R0.hφG_inv
      δ_strip := R0.δ_strip
      hδs0 := R0.hδs0
      hδs_lt := R0.hδs_lt
      hφF_pts := R0.hφF_pts
      hφG_pts := R0.hφG_pts
      hφF_ball := R0.hφF_ball
      hφG_ball := R0.hφG_ball
      hΦ_sheetF := R0.hΦ_sheetF
      hΦ_sheetG := R0.hΦ_sheetG
      hF_strip_clean := fun i k v s t hs ht hEq =>
        R0.hF_strip_clean i k v.1 v.2 s t hs ht
          ((v6attack_discCoreMap4D_eq_core (W.M_B k) v).trans hEq)
      hG_strip_clean_all := fun i t' u t s hs ht hEq =>
        R0.hG_strip_clean i t' u.1 u.2 t s hs ht
          ((v6attack_discCoreMap4D_eq_core (S0.topCap0 t') u).trans hEq)
      hCol_bdry_pw := R0.hCol_bdry_pw
      hCol_disj_whitney := fun i l =>
        (R0.hCol_clear_fullObs i).mono
          (Set.image_mono (Metric.self_subset_thickening (R0.hρc0 i) parabLensBdry4D))
          (fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      p₀ := fun i => (W.M_B (R0.capBIdx i)).disc.core (R0.vPos i)
      f_core := f_core
      hf_cont := hf_cont
      hf_bdry := hf_bdry
      hf_shell := hf_shell
      hf_disj_obs := fun i => (hf_disj_s1Obs i).mono_right (subset_union_left.trans subset_union_left)
      hf_disj_stage1 := fun i l =>
        (hf_disj_s1Obs i).mono_right fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      hf_disj_s2Body := fun i l j =>
        (hf_disj_s1Obs i).mono_right fun y hy => by
          right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
          rcases hy with hA | hB
          · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hA⟩)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)
      hf_disj_collar := fun i l =>
        (hf_disj_s1Obs i).mono_right (s32c_outerCollar_subset_stage1Obstacle Qv hLift S1 S2_r1 l)
      hf_vert_corridor := hf_vert }
  exact s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff H

/-- **Master `F3-Sub3` V3 Assembly Theorem (`sub3V3_of_pieces`, `k = 3`)**:
Wires `sub32V3_of_pieces` directly through `V0_03B.v0_sub3V3_extraFull_of_finWhitneySub32V3`
(`V0_02B` cap-bdy-clear `S'` + `BdyV2_02` `Sub3.3` + `V0_01B` `Sub3.4`) into literal
`V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`! -/
theorem sub3V3_of_pieces
    (hP1 : Sub32Piece1_OwnBaseProbeClear)
    (hP2 : Sub32Piece2_Pass1Stage1Clear)
    (hP3 : Sub32Piece3_Pass2Stage2Clear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub3V3_extraFull_of_finWhitneySub32V3 (sub32V3_of_pieces hP1 hP2 hP3)

end MasterAssembly

#print axioms sub32_pass2_of_single_branch_steps
#print axioms sub32V3_of_pieces
#print axioms sub3V3_of_pieces

end Poincare4DModern.Core
