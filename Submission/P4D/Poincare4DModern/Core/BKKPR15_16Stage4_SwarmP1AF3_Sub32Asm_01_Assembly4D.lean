import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02A_StageBCollarAndRawFill4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02D_StepDFinWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 Dedicated Closer — Module 01: Top-Down Assembly Theorem (`k = 4`, `k_own = 3`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_01_Assembly4D`)

Implements Claude Lead Msg 19 §2 + Msg 20 §2.2/§2.4–§2.5 (**ASSEMBLY-THEOREM-FIRST**):
immediately plugs in ALL already-compiled global modules end-to-end inside the proof body with
**ZERO `sorry`**, reducing literal `V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred` AND
literal `V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` to
explicit, cleanly named `Prop` pieces:

### Already-Compiled Modules Executed End-to-End Inside the Proof Body:
1. **Stage 0 + Step B (`Sub32V2_01B2` + `S31C_02A`)**:
   `s31c_stage0_and_stageB_of_witness Qv hLift S1 S2_r1 W3.toV2` produces clean top caps `C0.topCap0`,
   paired hits, pairwise-disjoint clean 4D collars `(B.ρ_c, B.Φ_col)`, global clean strip homeos
   `(B.φ_F, B.φ_G)`, collar clearance `B.hCol_disj_fullObs` (`⇒ hCol_disj_whitney`), and raw
   continuous `(1/10) * R`-shell fills `B.f_raw` avoiding `v0Stage4Obs Qv ⊇ v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`.
2. **Stage-1/Outer-Collar Inclusion (`S32C_01`)**:
   `s32c_outerCollar_subset_stage1Obstacle` discharges `hf_disj_collar` automatically from
   `Disjoint (f_core i '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1)`.
3. **Step D (`S31C_02D` + `03D2D2` + `03D2C1`)**:
   `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff` builds literal
   `Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)`.
4. **Sub3.1 + Sub3.3 + Sub3.4 (`V0_03B` + `V0_02B` + `BdyV2_02` + `V0_01B`)**:
   `v0_sub3V3_extraFull_of_finWhitneySub32V3` closes literal
   `V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`!

### Exact Remaining Named Pieces (`k = 4`; or `k = 3` under `V0_03C2` `ownProbe`-explicit `Sub3.2`/`F3-Sub3`):
- `P₁ : Sub32AsmP1_OwnBaseProbeClear` — Obstruction-14 `S2BOwnBaseProbe` retained-base clearance
  (not needed by `sub32V3_withOwnProbe_of_pieces` / `f3_sub3_v3_withOwnProbe_of_pieces`, matching
  `V0_03C2.V0Stage1ClearV3`!).
- `P₂ : Sub32AsmP2_Pass1Stage1Clear` — Pass 1 (`f_raw → f₁` in `< (1/4) * R`, 100% `v6StepDKbB`-free,
  exact signature of `R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`).
- `P₃ : Sub32AsmP3_Pass2AGAClear` — Pass 2A (`f₁ → f₂` in `< (9/20) * R`, STILL 100% `v6StepDKbB`-free,
  clearing ALL near Stage-2 `GA` branches via `BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB`).
- `P₄ : Sub32AsmP4_Pass2BGBOnePassClear` — Pass 2B (`f₂ → f_core` in `< (9/20) * R`, ONE-PASS
  simultaneous clearing of ALL remaining near Stage-2 `GB` branches using `BdyV2_06A` + `V0_03A`
  vertical-corridor square caps + `S32C_06B1` finite interior `M_B` hits, with `hΦ_sheetF`,
  `hF_strip_clean`, `hG_arc_off_B` supplied directly from `B : S31CStageBRawCollars`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

namespace Sub32Asm

/-! ## Section 1: Explicit Named Piece Predicates (`P₁`, `P₂`, `P₃`, `P₄`) -/

section NamedPieces

/-- **Named Piece `P₁` (`Sub32AsmP1_OwnBaseProbeClear`)**:
Obstruction-14 own-base probe clearance for `S1`: supplies `ownProbe : S2BOwnBaseProbe Qv hLift`
whose closed probe `Z_own_probe` is disjoint from every Stage-1 retained base
`S1.B.swarmRetainedBase S1.ρ m`. (Already built unconditionally in `V0_03C2.V0Stage1ClearV3`, and
eliminated completely in `sub32V3_withOwnProbe_of_pieces`!) -/
def Sub32AsmP1_OwnBaseProbeClear : Prop :=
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

/-- **Named Piece `P₂` (`Sub32AsmP2_Pass1Stage1Clear`)**:
Per-disc Pass-1 Stage-1 clearance (`f₀ → f₁`, 100% `v6StepDKbB`-free, exact signature of
`R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`): clears ALL Stage-1 thickenings `(S1.T l)` and all
far Stage-2 bodies `K_S2_far` (missing the `(11/100) * R` shell) inside `< (1/4) * R`. -/
def Sub32AsmP2_Pass1Stage1Clear : Prop :=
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

/-- **Named Piece `P₃` (`Sub32AsmP3_Pass2AGAClear`)**:
Per-disc Pass-2A `GA` clearance (`f₁ → f₂`, STILL 100% `v6StepDKbB`-free, matching
`BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB`): clears ALL near Stage-2 `GA l j` branches
inside `< (9/20) * R` while preserving `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ ⋃ l, S1.T l ∪
K_S2_far`, yielding `f₂` avoiding ALL `GA l j` (near + far) AND all far `GB l j` (`K_GB_far`),
and STILL 100% disjoint from `v6StepDKbB Qv`! -/
def Sub32AsmP3_Pass2AGAClear : Prop :=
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
        let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
        let K_S2_far : Set M :=
          ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
            let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
            if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2
        let K_GB_far : Set M :=
          ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
            if ((S2_r1.GB l j).bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
            then ∅ else (S2_r1.GB l j).bodyCarrier
        ∀ {f₁ : Euc 2 → M},
          ContinuousOn f₁ parabLens2D →
          (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
          Disjoint (f₁ '' parabLens2D)
            (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
              (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ K_S2_far) →
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * R) →
          ∃ f₂ : Euc 2 → M,
            ContinuousOn f₂ parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            Disjoint (f₂ '' parabLens2D)
              (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
                (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier) ∪
                K_GB_far) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < (9 / 20 : ℝ) * R)

/-- **Named Piece `P₄` (`Sub32AsmP4_Pass2BGBOnePassClear`)**:
Per-disc Pass-2B ONE-PASS simultaneous `GB` clearance (`f₂ → f_core`): starting from `f₂` which is
STILL 100% `v6StepDKbB Qv`-free and already clears all of `v0Stage4Obs_noCapBdy Qv ∪ (⋃ l, S1.T l) ∪
(⋃ l j, GA l j) ∪ K_GB_far` inside `< (9/20) * R`, clears ALL remaining near Stage-2 `GB l j`
branches in ONE simultaneous pass (via `03D1B` + `R2B_05A` `distinct_x` shear + pairwise-disjoint
open-body radial pushouts + `BdyV2_06A` & `V0_03A` vertical-corridor square caps), using the clean
collar-vs-`M_B` strip data `(capBIdx, φ_F, δ_strip, hΦ_sheetF, hF_strip_clean, hG_arc_off_B)` from
Step B (`S31C_02A`) to certify finite interior `M_B` hits and literal `03D2D` `hf_vert_corridor`! -/
def Sub32AsmP4_Pass2BGBOnePassClear : Prop :=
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
        ∀ (p₀ : M) (capBIdx : Qv.Q.S.κ) {ρ_c : ℝ}, 0 < ρ_c → ρ_c < 1 / 4 →
        ∀ {Φ_col : Euc4 → M},
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
          (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
            Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
          Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
            (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) →
          (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
            dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) →
        ∀ (φ_F : Euc 2 ≃ₜ Euc 2), ContDiff ℝ ∞ φ_F → ContDiff ℝ ∞ φ_F.symm →
        ∀ {δ_strip : ℝ}, 0 < δ_strip → δ_strip < ρ_c / 4 →
          (φ_F '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip ∧ |p 1| ≤ δ_strip} ⊆ Metric.ball (0 : Euc 2) (1 / 2)) →
          (∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
            Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
              discCoreMap4D (W3.toV2.M_B capBIdx).disc (φ_F (WithLp.toLp 2 ![s, t]))) →
          (∀ k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
            (W3.toV2.M_B k).disc.core v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
              k = capBIdx ∧ v.1 = φ_F (WithLp.toLp 2 ![s, t])) →
          (∀ k (v : ClosedD2), ∀ s : ℝ, |s| < 1 →
            (W3.toV2.M_B k).disc.core v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) →
        let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
        let K_GB_far : Set M :=
          ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
            if ((S2_r1.GB l j).bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
            then ∅ else (S2_r1.GB l j).bodyCarrier
        ∀ {f₂ : Euc 2 → M},
          ContinuousOn f₂ parabLens2D →
          (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
          Disjoint (f₂ '' parabLens2D)
            (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
              (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
              (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier) ∪
              K_GB_far) →
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < (9 / 20 : ℝ) * R) →
          ∃ f_core : Euc 2 → M,
            ContinuousOn f_core parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * R) ∧
            Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
            (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W3.toV2.M_B →
              ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv)

end NamedPieces

/-! ## Section 2: `ownProbe`-Explicit V3 Sub3.2 & F3-Sub3 Interfaces (`k = 3`, Zero `P₁`!) -/

section WithOwnProbeInterfaces

/-- **`ownProbe`-Explicit `Sub3.2` (`Sub32AsmV3Sub32WithOwnProbe`)**:
Identical to `V0BdyV2Sub32FinWhitneyV3 Extra` except additionally taking the Obstruction-14
`ownProbe : S2BOwnBaseProbe Qv hLift` with `∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m)
ownProbe.Z_own_probe` (which `V0_03C2.V0Stage1ClearV3` unconditionally provides!). -/
def Sub32AsmV3Sub32WithOwnProbe (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      (∃ ownProbe : S2BOwnBaseProbe Qv hLift,
        ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- **`ownProbe`-Explicit `F3-Sub3` (`Sub32AsmV3Sub3WithOwnProbe`)**:
Identical to `V0Sub3_Round2ExactCoreUpdateExt Extra Inv2` except additionally taking the
`V0_03C2.V0Stage1ClearV3` own-base probe witness. -/
def Sub32AsmV3Sub3WithOwnProbe
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      (∃ ownProbe : S2BOwnBaseProbe Qv hLift,
        ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
          (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
          S2_r1)

/-- Wires `Sub32AsmV3Sub32WithOwnProbe` through `V0_02B` (`capBdyClear` `S'`) + `BdyV2_02` (`Sub3.3`)
+ `V0_01B` (`Sub3.4`) into `Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`! -/
theorem f3_sub3_v3_withOwnProbe_of_finWhitneySub32
    (h32 : Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred) :
    Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind hExt hOwn S2_r1 hInv3
  obtain ⟨W3⟩ := hInv3
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
    η_fill Qv hLift hFull S1 hTorNS S2_r1 W3.toV2
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hFull S1 hTorNS hKind hExt hOwn S2_r1 W3 S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).2⟩) sep

end WithOwnProbeInterfaces

/-! ## Section 3: Top-Down Master Assembly Theorems (`Sub3.2` & `F3-Sub3`) -/

section MasterAssembly

/-- **Core Top-Down Assembly Engine (`sub32V3_withOwnProbe_of_pieces`, `k = 3`, ZERO `P₁`!)**:
Executes ALL compiled global stages (`Sub32V2_01B2` + `S31C_02A` + `S32C_01` + `S31C_02D`)
end-to-end inside the proof body, reducing `Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`
to strictly `(P₂, P₃, P₄)`! -/
theorem sub32V3_withOwnProbe_of_pieces
    (hP2 : Sub32AsmP2_Pass1Stage1Clear)
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind hExt hOwn S2_r1 W3 S' hCapClear
  let W := W3.toV2
  have hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall :=
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  obtain ⟨ownProbe, hS1_own⟩ := hOwn
  -- Stage 0 + Step B (`Sub32V2_01B2` + `S31C_02A`): clean top caps, paired hits, pairwise-disjoint
  -- clean 4D collars, global clean strip homeos, and raw `(1/10) * R`-shell fills `B.f_raw`.
  obtain ⟨C0, ⟨B⟩⟩ := s31c_stage0_and_stageB_of_witness Qv hLift S1 S2_r1 W
  -- Per-disc Step C: Pass 1 (`hP2`) → Pass 2A `GA` (`hP3`) → Pass 2B `GB` one-pass (`hP4`).
  have hPerDisc : ∀ i : B.Idx,
      let p₀ : M := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
      ∃ f_core : Euc 2 → M,
        ContinuousOn f_core parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_core p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
        Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
        (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W.M_B →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv) := by
    intro i
    let p₀ : M := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
    have hΦ_disj : Disjoint (B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D)
        (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) :=
      Disjoint.union_right (B.hCol_disj_v0Obs i) (B.hCol_disj_stage1Obs i)
    have hf₀_disj : Disjoint (B.f_raw i '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv) :=
      (B.hf_raw_disj_v0Obs i).mono_right
        (Set.union_subset (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv) fun y hy => by
          rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
    -- Pass 1 (`P₂`): clear all Stage-1 `S1.T l` + `K_S2_far` inside `< (1/4) * R`, 100% `b_B`-free.
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_sh⟩ :=
      hP2 η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W S' hCapClear
        p₀ (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
        hΦ_disj (B.hCol_shell i) (B.hf_raw_cont i) (B.hf_raw_bdry i) hf₀_disj (B.hf_raw_shell i)
    -- Pass 2A (`P₃`): clear all near Stage-2 `GA l j` inside `< (9/20) * R`, STILL 100% `b_B`-free.
    obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_sh⟩ :=
      hP3 η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear
        p₀ (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
        hΦ_disj (B.hCol_shell i) hf₁_c hf₁_b hf₁_d hf₁_sh
    -- Pass 2B (`P₄`): ONE-PASS simultaneous clearing of all near Stage-2 `GB l j` with `hf_vert_corridor`.
    exact hP4 η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear
      p₀ (B.capBIdx i) (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
      hΦ_disj (B.hCol_shell i)
      (B.φ_F i) (B.hφF_cd i) (B.hφF_inv i) (B.hδs0 i) (B.hδs_lt i) (B.hφF_ball i)
      (B.hΦ_sheetF i) (B.hF_strip_clean i) (B.hG_arc_off_B i)
      hf₂_c hf₂_b hf₂_d hf₂_sh
  choose f_core hf_cont hf_bdry hf_shell hf_disj_s1Obs hf_vert using hPerDisc
  -- Step D (`S31C_02D_StepDFinWhitney4D`): assemble `S31CSub32StepCHandoffFinWhitney` and invoke
  -- `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff`!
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
      topCap0 := C0.topCap0
      hTop0_finDP := C0.hTop0_finDP
      hTop0_finCross := C0.hTop0_finCross
      hTop0_small := C0.hTop0_small
      hTop0_ownBranch := C0.hTop0_ownBranch
      hTop0_otherOwn := C0.hTop0_otherOwn
      hTop0_foreignBody := C0.hTop0_foreignBody
      hTop0_ownCollar := C0.hTop0_ownCollar
      hTop0_foreignCollar := C0.hTop0_foreignCollar
      hTop0_clear_neckSlab := C0.hTop0_clear_neckSlab
      hBT_finCross := fun k t => (C0.hTop0_pair k t).finite
      Idx := B.Idx
      topIdx := B.topIdx
      capBIdx := B.capBIdx
      uPos := B.uPos
      uNeg := B.uNeg
      vPos := B.vPos
      vNeg := B.vNeg
      hHitPos := B.hHitPos
      hHitNeg := B.hHitNeg
      hOppSign := B.hOppSign
      hCoverHits := B.hCoverHits
      ρ_c := B.ρ_c
      hρc0 := B.hρc0
      hρc1 := B.hρc1
      Φ_col := B.Φ_col
      hΦ_sm := B.hΦ_sm
      hΦ_inj := B.hΦ_inj
      hΦ_bij := B.hΦ_bij
      φ_F := B.φ_F
      φ_G := B.φ_G
      hφF_cd := B.hφF_cd
      hφF_inv := B.hφF_inv
      hφG_cd := B.hφG_cd
      hφG_inv := B.hφG_inv
      δ_strip := B.δ_strip
      hδs0 := B.hδs0
      hδs_lt := B.hδs_lt
      hφF_pts := B.hφF_pts
      hφG_pts := B.hφG_pts
      hφF_ball := B.hφF_ball
      hφG_ball := B.hφG_ball
      hΦ_sheetF := B.hΦ_sheetF
      hΦ_sheetG := B.hΦ_sheetG
      hF_strip_clean := B.hF_strip_clean
      hG_strip_clean_all := B.hG_strip_clean_global
      hCol_bdry_pw := B.hCol_bdry_pw
      hCol_disj_whitney := fun i l =>
        (B.hCol_disj_fullObs i).mono
          (Set.image_mono (Metric.self_subset_thickening (B.hρc0 i) parabLensBdry4D))
          (fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      p₀ := fun i => (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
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

/-- **`ownProbe`-Explicit `F3-Sub3` Assembly Corollary (`f3_sub3_v3_withOwnProbe_of_pieces`, `k = 3`)**:
Closes `Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` from strictly
`(P₂, P₃, P₄)` with ZERO `P₁`! -/
theorem f3_sub3_v3_withOwnProbe_of_pieces
    (hP2 : Sub32AsmP2_Pass1Stage1Clear)
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_withOwnProbe_of_finWhitneySub32 (sub32V3_withOwnProbe_of_pieces hP2 hP3 hP4)

/-- **Top-Down Master `Sub3.2` V3 Assembly Theorem (`sub32V3_of_pieces`, `k = 4`)**:
Closes literal `V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred` from `(P₁, P₂, P₃, P₄)`! -/
theorem sub32V3_of_pieces
    (hP1 : Sub32AsmP1_OwnBaseProbeClear)
    (hP2 : Sub32AsmP2_Pass1Stage1Clear)
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull S1 hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    sub32V3_withOwnProbe_of_pieces hP2 hP3 hP4
      η_fill Qv hLift hFull S1 hTorNS hKind hExt (hP1 η_fill Qv hLift S1 hExt)
      S2_r1 W3 S' hCapClear

/-- **Top-Down Master `F3-Sub3` V3 Assembly Corollary (`f3_sub3_v3_of_pieces`, `k = 4`)**:
Closes literal `V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`
via `V0_03B.v0_sub3V3_extraFull_of_finWhitneySub32V3`! -/
theorem f3_sub3_v3_of_pieces
    (hP1 : Sub32AsmP1_OwnBaseProbeClear)
    (hP2 : Sub32AsmP2_Pass1Stage1Clear)
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub3V3_extraFull_of_finWhitneySub32V3 (sub32V3_of_pieces hP1 hP2 hP3 hP4)

end MasterAssembly

#print axioms f3_sub3_v3_withOwnProbe_of_finWhitneySub32
#print axioms sub32V3_withOwnProbe_of_pieces
#print axioms f3_sub3_v3_withOwnProbe_of_pieces
#print axioms sub32V3_of_pieces
#print axioms f3_sub3_v3_of_pieces

end Sub32Asm

end Poincare4DModern.Core
