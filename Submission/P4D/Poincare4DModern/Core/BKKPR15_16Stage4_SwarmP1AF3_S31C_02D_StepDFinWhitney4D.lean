import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2D2_SingleStepFinWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2C1_StepDPostLoopHelpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_02_Sub33FinWhitney4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 `Sub3.2` Step D (`FinWhitney`) — Obstruction-12-Free Master Step C → `BdyV2Round2TubedWhitneyFamily` Package
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_02D_StepDFinWhitney4D`)

Obstruction-12-free upgrade of `03D2C_Sub32StepDPackage4D`: defines the minimal Step C → Step D
handoff **`S31CSub32StepCHandoffFinWhitney`** (identical to `V6Sub32StepCHandoff` EXCEPT dropping
global `hf_disj_whitney` and requiring only trivial collar boundary clearance
`hCol_disj_whitney : ∀ i l, Disjoint (Φ_col i '' parabLensBdry4D) (Set.range (Qv.Q.S.whitney l).core)`,
with ZERO extra `topCap0` hypotheses!) and proves:

1. **`s31c_sub32_bdyV2Round2TubedWhitneyFamilyGen_of_stepC_handoff`** &
   **`s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff`**:
   `S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2_r1 → Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)`.
2. **`s31c_sub3_extraCore_of_stepC_finWhitney_handoff`** &
   **`s31c_sub3_extraFull_of_stepC_finWhitney_handoff`**:
   wires directly into `BdyV2_02_Sub33FinWhitney4D.bdyV2_sub3_extraCore_of_finWhitneySub32` /
   `bdyV2_sub3_extraFull_of_finWhitneySub32` to close literal `P1AStage4Sub3_Round2ExactCoreUpdate`.

Pipeline:
1. Pre-shrinks each collar radius `ρ_Q i ∈ (0, H.ρ_c i)` and strip width `δ_Q i := min (H.δ_strip i) (ρ_Q i / 8)`
   so compact `H.Φ_col i '' Metric.cthickening (ρ_Q i) parabLensBdry4D` avoids ALL Stage-0 Whitney cores
   `Qv.Q.S.whitney l` (from `hCol_disj_whitney` + `Qv.Q.S.whitney_lf`).
2. Runs a sequential `Nat.rec` pass over `e : Idx → ℕ` calling `v6attack_single_step_finWhitney_4d`
   (`03D2D2`) against `s31cStepDNoWhitneyObs` (closed obstacle WITHOUT `Qv.Q.S.whitney l`), tracking
   `hFin_whit : ∀ i hi l, {p ∈ parabLens2D | (W' i hi).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite`
   and feeding previous `W_prev ∩ Q_surf` hits into `P_bad`!
3. Post-loop calls `v6attack_stepD_postloop_compress_and_shrink_4d` (`03D2C1`) and assembles literal
   `BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section StepDFinWhitneyPackage

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Closed obstacle avoided globally by every Obstruction-12-free Round-2 Whitney disc
(identical to `v6StepDFullObs` EXCEPT dropping `⋃ l, Set.range (Qv.Q.S.whitney l).core`, which
contains the deleted puncture interiors `D_punct°` crossed transversely in finitely many points!). -/
def s31cStepDNoWhitneyObs
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Set M :=
  v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ,
      (S1.T l).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪
      (⋃ j, (S2_r1.GB l j).bodyCarrier)) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)

/-- **Obstruction-12-Free Step C → Step D Handoff (`S31CSub32StepCHandoffFinWhitneyGen`)**:
Identical to `V6Sub32StepCHandoffGen` (`03D2C`) EXCEPT dropping `hf_disj_whitney` (which is blocked
by Obstruction 12 on deleted puncture interiors `D_punct°`) and requiring ONLY boundary collar
clearance `hCol_disj_whitney`! Zero extra `topCap0` hypotheses needed. -/
structure S31CSub32StepCHandoffFinWhitneyGen
    {η η_branch : ControlRadius} (η_r1 η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type 1 where
  /-- Perturbed clean B-caps `M_B0` (typically `W.M_B` directly from `V0Round1WitnessV2`). -/
  M_B0 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  hMB0_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B0 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing)
  hMB0_outerCollar : ∀ k l,
    Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB0_whitney : ∀ k l,
    Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hMB0_tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k))
  hMB0_s2Body : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k))
  hMB0_finDP : ∀ k, (M_B0 k).disc.doublePoints.Finite
  hMB0_finCross : ∀ k₁ k₂, k₁ ≠ k₂ →
    {uv : ClosedD2 × ClosedD2 | (M_B0 k₁).disc.core uv.1 = (M_B0 k₂).disc.core uv.2}.Finite
  /-- Perturbed clean Stage-2 top caps `topCap0` (output of `Sub32V2_01B2`). -/
  topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)
  hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite
  hTop0_finCross : ∀ t₁ t₂, t₁ ≠ t₂ →
    {p : ClosedD2 × ClosedD2 | (topCap0 t₁).disc.core p.1 = (topCap0 t₂).disc.core p.2}.Finite
  hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)
  hTop0_ownBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩))
      ((S1.T k).stage.toThickened.thickening ∪
        if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)
  hTop0_otherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (Set.range (topCap0 ⟨k, j, b1, b2, i⟩).disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier))
  hTop0_foreignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier))
  hTop0_ownCollar : ∀ t : Extra05TopCapIdx S2_r1,
    Disjoint (Set.range (topCap0 t).disc.core)
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf)
  hTop0_foreignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hTop0_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (topCap0 t).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hBT_finCross : ∀ k t,
    {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (M_B0 k).disc.core p.2}.Finite
  /-- Paired intersection indexing between `topCap0` and `M_B0`. -/
  Idx : Type
  topIdx : Idx → Extra05TopCapIdx S2_r1
  capBIdx : Idx → Qv.Q.S.κ
  uPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vPos : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hHitPos : ∀ i, (topCap0 (topIdx i)).disc.core (uPos i) = (M_B0 (capBIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i, (topCap0 (topIdx i)).disc.core (uNeg i) = (M_B0 (capBIdx i)).disc.core (vNeg i)
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (topCap0 (topIdx i)).disc)
      (discCoreMap4D (M_B0 (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (topCap0 (topIdx i)).disc)
      (discCoreMap4D (M_B0 (capBIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (topCap0 t).disc.core u = (M_B0 k).disc.core v →
      ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  /-- Smooth collar charts `Φ_col`, explicit strip homeos `φ_F, φ_G`, and pairwise disjointness. -/
  ρ_c : Idx → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc1 : ∀ i, ρ_c i < 1 / 4
  Φ_col : Idx → Euc4 → M
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  φ_F : Idx → (Euc 2 ≃ₜ Euc 2)
  φ_G : Idx → (Euc 2 ≃ₜ Euc 2)
  hφF_cd : ∀ i, ContDiff ℝ ∞ (φ_F i)
  hφF_inv : ∀ i, ContDiff ℝ ∞ (φ_F i).symm
  hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)
  hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm
  δ_strip : Idx → ℝ
  hδs0 : ∀ i, 0 < δ_strip i
  hδs_lt : ∀ i, δ_strip i < ρ_c i / 4
  hφF_pts : ∀ i,
    φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
    φ_F i (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1
  hφG_pts : ∀ i,
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1
  hφF_ball : ∀ i,
    φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hφG_ball : ∀ i,
    φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))
  hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (M_B0 k).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean_all : ∀ i (t' : Extra05TopCapIdx S2_r1) (u : ClosedD2), ∀ t s : ℝ,
    |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (topCap0 t').disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
      t' = topIdx i ∧ u.1 = φ_G i (WithLp.toLp 2 ![t, s])
  hCol_bdry_pw : Pairwise fun i j : Idx =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D)
  /-- Only boundary collar clearance from Stage-0 Whitney cores is needed (already proved by `Sub32V2_01B3`)! -/
  hCol_disj_whitney : ∀ i l,
    Disjoint (Φ_col i '' parabLensBdry4D) (Set.range (Qv.Q.S.whitney l).core)
  /-- Continuous tubed Whitney fills in strict `(9/20)`-shell with `c = 0` vertical corridor (`#79`). -/
  p₀ : Idx → M
  f_core : Idx → Euc 2 → M
  hf_cont : ∀ i, ContinuousOn (f_core i) parabLens2D
  hf_bdry : ∀ i, ∀ p ∈ parabLensBdry2D, f_core i p = Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  hf_shell : ∀ i, ∀ p ∈ parabLens2D,
    dist (r (p₀ i)) (r (f_core i p)) < (9 / 20 : ℝ) * η_r2W (r (p₀ i))
  hf_disj_obs : ∀ i, Disjoint (f_core i '' parabLens2D) (v0Stage4Obs_noCapBdy Qv)
  hf_disj_stage1 : ∀ i l, Disjoint (f_core i '' parabLens2D) (S1.T l).stage.toThickened.thickening
  hf_disj_s2Body : ∀ i l j, Disjoint (f_core i '' parabLens2D)
    ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
  hf_disj_collar : ∀ i l, Disjoint (f_core i '' parabLens2D) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hf_vert_corridor : ∀ i, ∀ p ∈ parabLens2D, f_core i p ∈ v6StepDKMB Qv M_B0 →
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv

/-- Canonical-radius alias for `S31CSub32StepCHandoffFinWhitneyGen` at
`(extra05_r1CapRadius η_fill, extra05_r2WhitRadius η_fill)`. -/
abbrev S31CSub32StepCHandoffFinWhitney
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type 1 :=
  S31CSub32StepCHandoffFinWhitneyGen (extra05_r1CapRadius η_fill) (extra05_r2WhitRadius η_fill) Qv hLift S1 S2_r1

/-- Closedness of `s31cStepDNoWhitneyObs` and inclusion of every `topCap0` boundary circle inside it. -/
private lemma s31c_noWhitneyObs_isClosed_and_topBdy
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)) :
    IsClosed (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) ∧
    (∀ t (u : Euc 2), ‖u‖ = 1 →
      discCoreMap4D (topCap0 t).disc u ∈ s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)
  have hBody_lf : LocallyFinite bodyK := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
    intro R
    obtain ⟨L₂, hL2_nn, hL2⟩ := exists_bound_controlRadius_on_Iic η_branch R
    obtain ⟨L₃, hL3_nn, hL3⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 η) (R + L₂)
    refine ⟨R + L₂ + L₃, fun k x hx hxr => ?_⟩
    let y : M := (Qv.Q.S.b_W k).map p₀
    have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing := ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
    have hy_s1 : y ∈ (S1.T k).stage.toThickened.thickening :=
      (S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩
    have hFromS1 : ∀ z : M, z ∈ (S1.T k).stage.toThickened.thickening → (r z).1 ≤ R + L₂ →
        (r y).1 ≤ R + L₂ + L₃ := fun z hz hzr => by
      have hdist : dist (r z) (r y) < stage4CapSepRadius_A3 η (r z) :=
        S1.stage1_small_capSep k z hz y hy_s1
      have hd : |(r z).1 - (r y).1| ≤ L₃ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hdist.le.trans (hL3 _ hzr)
      linarith [(abs_le.mp hd).1]
    refine ⟨y, hy_w, ?_⟩
    rcases hx with (hxS1 | hxGA) | hxGB
    · exact hFromS1 x hxS1 (by linarith)
    · rcases Set.mem_iUnion.mp hxGA with ⟨j, hj⟩
      let w : M := ((S1.T k).stage.toThickened.basisA j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisA_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GA k j).bodyCarrier :=
        ((S2_r1.GA k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r x).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inl j) x (Or.inl hj) w (Or.inl hw_G)).le.trans (hL2 _ hxr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    · rcases Set.mem_iUnion.mp hxGB with ⟨j, hj⟩
      let w : M := ((S1.T k).stage.toThickened.basisB j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisB_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GB k j).bodyCarrier :=
        ((S2_r1.GB k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r x).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inr j) x (Or.inl hj) w (Or.inl hw_G)).le.trans (hL2 _ hxr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
  have hBody_cl : IsClosed (⋃ l, bodyK l) :=
    hBody_lf.isClosed_iUnion fun l =>
      (((S1.T l).stage.toThickened.isCompact_thickening.union
        (isCompact_iUnion fun j => (S2_r1.GA l j).isCompact_bodyCarrier)).union
        (isCompact_iUnion fun j => (S2_r1.GB l j).isCompact_bodyCarrier)).isClosed
  have hCol_cl : IsClosed (⋃ l, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  refine ⟨((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hBody_cl).union hCol_cl, fun t u hu1 => ?_⟩
  let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
  have hcore : discCoreMap4D (topCap0 t).disc u = (topCap0 t).disc.core uc := discCoreMap4D_eq_core _ uc
  rw [hcore]
  let pa : attachingRegion := ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
  change (topCap0 t).disc.framing pa.1 ∈ _
  rw [(topCap0 t).disc.agrees_boundary pa]
  have hmem_body := v6attack_stepD_topCapBdry_sub_body S2_r1 t ⟨pa, rfl⟩
  refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t.1, ?_⟩))
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1
  · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hmem_body⟩))
  · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hmem_body⟩)

/-- Internal state of the sequential `Nat.rec` pass over `e : Idx → ℕ` for Obstruction-12-free `FinWhitney`. -/
private structure S31CStepDFinLoopState
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (H : S31CSub32StepCHandoffFinWhitneyGen η_r1 η_r2W Qv hLift S1 S2_r1)
    (ρ_Q δ_Q : H.Idx → ℝ)
    (e : H.Idx → ℕ) (n : ℕ) where
  ρ' : ∀ i : H.Idx, e i < n → ℝ
  Φ' : ∀ i : H.Idx, e i < n → Euc4 → M
  W' : ∀ (i : H.Idx) (hi : e i < n),
    FramedWhitneyDiscOnCollar4D r η_r2W
      (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) (ρ' i hi) (Φ' i hi)
  hρ0 : ∀ i (hi : e i < n), 0 < ρ' i hi
  hρ1 : ∀ i (hi : e i < n), ρ' i hi < 1 / 4
  hΦ_inj : ∀ i (hi : e i < n), Set.InjOn (Φ' i hi) (Metric.thickening (ρ' i hi) parabLensBdry4D)
  hΦ_sm : ∀ i (hi : e i < n), ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ' i hi)
    (Metric.thickening (ρ' i hi) parabLensBdry4D)
  hΦ_bij : ∀ i (hi : e i < n), ∀ z ∈ Metric.thickening (ρ' i hi) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' i hi z) ∘ Φ' i hi) z)
  hCol_sub : ∀ i (hi : e i < n),
    Φ' i hi '' Metric.thickening (ρ' i hi) parabLensBdry4D ⊆
      H.Φ_col i '' Metric.thickening (ρ_Q i) parabLensBdry4D
  hShell : ∀ i (hi : e i < n),
    ∀ y ∈ (W' i hi).Ψ_W '' Metric.thickening (W' i hi).r_W parabLens4D,
      dist (r (H.p₀ i)) (r y) < (9 / 20 : ℝ) * η_r2W (r (H.p₀ i))
  hF_eq : ∀ i (hi : e i < n), ∀ s t : ℝ, |s| ≤ 1 + (W' i hi).r_top / 8 → |t| ≤ (W' i hi).r_top / 8 →
    Φ' i hi (parabSheetF (WithLp.toLp 2 ![s, t])) = H.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))
  hG_eq : ∀ i (hi : e i < n), ∀ t s : ℝ, |s| ≤ 1 + (W' i hi).r_top / 8 → |t| ≤ (W' i hi).r_top / 8 →
    Φ' i hi (parabSheetG (WithLp.toLp 2 ![t, s])) = H.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))
  hSlope : ∀ i (hi : e i < n), ∀ p_q ∈ parabLensInt2D, (W' i hi).wCore p_q ∈ v6StepDKMB Qv H.M_B0 →
    ∃ c_s : ℝ, |p_q 0 + c_s| < 1 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (W' i hi).wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c_s (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉
          v6StepDKbB Qv
  hOff_Farc : ∀ i (hi : e i < n), ∀ j : H.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_Q j →
    (W' i hi).wCore p ≠ H.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hOff_Garc : ∀ i (hi : e i < n), ∀ j : H.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_Q j →
    (W' i hi).wCore p ≠ H.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))
  hFin_MB : ∀ i (hi : e i < n), ∀ k : Qv.Q.S.κ,
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ (W' i hi).wCore pv.1 = (H.M_B0 k).disc.core pv.2}.Finite
  hTr_MB : ∀ i (hi : e i < n), ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.M_B0 k).disc.core v →
      IsManifoldTransverseAt 4 (W' i hi).wCore (discCoreMap4D (H.M_B0 k).disc) p v.1
  hNoDP_W_MB : ∀ i (hi : e i < n), ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.M_B0 k).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W' i hi).wCore p' ≠ (W' i hi).wCore p
  hNoDP_MB_MB : ∀ i (hi : e i < n), ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.M_B0 k).disc.core v →
      ∀ v' : ClosedD2, (H.M_B0 k).disc.core v' = (W' i hi).wCore p → v' = v
  hNoTop_MB : ∀ i (hi : e i < n), ∀ k t (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.M_B0 k).disc.core v → (W' i hi).wCore p ∉ Set.range (H.topCap0 t).disc.core
  hFin_top : ∀ i (hi : e i < n), ∀ t : Extra05TopCapIdx S2_r1,
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (W' i hi).wCore pu.1 = (H.topCap0 t).disc.core pu.2}.Finite
  hTr_top : ∀ i (hi : e i < n), ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.topCap0 t).disc.core u →
      IsManifoldTransverseAt 4 (W' i hi).wCore (discCoreMap4D (H.topCap0 t).disc) p u.1
  hNoDP_W_top : ∀ i (hi : e i < n), ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.topCap0 t).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W' i hi).wCore p' ≠ (W' i hi).wCore p
  hNoDP_top_top : ∀ i (hi : e i < n), ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W' i hi).wCore p = (H.topCap0 t).disc.core u →
      ∀ u' : ClosedD2, (H.topCap0 t).disc.core u' = (W' i hi).wCore p → u' = u
  hFin_cross : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (W' i hi).wCore pq.1 = (W' j hj).wCore pq.2}.Finite
  hCross_int : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W' i hi).wCore p = (W' j hj).wCore q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hTr_cross : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (W' i hi).wCore (W' j hj).wCore p q
  hNoDP_cross : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W' i hi).wCore p = (W' j hj).wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W' i hi).wCore p' ≠ (W' i hi).wCore p
  hNoMB_cross : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D → (W' i hi).wCore p = (H.M_B0 k).disc.core v →
      (W' i hi).wCore p ∉ (W' j hj).wCore '' parabLens2D
  hNoTop_cross : ∀ i (hi : e i < n) j (hj : e j < n), i ≠ j →
    ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D → (W' i hi).wCore p = (H.topCap0 t).disc.core u →
      (W' i hi).wCore p ∉ (W' j hj).wCore '' parabLens2D
  hCross_uniq : ∀ i (hi : e i < n), ∀ p ∈ parabLens2D,
    ∀ j₁ (hj₁ : e j₁ < n) q₁ j₂ (hj₂ : e j₂ < n) q₂,
      j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
      (W' i hi).wCore p = (W' j₁ hj₁).wCore q₁ →
      (W' i hi).wCore p = (W' j₂ hj₂).wCore q₂ →
      j₁ = j₂ ∧ q₁ = q₂
  /-- Obstruction-12-free finite hit set against EVERY Stage-0 Whitney core `Qv.Q.S.whitney l`! -/
  hFin_whit : ∀ i (hi : e i < n) (l : Qv.Q.S.κ),
    {p ∈ parabLens2D | (W' i hi).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s31c_fin_isManifoldTransverseAt_symm {f g : Euc 2 → M} {p q : Euc 2}
    (h : IsManifoldTransverseAt 4 f g p q) : IsManifoldTransverseAt 4 g f q p := by
  intro hEq
  have h1 := h hEq.symm
  dsimp only at h1 ⊢
  rw [hEq, sup_comm]
  exact h1

private def v6_fin_whitney_weaken_K {δ_W : ControlRadius} {K₁ K₂ : Set M} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K₁ ρ Φ) (hsub : K₂ ⊆ K₁) :
    FramedWhitneyDiscOnCollar4D r δ_W K₂ ρ Φ where
  m := W.m
  ε := W.ε
  lam_box := W.lam_box
  r_W := W.r_W
  r_top := W.r_top
  hε_pos := W.hε_pos
  hε_le := W.hε_le
  hlam_pos := W.hlam_pos
  hlam_lt := W.hlam_lt
  hrW_pos := W.hrW_pos
  hrW_lt := W.hrW_lt
  hrtop_pos := W.hrtop_pos
  hrtop_le := W.hrtop_le
  hrtop_lt := W.hrtop_lt
  Ψ_W := W.Ψ_W
  contMDiffOn_Ψ := W.contMDiffOn_Ψ
  bij_fderiv_Ψ := W.bij_fderiv_Ψ
  eq_topTwist_near_bdry := W.eq_topTwist_near_bdry
  eq_parabSheetF := W.eq_parabSheetF
  eq_parabSheetG := W.eq_parabSheetG
  disj_K := W.disj_K.mono_right hsub
  small := W.small
  core_imm := W.core_imm
  core_self_transv := W.core_self_transv
  core_finite_dp := W.core_finite_dp
  core_dp_int := W.core_dp_int
  core_outer_eq_collarTwist := W.core_outer_eq_collarTwist

set_option maxHeartbeats 2400000 in
/-- **Generic Obstruction-12-Free Step D Packaging Theorem
(`s31c_sub32_bdyV2Round2TubedWhitneyFamilyGen_of_stepC_handoff`)**:
Converts ANY `S31CSub32StepCHandoffFinWhitneyGen` with `(1/12)`-Lipschitz `η_r2W` into a literal
`Nonempty (BdyV2Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1)`! -/
theorem s31c_sub32_bdyV2Round2TubedWhitneyFamilyGen_of_stepC_handoff
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ (1 / 12 : ℝ) * dist x y)
    (H : S31CSub32StepCHandoffFinWhitneyGen η_r1 η_r2W Qv hLift S1 S2_r1) :
    Nonempty (BdyV2Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hr_proper : IsProperMap r := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    exact isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  -- 1. Global obstacle closedness, local finiteness, and pre-shrunk Whitney-clear collars `(ρ_Q, δ_Q)`:
  obtain ⟨hMB0_lf, hTop_lf, _, hKbB_cl, hKMB_cl, hMB_outer_obs, _⟩ :=
    v6attack_stepD_obs_and_lf_4d Qv hLift S1 S2_r1 H.M_B0 H.hMB0_collar H.hMB0_small H.topCap0 H.hTop0_small
  obtain ⟨hNoW_cl, hTop_bdy_obs_noW⟩ := s31c_noWhitneyObs_isClosed_and_topBdy Qv hLift S1 S2_r1 H.topCap0
  have hWhit_lf : LocallyFinite (fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.whitney l).core) :=
    Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset
  let K_whit_all : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core
  have hKwhit_cl : IsClosed K_whit_all :=
    hWhit_lf.isClosed_iUnion fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
  have hShrink_col : ∀ i : H.Idx, ∃ ρ_q : ℝ, 0 < ρ_q ∧ ρ_q < H.ρ_c i ∧
      Disjoint (H.Φ_col i '' Metric.cthickening ρ_q parabLensBdry4D) K_whit_all := fun i => by
    let U_col : Set Euc4 := Metric.thickening (H.ρ_c i) parabLensBdry4D ∩ H.Φ_col i ⁻¹' K_whit_allᶜ
    have hU_open : IsOpen U_col :=
      (H.hΦ_sm i).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKwhit_cl.isOpen_compl
    have hbd_sub : parabLensBdry4D ⊆ U_col := fun z hz =>
      ⟨Metric.self_subset_thickening (H.hρc0 i) _ hz, fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
        exact Set.disjoint_left.mp (H.hCol_disj_whitney i l) ⟨z, hz, rfl⟩ hl⟩
    obtain ⟨r_q, hrq0, hrq_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hU_open hbd_sub
    let ρ_q : ℝ := min (H.ρ_c i / 2) (r_q / 2)
    have hρq0 : 0 < ρ_q := lt_min (half_pos (H.hρc0 i)) (half_pos hrq0)
    have hρq_lt_c : ρ_q < H.ρ_c i := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (H.hρc0 i))
    have hρq_lt_r : ρ_q < r_q := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrq0)
    refine ⟨ρ_q, hρq0, hρq_lt_c, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hW
    have hz_th : z ∈ Metric.thickening r_q parabLensBdry4D :=
      Metric.cthickening_subset_thickening (δ₁ := ⟨ρ_q, hρq0.le⟩) hρq_lt_r parabLensBdry4D hz
    exact (hrq_sub hz_th).2 hW
  choose ρ_Q hρQ0 hρQ_lt hCol_cth_disj_W using hShrink_col
  have hρQ1 : ∀ i, ρ_Q i < 1 / 4 := fun i => lt_trans (hρQ_lt i) (H.hρc1 i)
  let δ_Q : H.Idx → ℝ := fun i => min (H.δ_strip i) (ρ_Q i / 8)
  have hδQ0 : ∀ i, 0 < δ_Q i := fun i => lt_min (H.hδs0 i) (by linarith [hρQ0 i])
  have hδQ_le : ∀ i, δ_Q i ≤ H.δ_strip i := fun i => min_le_left _ _
  have hδQ_lt : ∀ i, δ_Q i < ρ_Q i / 4 := fun i =>
    lt_of_le_of_lt (min_le_right _ _) (by linarith [hρQ0 i])
  have hφF_ball_Q : ∀ i, H.φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_Q i ∧ |p 1| ≤ δ_Q i} ⊆
      Metric.ball (0 : Euc 2) (1 / 2) := fun i =>
    (Set.image_mono (s := {p : Euc 2 | |p 0| ≤ 1 + δ_Q i ∧ |p 1| ≤ δ_Q i})
      (t := {p : Euc 2 | |p 0| ≤ 1 + H.δ_strip i ∧ |p 1| ≤ H.δ_strip i})
      fun _ hp => ⟨by linarith [hp.1, hδQ_le i], le_trans hp.2 (hδQ_le i)⟩).trans (H.hφF_ball i)
  have hφG_ball_Q : ∀ i, H.φ_G i '' {p : Euc 2 | |p 0| ≤ δ_Q i ∧ |p 1| ≤ 1 + δ_Q i} ⊆
      Metric.ball (0 : Euc 2) (1 / 2) := fun i =>
    (Set.image_mono (s := {p : Euc 2 | |p 0| ≤ δ_Q i ∧ |p 1| ≤ 1 + δ_Q i})
      (t := {p : Euc 2 | |p 0| ≤ H.δ_strip i ∧ |p 1| ≤ 1 + H.δ_strip i})
      fun _ hp => ⟨le_trans hp.1 (hδQ_le i), by linarith [hp.2, hδQ_le i]⟩).trans (H.hφG_ball i)
  have hΦ_sheetF_Q : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_Q i → |t| ≤ δ_Q i →
      H.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
        discCoreMap4D (H.M_B0 (H.capBIdx i)).disc (H.φ_F i (WithLp.toLp 2 ![s, t])) := fun i s t hs ht =>
    H.hΦ_sheetF i s t (by linarith [hδQ_le i]) (le_trans ht (hδQ_le i))
  have hΦ_sheetG_Q : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_Q i → |t| ≤ δ_Q i →
      H.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
        discCoreMap4D (H.topCap0 (H.topIdx i)).disc (H.φ_G i (WithLp.toLp 2 ![t, s])) := fun i t s hs ht =>
    H.hΦ_sheetG i t s (by linarith [hδQ_le i]) (le_trans ht (hδQ_le i))
  have hCol_bdry_pw_Q : Pairwise fun i j : H.Idx =>
      Disjoint (H.Φ_col i '' Metric.thickening (ρ_Q i) parabLensBdry4D)
        (H.Φ_col j '' Metric.thickening (ρ_Q j) parabLensBdry4D) := fun i j hij =>
    (H.hCol_bdry_pw hij).mono
      (Set.image_mono (Metric.thickening_mono (hρQ_lt i).le _))
      (Set.image_mono (Metric.thickening_mono (hρQ_lt j).le _))
  have hp₀_pos : ∀ i, dist (r (H.p₀ i)) (r ((H.M_B0 (H.capBIdx i)).disc.core (H.vPos i))) ≤
      (9 / 20 : ℝ) * η_r2W (r (H.p₀ i)) := fun i => by
    have hp1 : (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) ∈ parabLensBdry2D :=
      ⟨by change |(1 : ℝ)| ≤ 1; norm_num, Or.inl (by change (0 : ℝ) = 1 ^ 2 - 1; norm_num)⟩
    have hp1_l : (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) ∈ parabLens2D :=
      ⟨hp1.1, by change (1 : ℝ) ^ 2 - 1 ≤ 0; norm_num, by change (0 : ℝ) ≤ 1 - 1 ^ 2; norm_num⟩
    have hf1 := H.hf_bdry i _ hp1
    have h4eq : (WithLp.toLp 2 ![(0 : ℝ), (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) 0,
        (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) 1, 0] : Euc4) = parabSheetF (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
      ext k; fin_cases k <;> simp [parabSheetF]
    rw [h4eq, H.hΦ_sheetF i 1 0 (by norm_num; linarith [H.hδs0 i]) (by simp [(H.hδs0 i).le]),
      (H.hφF_pts i).1, discCoreMap4D_eq_core] at hf1
    rw [← hf1]
    exact (H.hf_shell i _ hp1_l).le
  obtain ⟨hShell_lf, hFarc_lf, hGarc_lf, hIdx_cnt⟩ :=
    v6attack_stepD_idx_lf_shells_4d η_r2W hη_lip hMB0_lf hTop_lf H.hBT_finCross
      H.topIdx H.capBIdx H.uPos H.vPos H.hHitPos hρQ0 hδQ0 (fun i => (H.hφF_pts i).1)
      hφF_ball_Q hφG_ball_Q hΦ_sheetF_Q hΦ_sheetG_Q hCol_bdry_pw_Q hp₀_pos
  obtain ⟨e, he_inj⟩ := @Countable.exists_injective_nat H.Idx hIdx_cnt
  -- Helpful automatic arc-off-other-sheet lemmas from `hCoverHits` + `hCol_bdry_pw`:
  have hG_arc_off_B : ∀ i k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → discCoreMap4D (H.M_B0 k).disc v ≠ H.Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s])) := by
    intro i k v hv s hs hEq
    have hu_cb : H.φ_G i (WithLp.toLp 2 ![0, s]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (H.hφG_ball i ⟨WithLp.toLp 2 ![0, s], ⟨by change |(0 : ℝ)| ≤ H.δ_strip i; simp [(H.hδs0 i).le],
          by change |s| ≤ 1 + H.δ_strip i; linarith [H.hδs0 i]⟩, rfl⟩))
    have hΦ := H.hΦ_sheetG i 0 s (by linarith [H.hδs0 i]) (by simp [(H.hδs0 i).le])
    rw [hΦ, discCoreMap4D_eq_core _ ⟨v, hv⟩, discCoreMap4D_eq_core _ ⟨H.φ_G i (WithLp.toLp 2 ![0, s]), hu_cb⟩] at hEq
    obtain ⟨j, hjt, hjk, (⟨hu, _⟩ | ⟨hu, _⟩)⟩ := H.hCoverHits k (H.topIdx i) ⟨_, hu_cb⟩ ⟨v, hv⟩ hEq.symm
    · by_cases hij : j = i
      · subst hij
        have hu' : H.φ_G j (WithLp.toLp 2 ![0, s]) = H.φ_G j (WithLp.toLp 2 ![0, 1]) :=
          (congrArg Subtype.val hu).trans (H.hφG_pts j).1.symm
        have hs1 := congrArg (fun q : Euc 2 => q 1) ((H.φ_G j).injective hu')
        change s = 1 at hs1; rw [hs1, abs_one] at hs; exact lt_irrefl 1 hs
      · have hmem_i : (H.topCap0 (H.topIdx i)).disc.core ⟨_, hu_cb⟩ ∈
            H.Φ_col i '' Metric.thickening (H.ρ_c i) parabLensBdry4D :=
          ⟨parabSheetG (WithLp.toLp 2 ![0, s]), Metric.self_subset_thickening (H.hρc0 i) _
            ⟨rfl, rfl, hs.le, Or.inr rfl⟩, hΦ.trans (discCoreMap4D_eq_core _ ⟨_, hu_cb⟩)⟩
        have hmem_j : (H.topCap0 (H.topIdx i)).disc.core ⟨_, hu_cb⟩ ∈
            H.Φ_col j '' Metric.thickening (H.ρ_c j) parabLensBdry4D := by
          rw [hu, ← hjt]
          refine ⟨parabSheetG (WithLp.toLp 2 ![0, 1]), Metric.self_subset_thickening (H.hρc0 j) _
            ⟨rfl, rfl, by change |(1 : ℝ)| ≤ 1; norm_num, Or.inr (by change 1 - (1 : ℝ) ^ 2 = 1 - 1 ^ 2; rfl)⟩, ?_⟩
          rw [H.hΦ_sheetG j 0 1 (by norm_num; linarith [H.hδs0 j]) (by simp [(H.hδs0 j).le]),
            (H.hφG_pts j).1, discCoreMap4D_eq_core]
        exact Set.disjoint_left.mp (H.hCol_bdry_pw (Ne.symm hij)) hmem_i hmem_j
    · by_cases hij : j = i
      · subst hij
        have hu' : H.φ_G j (WithLp.toLp 2 ![0, s]) = H.φ_G j (WithLp.toLp 2 ![0, -1]) :=
          (congrArg Subtype.val hu).trans (H.hφG_pts j).2.symm
        have hs1 := congrArg (fun q : Euc 2 => q 1) ((H.φ_G j).injective hu')
        change s = -1 at hs1; rw [hs1, abs_neg, abs_one] at hs; exact lt_irrefl 1 hs
      · have hmem_i : (H.topCap0 (H.topIdx i)).disc.core ⟨_, hu_cb⟩ ∈
            H.Φ_col i '' Metric.thickening (H.ρ_c i) parabLensBdry4D :=
          ⟨parabSheetG (WithLp.toLp 2 ![0, s]), Metric.self_subset_thickening (H.hρc0 i) _
            ⟨rfl, rfl, hs.le, Or.inr rfl⟩, hΦ.trans (discCoreMap4D_eq_core _ ⟨_, hu_cb⟩)⟩
        have hmem_j : (H.topCap0 (H.topIdx i)).disc.core ⟨_, hu_cb⟩ ∈
            H.Φ_col j '' Metric.thickening (H.ρ_c j) parabLensBdry4D := by
          rw [hu, ← hjt]
          refine ⟨parabSheetG (WithLp.toLp 2 ![0, -1]), Metric.self_subset_thickening (H.hρc0 j) _
            ⟨rfl, rfl, by change |(-1 : ℝ)| ≤ 1; norm_num, Or.inr (by change 1 - (-1 : ℝ) ^ 2 = 1 - (-1) ^ 2; rfl)⟩, ?_⟩
          rw [H.hΦ_sheetG j 0 (-1) (by norm_num; linarith [H.hδs0 j]) (by simp [(H.hδs0 j).le]),
            (H.hφG_pts j).2, discCoreMap4D_eq_core]
        exact Set.disjoint_left.mp (H.hCol_bdry_pw (Ne.symm hij)) hmem_i hmem_j
  have hF_arc_off_T : ∀ i t (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → discCoreMap4D (H.topCap0 t).disc u ≠ H.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0])) := by
    intro i t u hu s hs hEq
    have hv_cb : H.φ_F i (WithLp.toLp 2 ![s, 0]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (H.hφF_ball i ⟨WithLp.toLp 2 ![s, 0], ⟨by change |s| ≤ 1 + H.δ_strip i; linarith [H.hδs0 i],
          by change |(0 : ℝ)| ≤ H.δ_strip i; simp [(H.hδs0 i).le]⟩, rfl⟩))
    have hΦ := H.hΦ_sheetF i s 0 (by linarith [H.hδs0 i]) (by simp [(H.hδs0 i).le])
    rw [hΦ, discCoreMap4D_eq_core _ ⟨u, hu⟩, discCoreMap4D_eq_core _ ⟨H.φ_F i (WithLp.toLp 2 ![s, 0]), hv_cb⟩] at hEq
    obtain ⟨j, _, hjk, (⟨_, hv⟩ | ⟨_, hv⟩)⟩ := H.hCoverHits (H.capBIdx i) t ⟨u, hu⟩ ⟨_, hv_cb⟩ hEq
    · by_cases hij : j = i
      · subst hij
        have hv' : H.φ_F j (WithLp.toLp 2 ![s, 0]) = H.φ_F j (WithLp.toLp 2 ![1, 0]) :=
          (congrArg Subtype.val hv).trans (H.hφF_pts j).1.symm
        have hs1 := congrArg (fun q : Euc 2 => q 0) ((H.φ_F j).injective hv')
        change s = 1 at hs1; rw [hs1, abs_one] at hs; exact lt_irrefl 1 hs
      · have hmem_i : (H.M_B0 (H.capBIdx i)).disc.core ⟨_, hv_cb⟩ ∈
            H.Φ_col i '' Metric.thickening (H.ρ_c i) parabLensBdry4D :=
          ⟨parabSheetF (WithLp.toLp 2 ![s, 0]), Metric.self_subset_thickening (H.hρc0 i) _
            ⟨rfl, rfl, hs.le, Or.inl rfl⟩, hΦ.trans (discCoreMap4D_eq_core _ ⟨_, hv_cb⟩)⟩
        have hmem_j : (H.M_B0 (H.capBIdx i)).disc.core ⟨_, hv_cb⟩ ∈
            H.Φ_col j '' Metric.thickening (H.ρ_c j) parabLensBdry4D := by
          rw [hv, ← hjk]
          refine ⟨parabSheetF (WithLp.toLp 2 ![1, 0]), Metric.self_subset_thickening (H.hρc0 j) _
            ⟨rfl, rfl, by change |(1 : ℝ)| ≤ 1; norm_num, Or.inl (by change (1 : ℝ) ^ 2 - 1 = 1 ^ 2 - 1; rfl)⟩, ?_⟩
          rw [H.hΦ_sheetF j 1 0 (by norm_num; linarith [H.hδs0 j]) (by simp [(H.hδs0 j).le]),
            (H.hφF_pts j).1, discCoreMap4D_eq_core]
        exact Set.disjoint_left.mp (H.hCol_bdry_pw (Ne.symm hij)) hmem_i hmem_j
    · by_cases hij : j = i
      · subst hij
        have hv' : H.φ_F j (WithLp.toLp 2 ![s, 0]) = H.φ_F j (WithLp.toLp 2 ![-1, 0]) :=
          (congrArg Subtype.val hv).trans (H.hφF_pts j).2.symm
        have hs1 := congrArg (fun q : Euc 2 => q 0) ((H.φ_F j).injective hv')
        change s = -1 at hs1; rw [hs1, abs_neg, abs_one] at hs; exact lt_irrefl 1 hs
      · have hmem_i : (H.M_B0 (H.capBIdx i)).disc.core ⟨_, hv_cb⟩ ∈
            H.Φ_col i '' Metric.thickening (H.ρ_c i) parabLensBdry4D :=
          ⟨parabSheetF (WithLp.toLp 2 ![s, 0]), Metric.self_subset_thickening (H.hρc0 i) _
            ⟨rfl, rfl, hs.le, Or.inl rfl⟩, hΦ.trans (discCoreMap4D_eq_core _ ⟨_, hv_cb⟩)⟩
        have hmem_j : (H.M_B0 (H.capBIdx i)).disc.core ⟨_, hv_cb⟩ ∈
            H.Φ_col j '' Metric.thickening (H.ρ_c j) parabLensBdry4D := by
          rw [hv, ← hjk]
          refine ⟨parabSheetF (WithLp.toLp 2 ![-1, 0]), Metric.self_subset_thickening (H.hρc0 j) _
            ⟨rfl, rfl, by change |(-1 : ℝ)| ≤ 1; norm_num, Or.inl (by change (-1 : ℝ) ^ 2 - 1 = (-1) ^ 2 - 1; rfl)⟩, ?_⟩
          rw [H.hΦ_sheetF j (-1) 0 (by norm_num; linarith [H.hδs0 j]) (by simp [(H.hδs0 j).le]),
            (H.hφF_pts j).2, discCoreMap4D_eq_core]
        exact Set.disjoint_left.mp (H.hCol_bdry_pw (Ne.symm hij)) hmem_i hmem_j
  -- 2. Sequential `Nat.rec` step `S31CStepDFinLoopState H ρ_Q δ_Q e n → S31CStepDFinLoopState H ρ_Q δ_Q e (n + 1)`:
  have hStep : ∀ (n : ℕ) (st : S31CStepDFinLoopState H ρ_Q δ_Q e n),
      ∃ st' : S31CStepDFinLoopState H ρ_Q δ_Q e (n + 1),
        ∀ (j : H.Idx) (hj : e j < n),
          st'.ρ' j (Nat.lt_succ_of_lt hj) = st.ρ' j hj ∧
          st'.Φ' j (Nat.lt_succ_of_lt hj) = st.Φ' j hj ∧
          HEq (st'.W' j (Nat.lt_succ_of_lt hj)) (st.W' j hj) := by
    intro n st
    by_cases hex : ∃ i : H.Idx, e i = n
    · obtain ⟨i₀, hi₀⟩ := hex
      -- Compact `(9/20)`-shell around `H.p₀ i₀`:
      let Shell : Set M := {y : M | dist (r (H.p₀ i₀)) (r y) ≤ (9 / 20 : ℝ) * η_r2W (r (H.p₀ i₀))}
      have hShell_cpt : IsCompact Shell := v6attack_isCompact_closedShell hr_proper η_r2W (9 / 20) (H.p₀ i₀)
      -- Finite nearby `B_fin`, `T_fin`, `W_fin`, `C_fin`, and `Q_fin` (nearby Stage-0 Whitney cores!):
      let B_fin : Finset Qv.Q.S.κ :=
        insert (H.capBIdx i₀) (hMB0_lf.finite_nonempty_inter_compact hShell_cpt).toFinset
      let N_B : ℕ := B_fin.card
      let eB : Fin N_B ≃ {k // k ∈ B_fin} := B_fin.equivFin.symm
      let B_idx : Fin N_B → Qv.Q.S.κ := fun k => (eB k).1
      have hB_inj : Function.Injective B_idx := fun a b h => eB.injective (Subtype.ext h)
      let k_self : Fin N_B := eB.symm ⟨H.capBIdx i₀, Finset.mem_insert_self _ _⟩
      have hk_self : B_idx k_self = H.capBIdx i₀ := by simp [B_idx, k_self]
      let B_surf : Fin N_B → Euc 2 → M := fun k => discCoreMap4D (H.M_B0 (B_idx k)).disc
      let T_fin : Finset (Extra05TopCapIdx S2_r1) :=
        insert (H.topIdx i₀) (hTop_lf.finite_nonempty_inter_compact hShell_cpt).toFinset
      let N_T : ℕ := T_fin.card
      let eT : Fin N_T ≃ {t // t ∈ T_fin} := T_fin.equivFin.symm
      let T_idx : Fin N_T → Extra05TopCapIdx S2_r1 := fun t => (eT t).1
      have hT_inj : Function.Injective T_idx := fun a b h => eT.injective (Subtype.ext h)
      let t_self : Fin N_T := eT.symm ⟨H.topIdx i₀, Finset.mem_insert_self _ _⟩
      have ht_self : T_idx t_self = H.topIdx i₀ := by simp [T_idx, t_self]
      let T_surf : Fin N_T → Euc 2 → M := fun t => discCoreMap4D (H.topCap0 (T_idx t)).disc
      have hWset_fin : ({j : H.Idx | e j < n}).Finite :=
        (Set.finite_lt_nat n).preimage he_inj.injOn
      let W_fin : Finset H.Idx := hWset_fin.toFinset
      let N_W : ℕ := W_fin.card
      let eW : Fin N_W ≃ {j // j ∈ W_fin} := W_fin.equivFin.symm
      let W_idx : Fin N_W → H.Idx := fun a => (eW a).1
      have hW_lt : ∀ a : Fin N_W, e (W_idx a) < n := fun a => hWset_fin.mem_toFinset.mp (eW a).2
      have hW_inj : Function.Injective W_idx := fun a b h => eW.injective (Subtype.ext h)
      let W_prev : ∀ a : Fin N_W, FramedWhitneyDiscOnCollar4D r η_r2W (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1)
          (st.ρ' (W_idx a) (hW_lt a)) (st.Φ' (W_idx a) (hW_lt a)) := fun a => st.W' (W_idx a) (hW_lt a)
      let Q_fin : Finset Qv.Q.S.κ := (hWhit_lf.finite_nonempty_inter_compact hShell_cpt).toFinset
      let N_Q : ℕ := Q_fin.card
      let eQ : Fin N_Q ≃ {l // l ∈ Q_fin} := Q_fin.equivFin.symm
      let Q_idx : Fin N_Q → Qv.Q.S.κ := fun q => (eQ q).1
      let Q_surf : Fin N_Q → Euc 2 → M := fun q => discCoreMap4D (Qv.Q.S.whitney (Q_idx q))
      let C_fin : Finset H.Idx :=
        ((hFarc_lf.finite_nonempty_inter_compact hShell_cpt).toFinset ∪
         (hGarc_lf.finite_nonempty_inter_compact hShell_cpt).toFinset).filter (· ≠ i₀)
      let N_C : ℕ := C_fin.card
      let eC0 : Fin N_C ≃ {j // j ∈ C_fin} := C_fin.equivFin.symm
      let C_idx : Fin N_C → H.Idx := fun c => (eC0 c).1
      have hC_ne : ∀ c : Fin N_C, C_idx c ≠ i₀ := fun c => (Finset.mem_filter.mp (eC0 c).2).2
      let C_ext_type := Fin N_C ⊕ Fin N_C
      let eCext : Fin (Fintype.card C_ext_type) ≃ C_ext_type := (Fintype.equivFin C_ext_type).symm
      let K_ext : Fin (Fintype.card C_ext_type) → Set (Euc 1) := fun c_i =>
        match eCext c_i with
        | Sum.inl c => {s : Euc 1 | |s 0| ≤ 1 + δ_Q (C_idx c)}
        | Sum.inr c => {s : Euc 1 | |s 0| ≤ 1 + δ_Q (C_idx c)}
      let curve_ext : Fin (Fintype.card C_ext_type) → Euc 1 → M := fun c_i =>
        match eCext c_i with
        | Sum.inl c => fun s => discCoreMap4D (H.M_B0 (H.capBIdx (C_idx c))).disc
            (H.φ_F (C_idx c) (WithLp.toLp 2 ![s 0, 0]))
        | Sum.inr c => fun s => discCoreMap4D (H.topCap0 (H.topIdx (C_idx c))).disc
            (H.φ_G (C_idx c) (WithLp.toLp 2 ![0, s 0]))
      -- Build the finite pairwise/self double-point set `P_bad` (including `P_WQ`!):
      let P_B_dp : Set M := ⋃ k : Fin N_B, (fun uv : ClosedD2 × ClosedD2 => (H.M_B0 (B_idx k)).disc.core uv.1) ''
        (H.M_B0 (B_idx k)).disc.doublePoints
      let P_B_cr : Set M := ⋃ k₁ : Fin N_B, ⋃ k₂ : Fin N_B, if k₁ ≠ k₂ then
        (fun uv : ClosedD2 × ClosedD2 => (H.M_B0 (B_idx k₁)).disc.core uv.1) ''
          {uv : ClosedD2 × ClosedD2 | (H.M_B0 (B_idx k₁)).disc.core uv.1 = (H.M_B0 (B_idx k₂)).disc.core uv.2} else ∅
      let P_T_dp : Set M := ⋃ t : Fin N_T, (fun uv : ClosedD2 × ClosedD2 => (H.topCap0 (T_idx t)).disc.core uv.1) ''
        (H.topCap0 (T_idx t)).disc.doublePoints
      let P_T_cr : Set M := ⋃ t₁ : Fin N_T, ⋃ t₂ : Fin N_T, if t₁ ≠ t₂ then
        (fun uv : ClosedD2 × ClosedD2 => (H.topCap0 (T_idx t₁)).disc.core uv.1) ''
          {uv : ClosedD2 × ClosedD2 | (H.topCap0 (T_idx t₁)).disc.core uv.1 = (H.topCap0 (T_idx t₂)).disc.core uv.2} else ∅
      let P_BT : Set M := ⋃ k : Fin N_B, ⋃ t : Fin N_T,
        (fun uv : ClosedD2 × ClosedD2 => (H.M_B0 (B_idx k)).disc.core uv.2) ''
          {uv : ClosedD2 × ClosedD2 | (H.topCap0 (T_idx t)).disc.core uv.1 = (H.M_B0 (B_idx k)).disc.core uv.2}
      let P_W_dp : Set M := ⋃ a : Fin N_W, (fun pq : Euc 2 × Euc 2 => (W_prev a).wCore pq.1) ''
        {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
          (W_prev a).wCore pq.1 = (W_prev a).wCore pq.2}
      let P_W_cr : Set M := ⋃ a₁ : Fin N_W, ⋃ a₂ : Fin N_W, if a₁ ≠ a₂ then
        (fun pq : Euc 2 × Euc 2 => (W_prev a₁).wCore pq.1) ''
          {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
            (W_prev a₁).wCore pq.1 = (W_prev a₂).wCore pq.2} else ∅
      let P_WB : Set M := ⋃ a : Fin N_W, ⋃ k : Fin N_B,
        (fun pv : Euc 2 × ClosedD2 => (W_prev a).wCore pv.1) ''
          {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ (W_prev a).wCore pv.1 = (H.M_B0 (B_idx k)).disc.core pv.2}
      let P_WT : Set M := ⋃ a : Fin N_W, ⋃ t : Fin N_T,
        (fun pu : Euc 2 × ClosedD2 => (W_prev a).wCore pu.1) ''
          {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (W_prev a).wCore pu.1 = (H.topCap0 (T_idx t)).disc.core pu.2}
      let P_WQ : Set M := ⋃ a : Fin N_W, ⋃ q : Fin N_Q,
        (W_prev a).wCore '' {p ∈ parabLens2D | (W_prev a).wCore p ∈ Set.range (Qv.Q.S.whitney (Q_idx q)).core}
      let P_bad : Set M := P_B_dp ∪ P_B_cr ∪ P_T_dp ∪ P_T_cr ∪ P_BT ∪ P_W_dp ∪ P_W_cr ∪ P_WB ∪ P_WT ∪ P_WQ
      have hPbad_fin : P_bad.Finite := by
        refine (((((((((Set.finite_iUnion fun k => (H.hMB0_finDP (B_idx k)).image _).union
          (Set.finite_iUnion fun k₁ => Set.finite_iUnion fun k₂ => by
            by_cases hne : k₁ ≠ k₂
            · rw [ite_eq_left hne]; exact (H.hMB0_finCross (B_idx k₁) (B_idx k₂) (fun h => hne (hB_inj h))).image _
            · rw [ite_eq_right hne]; exact Set.finite_empty)).union
          (Set.finite_iUnion fun t => (H.hTop0_finDP (T_idx t)).image _)).union
          (Set.finite_iUnion fun t₁ => Set.finite_iUnion fun t₂ => by
            by_cases hne : t₁ ≠ t₂
            · rw [ite_eq_left hne]; exact (H.hTop0_finCross (T_idx t₁) (T_idx t₂) (fun h => hne (hT_inj h))).image _
            · rw [ite_eq_right hne]; exact Set.finite_empty)).union
          (Set.finite_iUnion fun k => Set.finite_iUnion fun t => (H.hBT_finCross (B_idx k) (T_idx t)).image _)).union
          (Set.finite_iUnion fun a => (W_prev a).core_finite_dp.image _)).union
          (Set.finite_iUnion fun a₁ => Set.finite_iUnion fun a₂ => by
            by_cases hne : a₁ ≠ a₂
            · rw [ite_eq_left hne]
              exact (st.hFin_cross (W_idx a₁) (hW_lt a₁) (W_idx a₂) (hW_lt a₂) (fun h => hne (hW_inj h))).image _
            · rw [ite_eq_right hne]; exact Set.finite_empty)).union
          (Set.finite_iUnion fun a => Set.finite_iUnion fun k => (st.hFin_MB (W_idx a) (hW_lt a) (B_idx k)).image _)).union
          (Set.finite_iUnion fun a => Set.finite_iUnion fun t => (st.hFin_top (W_idx a) (hW_lt a) (T_idx t)).image _)).union
          (Set.finite_iUnion fun a => Set.finite_iUnion fun q => (st.hFin_whit (W_idx a) (hW_lt a) (Q_idx q)).image _)
      -- Check `hW_off_bdry`: every `W_prev a` avoids `H.Φ_col i₀ '' parabLensBdry4D`:
      have hW_off_bdry : ∀ a : Fin N_W, Disjoint ((W_prev a).wCore '' parabLens2D) (H.Φ_col i₀ '' parabLensBdry4D) := by
        intro a; rw [Set.disjoint_left]
        rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, hEq⟩
        by_cases hq_int : q ∈ parabLensInt2D
        · rcases hz with ⟨hz0, hz3, hzs, hzy | hzy⟩
          · have hzF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
              ext k; fin_cases k <;> [exact hz0; rfl; exact hzy; exact hz3]
            rw [hzF] at hEq
            exact st.hOff_Farc (W_idx a) (hW_lt a) i₀ q hq_int (z 1) (by linarith [hδQ0 i₀]) hEq.symm
          · have hzG : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
              ext k; fin_cases k <;> [exact hz0; rfl; exact hzy; exact hz3]
            rw [hzG] at hEq
            exact st.hOff_Garc (W_idx a) (hW_lt a) i₀ q hq_int (z 1) (by linarith [hδQ0 i₀]) hEq.symm
        · have hqb : q ∈ parabLensBdry2D := by
            refine ⟨hq.1, ?_⟩
            by_contra hnor; push Not at hnor
            have hs1 : |q 0| < 1 := lt_of_le_of_ne hq.1 fun heq1 => by
              have hsq : q 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
              exact hnor.1 (by linarith [hq.2.1, hq.2.2])
            exact hq_int ⟨hs1, lt_of_le_of_ne hq.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hq.2.2 hnor.2⟩
          have h4q : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hqb.1, hqb.2⟩
          have hbd_a : (W_prev a).wCore q ∈ H.Φ_col (W_idx a) '' Metric.thickening (ρ_Q (W_idx a)) parabLensBdry4D := by
            apply st.hCol_sub (W_idx a) (hW_lt a)
            refine ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], Metric.self_subset_thickening (st.hρ0 (W_idx a) (hW_lt a)) _ h4q, ?_⟩
            have heq := (W_prev a).eq_topTwist_near_bdry _ (Metric.self_subset_thickening (W_prev a).hrtop_pos _ h4q)
            rw [topTwistDiffeo_fixes_parabLensBdry4D _ h4q] at heq; exact heq.symm
          have hne_ai : W_idx a ≠ i₀ := fun h => by have := hW_lt a; rw [h, hi₀] at this; exact lt_irrefl _ this
          exact Set.disjoint_left.mp (hCol_bdry_pw_Q hne_ai) hbd_a
            ⟨z, Metric.self_subset_thickening (hρQ0 i₀) _ hz, hEq⟩
      -- Check `hKext_cpt`, `hcext_sm`, `hcext_off_bdry`:
      have hKext_cpt : ∀ c_i, IsCompact (K_ext c_i) := fun c_i => by
        dsimp only [K_ext]
        have hIcc : ∀ R : ℝ, IsCompact ({s : Euc 1 | |s 0| ≤ R} : Set (Euc 1)) := fun R => by
          have heq : ({s : Euc 1 | |s 0| ≤ R} : Set (Euc 1)) =
              (fun t : ℝ => WithLp.toLp 2 ![t]) '' Set.Icc (-R) R := by
            ext s; constructor
            · intro hs; refine ⟨s 0, abs_le.mp hs, ?_⟩; ext k; fin_cases k; rfl
            · rintro ⟨t, ht, rfl⟩; change |t| ≤ R; exact abs_le.mpr ht
          rw [heq]
          exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
            (continuous_pi fun k => by fin_cases k; exact continuous_id))
        cases eCext c_i <;> exact hIcc _
      have hcext_sm : ∀ c_i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve_ext c_i) := fun c_i => by
        dsimp only [curve_ext]
        cases eCext c_i with
        | inl c =>
          have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => (WithLp.toLp 2 ![s 0, (0 : ℝ)] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
              fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff; exact contDiff_const])
          exact (swarmW03_contMDiff_discCoreMap4D _).comp ((H.hφF_cd (C_idx c)).comp h1).contMDiff
        | inr c =>
          have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => (WithLp.toLp 2 ![(0 : ℝ), s 0] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
              fin_cases k <;> [exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff])
          exact (swarmW03_contMDiff_discCoreMap4D _).comp ((H.hφG_cd (C_idx c)).comp h1).contMDiff
      have hcext_off_bdry : ∀ c_i, Disjoint (curve_ext c_i '' K_ext c_i) (H.Φ_col i₀ '' parabLensBdry4D) := fun c_i => by
        rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, hEq⟩
        dsimp only [curve_ext, K_ext] at hs hEq ⊢
        cases hc : eCext c_i with
        | inl c =>
          rw [hc] at hs hEq
          have hΦ := hΦ_sheetF_Q (C_idx c) (s 0) 0 hs (by simp [(hδQ0 (C_idx c)).le])
          have hmem_c : H.Φ_col (C_idx c) (parabSheetF (WithLp.toLp 2 ![s 0, 0])) ∈
              H.Φ_col (C_idx c) '' Metric.thickening (ρ_Q (C_idx c)) parabLensBdry4D :=
            ⟨_, v6_parabSheetF_mem_thickening (hρQ1 _) (hδQ0 _) (hδQ_lt _) hs (by simp [(hδQ0 _).le]), rfl⟩
          rw [hΦ] at hmem_c
          exact Set.disjoint_left.mp (hCol_bdry_pw_Q (hC_ne c)) hmem_c
            ⟨z, Metric.self_subset_thickening (hρQ0 i₀) _ hz, hEq⟩
        | inr c =>
          rw [hc] at hs hEq
          have hΦ := hΦ_sheetG_Q (C_idx c) 0 (s 0) hs (by simp [(hδQ0 (C_idx c)).le])
          have hmem_c : H.Φ_col (C_idx c) (parabSheetG (WithLp.toLp 2 ![0, s 0])) ∈
              H.Φ_col (C_idx c) '' Metric.thickening (ρ_Q (C_idx c)) parabLensBdry4D :=
            ⟨_, v6_parabSheetG_mem_thickening (hρQ1 _) (hδQ0 _) (hδQ_lt _) hs (by simp [(hδQ0 _).le]), rfl⟩
          rw [hΦ] at hmem_c
          exact Set.disjoint_left.mp (hCol_bdry_pw_Q (hC_ne c)) hmem_c
            ⟨z, Metric.self_subset_thickening (hρQ0 i₀) _ hz, hEq⟩
      -- Check `hf_disj_noW` and `hKMB_cov`:
      have hf_disj_noW : Disjoint (H.f_core i₀ '' parabLens2D) (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) := by
        rw [Set.disjoint_left]; rintro y hy ((hO | hB) | hC)
        · exact Set.disjoint_left.mp (H.hf_disj_obs i₀) hy hO
        · obtain ⟨l, (hS1 | hGA) | hGB⟩ := Set.mem_iUnion.mp hB
          · exact Set.disjoint_left.mp (H.hf_disj_stage1 i₀ l) hy hS1
          · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hGA
            exact Set.disjoint_left.mp (H.hf_disj_s2Body i₀ l j) hy (Or.inl hj)
          · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hGB
            exact Set.disjoint_left.mp (H.hf_disj_s2Body i₀ l j) hy (Or.inr hj)
        · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hC
          exact Set.disjoint_left.mp (H.hf_disj_collar i₀ l) hy hl
      have hKMB_cov : v6StepDKMB Qv H.M_B0 ∩ {y : M | dist (r (H.p₀ i₀)) (r y) < (9 / 20 : ℝ) * η_r2W (r (H.p₀ i₀))} ⊆
          ⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1 := by
        rintro y ⟨hMB, hsh⟩
        rcases Set.mem_iUnion.mp hMB with ⟨k, v, rfl⟩
        have hk_fin : k ∈ B_fin := Finset.mem_insert_of_mem <|
          (hMB0_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
            ⟨(H.M_B0 k).disc.core v, (H.M_B0 k).disc.range_core_subset ⟨v, rfl⟩,
              show dist (r (H.p₀ i₀)) (r ((H.M_B0 k).disc.core v)) ≤ _ from le_of_lt hsh⟩
        let kb : Fin N_B := eB.symm ⟨k, hk_fin⟩
        have hkb : B_idx kb = k := by simp [B_idx, kb]
        exact Set.mem_iUnion.mpr ⟨kb, v.1, v.2, by dsimp only [B_surf]; rw [hkb, discCoreMap4D_eq_core]⟩
      -- Call `v6attack_single_step_finWhitney_4d` (`03D2D2`)!
      obtain ⟨ρ_new, Φ_new, W_new, hρn0, hρn1, hΦn_inj, hΦn_sm, hΦn_bij, hColn_sub, hShelln,
          hFn_eq, hGn_eq, hSlopen, hPbadn, hCextn, hFarcn, hGarcn,
          hFinBn, hTrBn, hFinTn, hTrTn, hFinWn, hTrWn, hFinQn⟩ :=
        v6attack_single_step_finWhitney_4d P.continuous_r
          (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) ≤ 1 / 12)
          (by norm_num : 2 * (9 / 20 : ℝ) + (9 / 20) * (1 / 12) ≤ 1) hη_lip
          hNoW_cl hKbB_cl hKMB_cl (hρQ0 i₀) (hρQ_lt i₀) (H.hρc1 i₀)
          (H.hΦ_sm i₀) (H.hΦ_inj i₀) (H.hΦ_bij i₀)
          (H.hφF_cd i₀) (H.hφG_cd i₀) (H.hφG_inv i₀) (hδQ0 i₀) (hδQ_lt i₀)
          (hφF_ball_Q i₀) (hφG_ball_Q i₀) (H.hf_cont i₀) (H.hf_bdry i₀) hf_disj_noW (H.hf_shell i₀)
          (H.hf_vert_corridor i₀)
          k_self (fun k => swarmW03_contMDiff_discCoreMap4D (H.M_B0 (B_idx k)).disc)
          (fun k v hv1 => Or.inl (Or.inl (hMB_outer_obs (B_idx k) v (by linarith) hv1.le)))
          hKMB_cov
          (fun s t hs ht => by dsimp only [B_surf]; rw [hk_self]; exact hΦ_sheetF_Q i₀ s t hs ht)
          (fun k v hv s t hs ht hEq => by
            rw [discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEq
            obtain ⟨hk, hv'⟩ := H.hF_strip_clean i₀ (B_idx k) ⟨v, hv⟩ s t
              (by linarith [hδQ_le i₀]) (le_trans ht (hδQ_le i₀)) hEq
            exact ⟨hB_inj (hk.trans hk_self.symm), hv'⟩)
          (fun k v hv s hs => hG_arc_off_B i₀ (B_idx k) v hv s hs)
          t_self (fun t => swarmW03_contMDiff_discCoreMap4D (H.topCap0 (T_idx t)).disc)
          (fun t u hu1 => hTop_bdy_obs_noW (T_idx t) u hu1)
          (H.topCap0 (H.topIdx i₀)).disc (by rw [ht_self])
          (fun t' s hs ht' => by dsimp only [T_surf]; rw [ht_self]; exact hΦ_sheetG_Q i₀ t' s hs ht')
          (fun t u hu t' s hs ht' hEq => by
            rw [discCoreMap4D_eq_core _ ⟨u, hu⟩] at hEq
            obtain ⟨ht_eq, hu'⟩ := H.hG_strip_clean_all i₀ (T_idx t) ⟨u, hu⟩ t' s
              (by linarith [hδQ_le i₀]) (le_trans ht' (hδQ_le i₀)) hEq
            exact ⟨hT_inj (ht_eq.trans ht_self.symm), hu'⟩)
          (fun t u hu s hs => hF_arc_off_T i₀ (T_idx t) u hu s hs)
          W_prev hW_off_bdry hKext_cpt hcext_sm hcext_off_bdry
          -- `Q_surf` hypotheses:
          (fun q => swarmW03_contMDiff_discCoreMap4D (Qv.Q.S.whitney (Q_idx q)))
          (fun q => Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ hcol => by
            rw [discCoreMap4D_eq_core _ ⟨w, hw⟩] at hEq
            exact Set.disjoint_left.mp (hCol_cth_disj_W i₀) hcol (Set.mem_iUnion.mpr ⟨Q_idx q, ⟨⟨w, hw⟩, hEq⟩⟩))
          (fun q => Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ hMB => by
            rw [discCoreMap4D_eq_core _ ⟨w, hw⟩] at hEq
            rcases Set.mem_iUnion.mp hMB with ⟨k, v, hv⟩
            exact Set.disjoint_left.mp (H.hMB0_whitney k (Q_idx q)) ⟨v, hv⟩ ⟨⟨w, hw⟩, hEq⟩)
          (fun q k => Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ ⟨v, hv, hEqB⟩ => by
            rw [discCoreMap4D_eq_core _ ⟨w, hw⟩] at hEq
            rw [discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEqB
            exact Set.disjoint_left.mp (H.hMB0_whitney (B_idx k) (Q_idx q)) ⟨⟨v, hv⟩, hEqB⟩ ⟨⟨w, hw⟩, hEq⟩)
          hPbad_fin
          -- 10 `hPbad_*` proofs + `hPbad_only`:
          (fun k v₁ hv₁ v₂ hv₂ hne hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion.mpr ⟨k, (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩),
              ⟨fun h => hne (congrArg Subtype.val h), by
                rw [← discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩, ← discCoreMap4D_eq_core _ ⟨v₂, hv₂⟩]; exact hEq⟩,
              (discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩).symm⟩))))))))))
          (fun k₁ k₂ hne v₁ hv₁ v₂ hv₂ hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨k₂, by
              rw [ite_eq_left hne]
              exact ⟨(⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩), by
                show (H.M_B0 (B_idx k₁)).disc.core ⟨v₁, hv₁⟩ = (H.M_B0 (B_idx k₂)).disc.core ⟨v₂, hv₂⟩
                rw [← discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩, ← discCoreMap4D_eq_core _ ⟨v₂, hv₂⟩]; exact hEq,
                (discCoreMap4D_eq_core _ ⟨v₁, hv₁⟩).symm⟩⟩⟩))))))))))
          (fun t u₁ hu₁ u₂ hu₂ hne hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨t, (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩),
              ⟨fun h => hne (congrArg Subtype.val h), by
                rw [← discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩, ← discCoreMap4D_eq_core _ ⟨u₂, hu₂⟩]; exact hEq⟩,
              (discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩).symm⟩)))))))))
          (fun t₁ t₂ hne u₁ hu₁ u₂ hu₂ hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨t₁, Set.mem_iUnion.mpr ⟨t₂, by
              rw [ite_eq_left hne]
              exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), by
                show (H.topCap0 (T_idx t₁)).disc.core ⟨u₁, hu₁⟩ = (H.topCap0 (T_idx t₂)).disc.core ⟨u₂, hu₂⟩
                rw [← discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩, ← discCoreMap4D_eq_core _ ⟨u₂, hu₂⟩]; exact hEq,
                (discCoreMap4D_eq_core _ ⟨u₁, hu₁⟩).symm⟩⟩⟩))))))))
          (fun k t v hv u hu hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨t, (⟨u, hu⟩, ⟨v, hv⟩), by
              show (H.topCap0 (T_idx t)).disc.core ⟨u, hu⟩ = (H.M_B0 (B_idx k)).disc.core ⟨v, hv⟩
              rw [← discCoreMap4D_eq_core _ ⟨u, hu⟩, ← discCoreMap4D_eq_core _ ⟨v, hv⟩]; exact hEq.symm,
              (discCoreMap4D_eq_core _ ⟨v, hv⟩).symm⟩⟩)))))))
          (fun a q₁ hq₁ q₂ hq₂ hne hEq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a, (q₁, q₂), ⟨hq₁, hq₂, hne, hEq⟩, rfl⟩))))))
          (fun a₁ a₂ hne q₁ hq₁ q₂ hq₂ hEq => Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a₁, Set.mem_iUnion.mpr ⟨a₂, by
              rw [ite_eq_left hne]; exact ⟨(q₁, q₂), ⟨hq₁, hq₂, hEq⟩, rfl⟩⟩⟩)))))
          (fun a k q hq v hv hEq => Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨k, (q, ⟨v, hv⟩),
              ⟨hq, by rw [← discCoreMap4D_eq_core _ ⟨v, hv⟩]; exact hEq⟩, rfl⟩⟩))))
          (fun a t q hq u hu hEq => Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨t, (q, ⟨u, hu⟩),
              ⟨hq, by rw [← discCoreMap4D_eq_core _ ⟨u, hu⟩]; exact hEq⟩, rfl⟩⟩)))
          (fun a q p hp w hw hEq => Or.inr
            (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨q, p,
              ⟨hp, ⟨⟨w, hw⟩, (discCoreMap4D_eq_core _ ⟨w, hw⟩).symm.trans hEq.symm⟩⟩, rfl⟩⟩))
          (fun y hy => by
            rcases hy with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
            · obtain ⟨k, ⟨v₁, v₂⟩, ⟨hne, hEq⟩, rfl⟩ := Set.mem_iUnion.mp h1
              exact Or.inl ⟨k, v₁.1, v₁.2, v₂.1, v₂.2, fun h => hne (Subtype.ext h),
                discCoreMap4D_eq_core _ v₁, (discCoreMap4D_eq_core _ v₂).trans hEq.symm⟩
            · obtain ⟨k₁, h1'⟩ := Set.mem_iUnion.mp h2
              obtain ⟨k₂, h2'⟩ := Set.mem_iUnion.mp h1'
              by_cases hne : k₁ ≠ k₂
              · rw [ite_eq_left hne] at h2'
                obtain ⟨⟨v₁, v₂⟩, hEq, rfl⟩ := h2'
                exact Or.inr (Or.inl ⟨k₁, k₂, hne, v₁.1, v₁.2, v₂.1, v₂.2,
                  discCoreMap4D_eq_core _ v₁, (discCoreMap4D_eq_core _ v₂).trans hEq.symm⟩)
              · rw [ite_eq_right hne] at h2'; exact h2'.elim
            · obtain ⟨t, ⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩ := Set.mem_iUnion.mp h3
              exact Or.inr (Or.inr (Or.inl ⟨t, u₁.1, u₁.2, u₂.1, u₂.2, fun h => hne (Subtype.ext h),
                discCoreMap4D_eq_core _ u₁, (discCoreMap4D_eq_core _ u₂).trans hEq.symm⟩))
            · obtain ⟨t₁, h1'⟩ := Set.mem_iUnion.mp h4
              obtain ⟨t₂, h2'⟩ := Set.mem_iUnion.mp h1'
              by_cases hne : t₁ ≠ t₂
              · rw [ite_eq_left hne] at h2'
                obtain ⟨⟨u₁, u₂⟩, hEq, rfl⟩ := h2'
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t₁, t₂, hne, u₁.1, u₁.2, u₂.1, u₂.2,
                  discCoreMap4D_eq_core _ u₁, (discCoreMap4D_eq_core _ u₂).trans hEq.symm⟩)))
              · rw [ite_eq_right hne] at h2'; exact h2'.elim
            · obtain ⟨k, h1'⟩ := Set.mem_iUnion.mp h5
              obtain ⟨t, ⟨u, v⟩, hEq, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, t, v.1, v.2, u.1, u.2,
                discCoreMap4D_eq_core _ v, (discCoreMap4D_eq_core _ u).trans hEq⟩))))
            · obtain ⟨a, ⟨q₁, _⟩, ⟨hq₁, _, _, _⟩, rfl⟩ := Set.mem_iUnion.mp h6
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q₁, hq₁, rfl⟩))))
            · obtain ⟨a₁, h1'⟩ := Set.mem_iUnion.mp h7
              obtain ⟨a₂, h2'⟩ := Set.mem_iUnion.mp h1'
              by_cases hne : a₁ ≠ a₂
              · rw [ite_eq_left hne] at h2'
                obtain ⟨⟨q₁, _⟩, ⟨hq₁, _, _⟩, rfl⟩ := h2'
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, q₁, hq₁, rfl⟩))))
              · rw [ite_eq_right hne] at h2'; exact h2'.elim
            · obtain ⟨a, h1'⟩ := Set.mem_iUnion.mp h8
              obtain ⟨k, ⟨q, _⟩, ⟨hq, _⟩, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, parabLensInt2D_subset_parabLens2D hq, rfl⟩))))
            · obtain ⟨a, h1'⟩ := Set.mem_iUnion.mp h9
              obtain ⟨t, ⟨q, _⟩, ⟨hq, _⟩, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, parabLensInt2D_subset_parabLens2D hq, rfl⟩))))
            · obtain ⟨a, h1'⟩ := Set.mem_iUnion.mp h10
              obtain ⟨q, p, ⟨hp, _⟩, rfl⟩ := Set.mem_iUnion.mp h1'
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, p, hp, rfl⟩)))))
      -- Useful membership helpers for `W_new` inside `Shell` and indexing into `B_fin`/`T_fin`/`W_fin`/`Q_fin`/`C_fin`:
      have hWn_shell : ∀ p ∈ parabLens2D, W_new.wCore p ∈ Shell := fun p hp =>
        (hShelln _ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening W_new.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩).le
      have hB_of_hit : ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLens2D →
          W_new.wCore p = (H.M_B0 k).disc.core v → ∃ kb : Fin N_B, B_idx kb = k := fun k p v hp hEq => by
        have hmem_fin : k ∈ B_fin := Finset.mem_insert_of_mem <|
          (hMB0_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
            ⟨W_new.wCore p, (H.M_B0 k).disc.range_core_subset ⟨v, hEq.symm⟩, hWn_shell p hp⟩
        exact ⟨eB.symm ⟨k, hmem_fin⟩, by simp [B_idx]⟩
      have hT_of_hit : ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLens2D →
          W_new.wCore p = (H.topCap0 t).disc.core u → ∃ tb : Fin N_T, T_idx tb = t := fun t p u hp hEq => by
        have hmem_fin : t ∈ T_fin := Finset.mem_insert_of_mem <|
          (hTop_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
            ⟨W_new.wCore p, (H.topCap0 t).disc.range_core_subset ⟨u, hEq.symm⟩, hWn_shell p hp⟩
        exact ⟨eT.symm ⟨t, hmem_fin⟩, by simp [T_idx]⟩
      let aOf (j : H.Idx) (hj : e j < n) : Fin N_W := eW.symm ⟨j, hWset_fin.mem_toFinset.mpr hj⟩
      have hW_idx_aOf : ∀ j (hj : e j < n), W_idx (aOf j hj) = j := fun j hj => by simp [W_idx, aOf]
      have hW_prev_aOf_wCore : ∀ j (hj : e j < n), (W_prev (aOf j hj)).wCore = (st.W' j hj).wCore := fun j hj => by
        have hEq : W_idx (aOf j hj) = j := hW_idx_aOf j hj
        dsimp only [W_prev]
        generalize hW_lt (aOf j hj) = h1
        revert h1; rw [hEq]; intro h1; rfl
      -- Per-`i₀` invariants for `W_new`:
      have hOff_Farc_i0 : ∀ j : H.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_Q j →
          W_new.wCore p ≠ H.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0])) := by
        intro j p hp s hs hEq
        by_cases hji : j = i₀
        · subst hji; exact hFarcn p hp s hs hEq
        · have hmemC : j ∈ C_fin := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ <|
            (hFarc_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨W_new.wCore p, ⟨s, abs_le.mp hs, hEq.symm⟩,
                hWn_shell p (parabLensInt2D_subset_parabLens2D hp)⟩, hji⟩
          let c : Fin N_C := eC0.symm ⟨j, hmemC⟩
          have hc : C_idx c = j := by simp [C_idx, c]
          let c_i : Fin (Fintype.card C_ext_type) := eCext.symm (Sum.inl c)
          let s1 : Euc 1 := WithLp.toLp 2 ![s]
          have hs1 : s1 ∈ K_ext c_i := by
            dsimp only [K_ext, c_i, s1]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]; exact hs
          have hce : curve_ext c_i s1 = H.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0])) := by
            dsimp only [curve_ext, c_i, s1]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]
            exact (hΦ_sheetF_Q j s 0 hs (by simp [(hδQ0 j).le])).symm
          exact hCextn c_i p hp s1 hs1 (hEq.trans hce.symm)
      have hOff_Garc_i0 : ∀ j : H.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_Q j →
          W_new.wCore p ≠ H.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s])) := by
        intro j p hp s hs hEq
        by_cases hji : j = i₀
        · subst hji; exact hGarcn p hp s hs hEq
        · have hmemC : j ∈ C_fin := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ <|
            (hGarc_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨W_new.wCore p, ⟨s, abs_le.mp hs, hEq.symm⟩,
                hWn_shell p (parabLensInt2D_subset_parabLens2D hp)⟩, hji⟩
          let c : Fin N_C := eC0.symm ⟨j, hmemC⟩
          have hc : C_idx c = j := by simp [C_idx, c]
          let c_i : Fin (Fintype.card C_ext_type) := eCext.symm (Sum.inr c)
          let s1 : Euc 1 := WithLp.toLp 2 ![s]
          have hs1 : s1 ∈ K_ext c_i := by
            dsimp only [K_ext, c_i, s1]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]; exact hs
          have hce : curve_ext c_i s1 = H.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s])) := by
            dsimp only [curve_ext, c_i, s1]; rw [Equiv.apply_symm_apply]; dsimp only; rw [hc]
            exact (hΦ_sheetG_Q j 0 s hs (by simp [(hδQ0 j).le])).symm
          exact hCextn c_i p hp s1 hs1 (hEq.trans hce.symm)
      have hFin_MB_i0 : ∀ k : Qv.Q.S.κ,
          {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ W_new.wCore pv.1 = (H.M_B0 k).disc.core pv.2}.Finite := fun k => by
        by_cases hk : k ∈ B_fin
        · let kb : Fin N_B := eB.symm ⟨k, hk⟩
          have hkb : B_idx kb = k := by simp [B_idx, kb]
          refine ((hFinBn kb).preimage (f := Prod.map id Subtype.val)
            (Function.Injective.prodMap Function.injective_id Subtype.val_injective).injOn).subset ?_
          rintro ⟨p, v⟩ ⟨hp, hEq⟩
          refine ⟨hp, v.2, ?_⟩
          dsimp only [Prod.map, id]; rw [hkb, discCoreMap4D_eq_core]; exact hEq
        · refine Set.finite_empty.subset ?_
          rintro ⟨p, v⟩ ⟨hp, hEq⟩
          obtain ⟨kb, hkb⟩ := hB_of_hit k p v (parabLensInt2D_subset_parabLens2D hp) hEq
          exact hk (hkb ▸ (eB kb).2)
      have hTr_MB_i0 : ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.M_B0 k).disc.core v →
            IsManifoldTransverseAt 4 W_new.wCore (discCoreMap4D (H.M_B0 k).disc) p v.1 := by
        intro k p v hp hEq
        obtain ⟨kb, hkb⟩ := hB_of_hit k p v (parabLensInt2D_subset_parabLens2D hp) hEq
        have h := (hTrBn kb p hp v.1 v.2 (by rw [hkb, discCoreMap4D_eq_core]; exact hEq)).1
        rwa [hkb] at h
      have hNoDP_W_MB_i0 : ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.M_B0 k).disc.core v →
            ∀ p' ∈ parabLens2D, p' ≠ p → W_new.wCore p' ≠ W_new.wCore p := by
        intro k p v hp hEq
        obtain ⟨kb, hkb⟩ := hB_of_hit k p v (parabLensInt2D_subset_parabLens2D hp) hEq
        exact (hTrBn kb p hp v.1 v.2 (by rw [hkb, discCoreMap4D_eq_core]; exact hEq)).2
      have hNoDP_MB_MB_i0 : ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.M_B0 k).disc.core v →
            ∀ v' : ClosedD2, (H.M_B0 k).disc.core v' = W_new.wCore p → v' = v := by
        intro k p v hp hEq v' hv'
        by_contra hne
        obtain ⟨kb, hkb⟩ := hB_of_hit k p v (parabLensInt2D_subset_parabLens2D hp) hEq
        have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Set.mem_iUnion.mpr ⟨kb, (v, v'), ⟨fun h => hne h.symm, by rw [hkb, ← hEq, hv']⟩,
            by dsimp only; rw [hkb, ← hEq]⟩)))))))))
        exact hPbadn p hp hmem
      have hNoTop_MB_i0 : ∀ k t (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.M_B0 k).disc.core v → W_new.wCore p ∉ Set.range (H.topCap0 t).disc.core := by
        rintro k t p v hp hEq ⟨u, hu⟩
        obtain ⟨kb, hkb⟩ := hB_of_hit k p v (parabLensInt2D_subset_parabLens2D hp) hEq
        obtain ⟨tb, htb⟩ := hT_of_hit t p u (parabLensInt2D_subset_parabLens2D hp) hu.symm
        have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨kb, Set.mem_iUnion.mpr ⟨tb, (u, v),
            by show (H.topCap0 (T_idx tb)).disc.core u = (H.M_B0 (B_idx kb)).disc.core v; rw [hkb, htb, hu, hEq],
            by dsimp only; rw [hkb, ← hEq]⟩⟩))))))
        exact hPbadn p hp hmem
      have hFin_top_i0 : ∀ t : Extra05TopCapIdx S2_r1,
          {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ W_new.wCore pu.1 = (H.topCap0 t).disc.core pu.2}.Finite := fun t => by
        by_cases ht : t ∈ T_fin
        · let tb : Fin N_T := eT.symm ⟨t, ht⟩
          have htb : T_idx tb = t := by simp [T_idx, tb]
          refine ((hFinTn tb).preimage (f := Prod.map id Subtype.val)
            (Function.Injective.prodMap Function.injective_id Subtype.val_injective).injOn).subset ?_
          rintro ⟨p, u⟩ ⟨hp, hEq⟩
          refine ⟨hp, u.2, ?_⟩
          dsimp only [Prod.map, id]; rw [htb, discCoreMap4D_eq_core]; exact hEq
        · refine Set.finite_empty.subset ?_
          rintro ⟨p, u⟩ ⟨hp, hEq⟩
          obtain ⟨tb, htb⟩ := hT_of_hit t p u (parabLensInt2D_subset_parabLens2D hp) hEq
          exact ht (htb ▸ (eT tb).2)
      have hTr_top_i0 : ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.topCap0 t).disc.core u →
            IsManifoldTransverseAt 4 W_new.wCore (discCoreMap4D (H.topCap0 t).disc) p u.1 := by
        intro t p u hp hEq
        obtain ⟨tb, htb⟩ := hT_of_hit t p u (parabLensInt2D_subset_parabLens2D hp) hEq
        have h := (hTrTn tb p hp u.1 u.2 (by rw [htb, discCoreMap4D_eq_core]; exact hEq)).1
        rwa [htb] at h
      have hNoDP_W_top_i0 : ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.topCap0 t).disc.core u →
            ∀ p' ∈ parabLens2D, p' ≠ p → W_new.wCore p' ≠ W_new.wCore p := by
        intro t p u hp hEq
        obtain ⟨tb, htb⟩ := hT_of_hit t p u (parabLensInt2D_subset_parabLens2D hp) hEq
        exact (hTrTn tb p hp u.1 u.2 (by rw [htb, discCoreMap4D_eq_core]; exact hEq)).2
      have hNoDP_top_top_i0 : ∀ t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
          W_new.wCore p = (H.topCap0 t).disc.core u →
            ∀ u' : ClosedD2, (H.topCap0 t).disc.core u' = W_new.wCore p → u' = u := by
        intro t p u hp hEq u' hu'
        by_contra hne
        obtain ⟨tb, htb⟩ := hT_of_hit t p u (parabLensInt2D_subset_parabLens2D hp) hEq
        have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨tb, (u, u'), ⟨fun h => hne h.symm, by rw [htb, ← hEq, hu']⟩,
            by dsimp only; rw [htb, ← hEq]⟩))))))))
        exact hPbadn p hp hmem
      have hFin_whit_i0 : ∀ l : Qv.Q.S.κ,
          {p ∈ parabLens2D | W_new.wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite := fun l => by
        by_cases hl : l ∈ Q_fin
        · let ql : Fin N_Q := eQ.symm ⟨l, hl⟩
          have hql : Q_idx ql = l := by simp [Q_idx, ql]
          refine (hFinQn ql).subset ?_
          rintro p ⟨hp, w, hwEq⟩
          exact ⟨hp, w.1, w.2, by
            change discCoreMap4D (Qv.Q.S.whitney (Q_idx ql)) w.1 = W_new.wCore p
            rw [hql, discCoreMap4D_eq_core]; exact hwEq⟩
        · refine Set.finite_empty.subset ?_
          rintro p ⟨hp, w, hwEq⟩
          have hmem : l ∈ Q_fin :=
            (hWhit_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨W_new.wCore p, ⟨w, hwEq⟩, hWn_shell p hp⟩
          exact hl hmem
      -- Package `(ρ_ext, Φ_ext, W_ext)` into a non-dependent `PSigma`:
      let Pack := Σ' (ρ : ℝ) (Φ : Euc4 → M),
        FramedWhitneyDiscOnCollar4D r η_r2W (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) ρ Φ
      let pack_ext : ∀ j : H.Idx, e j < n + 1 → Pack := fun j _ =>
        if h : e j < n then ⟨st.ρ' j h, st.Φ' j h, st.W' j h⟩ else ⟨ρ_new, Φ_new, W_new⟩
      have hPack_pos : ∀ j (hj : e j < n + 1) (h : e j < n),
          pack_ext j hj = ⟨st.ρ' j h, st.Φ' j h, st.W' j h⟩ := fun j _ h => by
        dsimp only [pack_ext]; simp only [h, ↓reduceDIte]
      have hPack_neg : ∀ j (hj : e j < n + 1) (h : ¬ e j < n),
          pack_ext j hj = ⟨ρ_new, Φ_new, W_new⟩ := fun j _ h => by
        dsimp only [pack_ext]; simp only [h, ↓reduceDIte]
      have hEq_i0 : ∀ j, e j < n + 1 → ¬ e j < n → j = i₀ := fun j hj hnot =>
        he_inj ((le_antisymm (Nat.lt_succ_iff.mp hj) (not_lt.mp hnot)).trans hi₀.symm)
      refine ⟨{
        ρ' := fun j hj => (pack_ext j hj).1
        Φ' := fun j hj => (pack_ext j hj).2.1
        W' := fun j hj => (pack_ext j hj).2.2
        hρ0 := fun j hj => by by_cases h : e j < n; rw [hPack_pos j hj h]; exact st.hρ0 j h; rw [hPack_neg j hj h]; exact hρn0
        hρ1 := fun j hj => by by_cases h : e j < n; rw [hPack_pos j hj h]; exact st.hρ1 j h; rw [hPack_neg j hj h]; exact hρn1
        hΦ_inj := fun j hj => by by_cases h : e j < n; rw [hPack_pos j hj h]; exact st.hΦ_inj j h; rw [hPack_neg j hj h]; exact hΦn_inj
        hΦ_sm := fun j hj => by by_cases h : e j < n; rw [hPack_pos j hj h]; exact st.hΦ_sm j h; rw [hPack_neg j hj h]; exact hΦn_sm
        hΦ_bij := fun j hj => by by_cases h : e j < n; rw [hPack_pos j hj h]; exact st.hΦ_bij j h; rw [hPack_neg j hj h]; exact hΦn_bij
        hCol_sub := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hCol_sub j h
          · rw [hPack_neg j hj h, hEq_i0 j hj h]; exact hColn_sub
        hShell := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hShell j h
          · rw [hPack_neg j hj h, hEq_i0 j hj h]; exact hShelln
        hF_eq := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hF_eq j h
          · rw [hPack_neg j hj h, hEq_i0 j hj h]; exact hFn_eq
        hG_eq := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hG_eq j h
          · rw [hPack_neg j hj h, hEq_i0 j hj h]; exact hGn_eq
        hSlope := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hSlope j h
          · rw [hPack_neg j hj h]; exact hSlopen
        hOff_Farc := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hOff_Farc j h
          · rw [hPack_neg j hj h]; exact hOff_Farc_i0
        hOff_Garc := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hOff_Garc j h
          · rw [hPack_neg j hj h]; exact hOff_Garc_i0
        hFin_MB := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hFin_MB j h
          · rw [hPack_neg j hj h]; exact hFin_MB_i0
        hTr_MB := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hTr_MB j h
          · rw [hPack_neg j hj h]; exact hTr_MB_i0
        hNoDP_W_MB := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hNoDP_W_MB j h
          · rw [hPack_neg j hj h]; exact hNoDP_W_MB_i0
        hNoDP_MB_MB := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hNoDP_MB_MB j h
          · rw [hPack_neg j hj h]; exact hNoDP_MB_MB_i0
        hNoTop_MB := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hNoTop_MB j h
          · rw [hPack_neg j hj h]; exact hNoTop_MB_i0
        hFin_top := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hFin_top j h
          · rw [hPack_neg j hj h]; exact hFin_top_i0
        hTr_top := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hTr_top j h
          · rw [hPack_neg j hj h]; exact hTr_top_i0
        hNoDP_W_top := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hNoDP_W_top j h
          · rw [hPack_neg j hj h]; exact hNoDP_W_top_i0
        hNoDP_top_top := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hNoDP_top_top j h
          · rw [hPack_neg j hj h]; exact hNoDP_top_top_i0
        hFin_cross := fun i hi j hj hij => by
          by_cases hi' : e i < n <;> by_cases hj' : e j < n
          · rw [hPack_pos i hi hi', hPack_pos j hj hj']; exact st.hFin_cross i hi' j hj' hij
          · rw [hPack_pos i hi hi', hPack_neg j hj hj']
            have hsub : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
                (st.W' i hi').wCore pq.1 = W_new.wCore pq.2} =
                Prod.swap '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
                  W_new.wCore pq.1 = (W_prev (aOf i hi')).wCore pq.2} := by
              ext ⟨p, q⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
              constructor
              · rintro ⟨hp, hq, hEq⟩
                exact ⟨q, p, ⟨hq, hp, by rw [hW_prev_aOf_wCore i hi']; exact hEq.symm⟩, rfl, rfl⟩
              · rintro ⟨q', p', ⟨hq', hp', hEq⟩, rfl, rfl⟩
                exact ⟨hp', hq', by rw [← hW_prev_aOf_wCore i hi']; exact hEq.symm⟩
            dsimp only; rw [hsub]; exact (hFinWn (aOf i hi')).image _
          · rw [hPack_neg i hi hi', hPack_pos j hj hj']
            dsimp only; simpa only [← hW_prev_aOf_wCore j hj'] using hFinWn (aOf j hj')
          · exact absurd ((hEq_i0 i hi hi').trans (hEq_i0 j hj hj').symm) hij
        hCross_int := fun i hi j hj hij p hp q hq hEq => by
          by_cases hi' : e i < n <;> by_cases hj' : e j < n
          · rw [hPack_pos i hi hi', hPack_pos j hj hj'] at hEq
            exact st.hCross_int i hi' j hj' hij p hp q hq hEq
          · rw [hPack_pos i hi hi', hPack_neg j hj hj'] at hEq
            have h := hTrWn (aOf i hi') q hq p hp (by rw [hW_prev_aOf_wCore i hi']; exact hEq.symm)
            exact ⟨h.2.1, h.1⟩
          · rw [hPack_neg i hi hi', hPack_pos j hj hj'] at hEq
            have h := hTrWn (aOf j hj') p hp q hq (by rw [hW_prev_aOf_wCore j hj']; exact hEq)
            exact ⟨h.1, h.2.1⟩
          · exact absurd ((hEq_i0 i hi hi').trans (hEq_i0 j hj hj').symm) hij
        hTr_cross := fun i hi j hj hij p hp q hq => by
          by_cases hi' : e i < n <;> by_cases hj' : e j < n
          · rw [hPack_pos i hi hi', hPack_pos j hj hj']
            exact st.hTr_cross i hi' j hj' hij p hp q hq
          · rw [hPack_pos i hi hi', hPack_neg j hj hj']
            intro hEq
            have h := (hTrWn (aOf i hi') q hq p hp (by rw [hW_prev_aOf_wCore i hi']; exact hEq.symm)).2.2.1
            rw [hW_prev_aOf_wCore i hi'] at h
            exact s31c_fin_isManifoldTransverseAt_symm h hEq
          · rw [hPack_neg i hi hi', hPack_pos j hj hj']
            intro hEq
            have h := (hTrWn (aOf j hj') p hp q hq (by rw [hW_prev_aOf_wCore j hj']; exact hEq)).2.2.1
            rw [hW_prev_aOf_wCore j hj'] at h
            exact h hEq
          · exact absurd ((hEq_i0 i hi hi').trans (hEq_i0 j hj hj').symm) hij
        hNoDP_cross := fun i hi j hj hij p hp q hq hEq p' hp' hne hEq' => by
          by_cases hi' : e i < n <;> by_cases hj' : e j < n
          · rw [hPack_pos i hi hi'] at hEq hEq'; rw [hPack_pos j hj hj'] at hEq
            exact st.hNoDP_cross i hi' j hj' hij p hp q hq hEq p' hp' hne hEq'
          · rw [hPack_pos i hi hi'] at hEq hEq'; rw [hPack_neg j hj hj'] at hEq
            have hq_int : q ∈ parabLensInt2D :=
              (hTrWn (aOf i hi') q hq p hp (by rw [hW_prev_aOf_wCore i hi']; exact hEq.symm)).1
            have hmem : W_new.wCore q ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i hi', (p, p'),
                ⟨hp, hp', hne.symm, by rw [hW_prev_aOf_wCore i hi']; exact hEq'.symm⟩,
                by dsimp only; rw [hW_prev_aOf_wCore i hi']; exact hEq⟩)))))
            exact hPbadn q hq_int hmem
          · rw [hPack_neg i hi hi'] at hEq hEq'; rw [hPack_pos j hj hj'] at hEq
            exact (hTrWn (aOf j hj') p hp q hq (by rw [hW_prev_aOf_wCore j hj']; exact hEq)).2.2.2 p' hp' hne hEq'
          · exact absurd ((hEq_i0 i hi hi').trans (hEq_i0 j hj hj').symm) hij
        hNoMB_cross := fun i hi j hj hij k p v hp hEq => by
          by_cases hi' : e i < n <;> by_cases hj' : e j < n
          · rw [hPack_pos i hi hi'] at hEq ⊢; rw [hPack_pos j hj hj']
            exact st.hNoMB_cross i hi' j hj' hij k p v hp hEq
          · rw [hPack_pos i hi hi'] at hEq ⊢; rw [hPack_neg j hj hj']
            rintro ⟨q, hq, hEqW⟩
            have hq_int : q ∈ parabLensInt2D :=
              (hTrWn (aOf i hi') q hq p (parabLensInt2D_subset_parabLens2D hp)
                (by rw [hW_prev_aOf_wCore i hi']; exact hEqW)).1
            obtain ⟨kb, hkb⟩ := hB_of_hit k q v hq (hEqW.trans hEq)
            have hmem : W_new.wCore q ∈ P_bad := Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i hi', Set.mem_iUnion.mpr ⟨kb, (p, v),
                ⟨hp, by rw [hW_prev_aOf_wCore i hi', hkb]; exact hEq⟩,
                by dsimp only; rw [hW_prev_aOf_wCore i hi']; exact hEqW.symm⟩⟩)))
            exact hPbadn q hq_int hmem
          · rw [hPack_neg i hi hi'] at hEq ⊢; rw [hPack_pos j hj hj']
            rintro ⟨q, hq, hEqW⟩
            have hq_int : q ∈ parabLensInt2D :=
              (hTrWn (aOf j hj') p (parabLensInt2D_subset_parabLens2D hp) q hq
                (by rw [hW_prev_aOf_wCore j hj']; exact hEqW.symm)).2.1
            obtain ⟨kb, hkb⟩ := hB_of_hit k p v (parabLensInt2D_subset_parabLens2D hp) hEq
            have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf j hj', Set.mem_iUnion.mpr ⟨kb, (q, v),
                ⟨hq_int, by rw [hW_prev_aOf_wCore j hj', hkb, hEqW]; exact hEq⟩,
                by dsimp only; rw [hW_prev_aOf_wCore j hj']; exact hEqW⟩⟩)))
            exact hPbadn p hp hmem
          · exact absurd ((hEq_i0 i hi hi').trans (hEq_i0 j hj hj').symm) hij
        hNoTop_cross := fun i hi j hj hij t p u hp hEq => by
          by_cases hi' : e i < n <;> by_cases hj' : e j < n
          · rw [hPack_pos i hi hi'] at hEq ⊢; rw [hPack_pos j hj hj']
            exact st.hNoTop_cross i hi' j hj' hij t p u hp hEq
          · rw [hPack_pos i hi hi'] at hEq ⊢; rw [hPack_neg j hj hj']
            rintro ⟨q, hq, hEqW⟩
            have hq_int : q ∈ parabLensInt2D :=
              (hTrWn (aOf i hi') q hq p (parabLensInt2D_subset_parabLens2D hp)
                (by rw [hW_prev_aOf_wCore i hi']; exact hEqW)).1
            obtain ⟨tb, htb⟩ := hT_of_hit t q u hq (hEqW.trans hEq)
            have hmem : W_new.wCore q ∈ P_bad := Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i hi', Set.mem_iUnion.mpr ⟨tb, (p, u),
                ⟨hp, by rw [hW_prev_aOf_wCore i hi', htb]; exact hEq⟩,
                by dsimp only; rw [hW_prev_aOf_wCore i hi']; exact hEqW.symm⟩⟩))
            exact hPbadn q hq_int hmem
          · rw [hPack_neg i hi hi'] at hEq ⊢; rw [hPack_pos j hj hj']
            rintro ⟨q, hq, hEqW⟩
            have hq_int : q ∈ parabLensInt2D :=
              (hTrWn (aOf j hj') p (parabLensInt2D_subset_parabLens2D hp) q hq
                (by rw [hW_prev_aOf_wCore j hj']; exact hEqW.symm)).2.1
            obtain ⟨tb, htb⟩ := hT_of_hit t p u (parabLensInt2D_subset_parabLens2D hp) hEq
            have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf j hj', Set.mem_iUnion.mpr ⟨tb, (q, u),
                ⟨hq_int, by rw [hW_prev_aOf_wCore j hj', htb, hEqW]; exact hEq⟩,
                by dsimp only; rw [hW_prev_aOf_wCore j hj']; exact hEqW⟩⟩))
            exact hPbadn p hp hmem
          · exact absurd ((hEq_i0 i hi hi').trans (hEq_i0 j hj hj').symm) hij
        hCross_uniq := fun i hi p hp j₁ hj₁ q₁ j₂ hj₂ q₂ hne₁ hne₂ hq₁ hq₂ hEq₁ hEq₂ => by
          by_cases hi' : e i < n <;> by_cases h1' : e j₁ < n <;> by_cases h2' : e j₂ < n
          · rw [hPack_pos i hi hi'] at hEq₁ hEq₂; rw [hPack_pos j₁ hj₁ h1'] at hEq₁; rw [hPack_pos j₂ hj₂ h2'] at hEq₂
            exact st.hCross_uniq i hi' p hp j₁ h1' q₁ j₂ h2' q₂ hne₁ hne₂ hq₁ hq₂ hEq₁ hEq₂
          · rw [hPack_pos i hi hi'] at hEq₁ hEq₂; rw [hPack_pos j₁ hj₁ h1'] at hEq₁; rw [hPack_neg j₂ hj₂ h2'] at hEq₂
            exfalso
            have hq2_int : q₂ ∈ parabLensInt2D :=
              (hTrWn (aOf i hi') q₂ hq₂ p hp (by rw [hW_prev_aOf_wCore i hi']; exact hEq₂.symm)).1
            have hne_a : aOf i hi' ≠ aOf j₁ h1' := fun h => hne₁ ((hW_idx_aOf i hi').symm.trans ((congrArg W_idx h).trans (hW_idx_aOf j₁ h1'))).symm
            have hmem : W_new.wCore q₂ ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i hi', Set.mem_iUnion.mpr ⟨aOf j₁ h1', by
                rw [ite_eq_left hne_a]
                exact ⟨(p, q₁), ⟨hp, hq₁, by rw [hW_prev_aOf_wCore i hi', hW_prev_aOf_wCore j₁ h1']; exact hEq₁⟩,
                  by dsimp only; rw [hW_prev_aOf_wCore i hi']; exact hEq₂⟩⟩⟩))))
            exact hPbadn q₂ hq2_int hmem
          · rw [hPack_pos i hi hi'] at hEq₁ hEq₂; rw [hPack_neg j₁ hj₁ h1'] at hEq₁; rw [hPack_pos j₂ hj₂ h2'] at hEq₂
            exfalso
            have hq1_int : q₁ ∈ parabLensInt2D :=
              (hTrWn (aOf i hi') q₁ hq₁ p hp (by rw [hW_prev_aOf_wCore i hi']; exact hEq₁.symm)).1
            have hne_a : aOf i hi' ≠ aOf j₂ h2' := fun h => hne₂ ((hW_idx_aOf i hi').symm.trans ((congrArg W_idx h).trans (hW_idx_aOf j₂ h2'))).symm
            have hmem : W_new.wCore q₁ ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i hi', Set.mem_iUnion.mpr ⟨aOf j₂ h2', by
                rw [ite_eq_left hne_a]
                exact ⟨(p, q₂), ⟨hp, hq₂, by rw [hW_prev_aOf_wCore i hi', hW_prev_aOf_wCore j₂ h2']; exact hEq₂⟩,
                  by dsimp only; rw [hW_prev_aOf_wCore i hi']; exact hEq₁⟩⟩⟩))))
            exact hPbadn q₁ hq1_int hmem
          · rw [hPack_pos i hi hi'] at hEq₁ hEq₂; rw [hPack_neg j₁ hj₁ h1'] at hEq₁; rw [hPack_neg j₂ hj₂ h2'] at hEq₂
            refine ⟨(hEq_i0 j₁ hj₁ h1').trans (hEq_i0 j₂ hj₂ h2').symm, ?_⟩
            by_contra hqne
            exact (hTrWn (aOf i hi') q₁ hq₁ p hp (by rw [hW_prev_aOf_wCore i hi']; exact hEq₁.symm)).2.2.2
              q₂ hq₂ (Ne.symm hqne) (hEq₂.symm.trans hEq₁)
          · rw [hPack_neg i hi hi'] at hEq₁ hEq₂; rw [hPack_pos j₁ hj₁ h1'] at hEq₁; rw [hPack_pos j₂ hj₂ h2'] at hEq₂
            have hp_int : p ∈ parabLensInt2D :=
              (hTrWn (aOf j₁ h1') p hp q₁ hq₁ (by rw [hW_prev_aOf_wCore j₁ h1']; exact hEq₁)).1
            by_cases hj12 : j₁ = j₂
            · subst hj12
              refine ⟨rfl, ?_⟩
              by_contra hqne
              have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨aOf j₁ h1', (q₁, q₂),
                  ⟨hq₁, hq₂, hqne, by
                    rw [hW_prev_aOf_wCore j₁ h1']
                    exact hEq₁.symm.trans hEq₂⟩,
                  by dsimp only; rw [hW_prev_aOf_wCore j₁ h1']; exact hEq₁.symm⟩)))))
              exact hPbadn p hp_int hmem
            · exfalso
              have hne_a : aOf j₁ h1' ≠ aOf j₂ h2' := fun h => hj12 ((hW_idx_aOf j₁ h1').symm.trans ((congrArg W_idx h).trans (hW_idx_aOf j₂ h2')))
              have hmem : W_new.wCore p ∈ P_bad := Or.inl (Or.inl (Or.inl (Or.inr
                (Set.mem_iUnion.mpr ⟨aOf j₁ h1', Set.mem_iUnion.mpr ⟨aOf j₂ h2', by
                  rw [ite_eq_left hne_a]
                  exact ⟨(q₁, q₂), ⟨hq₁, hq₂, by rw [hW_prev_aOf_wCore j₁ h1', hW_prev_aOf_wCore j₂ h2']; exact hEq₁.symm.trans hEq₂⟩,
                    by dsimp only; rw [hW_prev_aOf_wCore j₁ h1']; exact hEq₁.symm⟩⟩⟩))))
              exact hPbadn p hp_int hmem
          · exact absurd ((hEq_i0 j₂ hj₂ h2').trans (hEq_i0 i hi hi').symm) hne₂
          · exact absurd ((hEq_i0 j₁ hj₁ h1').trans (hEq_i0 i hi hi').symm) hne₁
          · exact absurd ((hEq_i0 j₁ hj₁ h1').trans (hEq_i0 i hi hi').symm) hne₁
        hFin_whit := fun j hj => by
          by_cases h : e j < n
          · rw [hPack_pos j hj h]; exact st.hFin_whit j h
          · rw [hPack_neg j hj h]; exact hFin_whit_i0 },
        fun j hj => by
          dsimp only
          rw [hPack_pos j (Nat.lt_succ_of_lt hj) hj]
          exact ⟨rfl, rfl, HEq.rfl⟩⟩
    · -- No `i` has `e i = n`: lift `st` directly to `n + 1`!
      refine ⟨{
        ρ' := fun j hj => st.ρ' j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq => hex ⟨j, heq⟩)
        Φ' := fun j hj => st.Φ' j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq => hex ⟨j, heq⟩)
        W' := fun j hj => st.W' j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq => hex ⟨j, heq⟩)
        hρ0 := fun j hj => st.hρ0 j _
        hρ1 := fun j hj => st.hρ1 j _
        hΦ_inj := fun j hj => st.hΦ_inj j _
        hΦ_sm := fun j hj => st.hΦ_sm j _
        hΦ_bij := fun j hj => st.hΦ_bij j _
        hCol_sub := fun j hj => st.hCol_sub j _
        hShell := fun j hj => st.hShell j _
        hF_eq := fun j hj => st.hF_eq j _
        hG_eq := fun j hj => st.hG_eq j _
        hSlope := fun j hj => st.hSlope j _
        hOff_Farc := fun j hj => st.hOff_Farc j _
        hOff_Garc := fun j hj => st.hOff_Garc j _
        hFin_MB := fun j hj => st.hFin_MB j _
        hTr_MB := fun j hj => st.hTr_MB j _
        hNoDP_W_MB := fun j hj => st.hNoDP_W_MB j _
        hNoDP_MB_MB := fun j hj => st.hNoDP_MB_MB j _
        hNoTop_MB := fun j hj => st.hNoTop_MB j _
        hFin_top := fun j hj => st.hFin_top j _
        hTr_top := fun j hj => st.hTr_top j _
        hNoDP_W_top := fun j hj => st.hNoDP_W_top j _
        hNoDP_top_top := fun j hj => st.hNoDP_top_top j _
        hFin_cross := fun i hi j hj => st.hFin_cross i _ j _
        hCross_int := fun i hi j hj => st.hCross_int i _ j _
        hTr_cross := fun i hi j hj => st.hTr_cross i _ j _
        hNoDP_cross := fun i hi j hj => st.hNoDP_cross i _ j _
        hNoMB_cross := fun i hi j hj => st.hNoMB_cross i _ j _
        hNoTop_cross := fun i hi j hj => st.hNoTop_cross i _ j _
        hCross_uniq := fun i hi p hp j₁ hj₁ q₁ j₂ hj₂ => st.hCross_uniq i _ p hp j₁ _ q₁ j₂ _
        hFin_whit := fun j hj => st.hFin_whit j _ },
        fun j hj => ⟨rfl, rfl, HEq.rfl⟩⟩
  -- 3. Run `Nat.rec` from empty state `st0` (`e i < 0` impossible) and extract the global family!
  let st0 : S31CStepDFinLoopState H ρ_Q δ_Q e 0 := {
    ρ' := fun _ h => (Nat.not_lt_zero _ h).elim
    Φ' := fun _ h => (Nat.not_lt_zero _ h).elim
    W' := fun _ h => (Nat.not_lt_zero _ h).elim
    hρ0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hρ1 := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_inj := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_sm := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_bij := fun _ h => (Nat.not_lt_zero _ h).elim
    hCol_sub := fun _ h => (Nat.not_lt_zero _ h).elim
    hShell := fun _ h => (Nat.not_lt_zero _ h).elim
    hF_eq := fun _ h => (Nat.not_lt_zero _ h).elim
    hG_eq := fun _ h => (Nat.not_lt_zero _ h).elim
    hSlope := fun _ h => (Nat.not_lt_zero _ h).elim
    hOff_Farc := fun _ h => (Nat.not_lt_zero _ h).elim
    hOff_Garc := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_MB := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_MB := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_W_MB := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_MB_MB := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoTop_MB := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_top := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_top := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_W_top := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_top_top := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hCross_int := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoMB_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoTop_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hCross_uniq := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_whit := fun _ h => (Nat.not_lt_zero _ h).elim }
  let stepFn : ∀ n : ℕ, S31CStepDFinLoopState H ρ_Q δ_Q e n :=
    Nat.rec st0 (fun n st => Classical.choose (hStep n st))
  have hStep_agree : ∀ n j (hj : e j < n),
      (stepFn (n + 1)).ρ' j (Nat.lt_succ_of_lt hj) = (stepFn n).ρ' j hj ∧
      (stepFn (n + 1)).Φ' j (Nat.lt_succ_of_lt hj) = (stepFn n).Φ' j hj ∧
      HEq ((stepFn (n + 1)).W' j (Nat.lt_succ_of_lt hj)) ((stepFn n).W' j hj) := fun n =>
    Classical.choose_spec (hStep n (stepFn n))
  let PackG := Σ' (ρ : ℝ) (Φ : Euc4 → M),
    FramedWhitneyDiscOnCollar4D r η_r2W (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) ρ Φ
  let packOf (n : ℕ) (i : H.Idx) (hi : e i < n) : PackG :=
    ⟨(stepFn n).ρ' i hi, (stepFn n).Φ' i hi, (stepFn n).W' i hi⟩
  have hPack_eq : ∀ m n (hmn : m ≤ n) i (hi : e i < m),
      packOf n i (lt_of_lt_of_le hi hmn) = packOf m i hi := by
    intro m n hmn
    induction hmn with
    | refl => intro i hi; rfl
    | @step k hmk ih =>
      intro i hi
      have h1 := hStep_agree k i (lt_of_lt_of_le hi hmk)
      have hPSigma : ∀ {ρ₁ ρ₂ Φ₁ Φ₂}
          {W₁ : FramedWhitneyDiscOnCollar4D r η_r2W (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) ρ₁ Φ₁}
          {W₂ : FramedWhitneyDiscOnCollar4D r η_r2W (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) ρ₂ Φ₂},
          ρ₁ = ρ₂ → Φ₁ = Φ₂ → HEq W₁ W₂ → (⟨ρ₁, Φ₁, W₁⟩ : PackG) = ⟨ρ₂, Φ₂, W₂⟩ := by
        rintro _ _ _ _ _ _ rfl rfl hW; cases hW; rfl
      have h2 : packOf (k + 1) i (Nat.lt_succ_of_lt (lt_of_lt_of_le hi hmk)) =
          packOf k i (lt_of_lt_of_le hi hmk) :=
        hPSigma h1.1 h1.2.1 h1.2.2
      exact h2.trans (ih i hi)
  let ρ_g (i : H.Idx) : ℝ := (stepFn (e i + 1)).ρ' i (Nat.lt_succ_self _)
  let Φ_g (i : H.Idx) : Euc4 → M := (stepFn (e i + 1)).Φ' i (Nat.lt_succ_self _)
  let W_full (i : H.Idx) : FramedWhitneyDiscOnCollar4D r η_r2W
      (s31cStepDNoWhitneyObs Qv hLift S1 S2_r1) (ρ_g i) (Φ_g i) :=
    (stepFn (e i + 1)).W' i (Nat.lt_succ_self _)
  have hW_wCore_at : ∀ (n : ℕ) (i : H.Idx) (hi : e i < n),
      ((stepFn n).W' i hi).wCore = (W_full i).wCore := fun n i hi =>
    congrArg (fun p : PackG => p.2.2.wCore) (hPack_eq (e i + 1) n hi i (Nat.lt_succ_self _))
  -- Weaken `W_full i` to `v0Stage4Obs_noCapBdy Qv` (`wCore` and `r_top` are definitionally equal!):
  let W_obs (i : H.Idx) : FramedWhitneyDiscOnCollar4D r η_r2W
      (v0Stage4Obs_noCapBdy Qv) (ρ_g i) (Φ_g i) :=
    v6_fin_whitney_weaken_K (W_full i) (fun x hx => Or.inl (Or.inl hx))
  have hW_lf : LocallyFinite fun i : H.Idx => (W_obs i).wCore '' parabLens2D :=
    hShell_lf.subset fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact ((stepFn (e i + 1)).hShell i (Nat.lt_succ_self _) _
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (W_full i).hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩).le
  -- 4. Post-loop radial compression of `topCap0` + strip shrinking via `03D2C1`:
  obtain ⟨topCap0', uPos', uNeg', φ_G', δ_strip',
      hfr'_eq, hcr'_eq, hopen'_eq, hdp'_fin, hHitPos', hHitNeg', hOppSign', hCoverHits',
      hφG'_cd, hφG'_inv, hδ'_bds, hφG'_pts, hφF_ball', hφG'_ball,
      hΦ'_sheetF, hΦ'_sheetG, hF_strip_clean', hG_strip_clean',
      hDisc_fin_top', hDisc_transv_top', hDisc_top_no_dp_top',
      hDisc_int_disj_Fstrip', hDisc_int_disj_Garc_self', hDisc_int_disj_Gstrip_ne'⟩ :=
    v6attack_stepD_postloop_compress_and_shrink_4d H.M_B0 H.topCap0 H.hTop0_finDP
      H.topIdx H.capBIdx H.uPos H.uNeg H.vPos H.vNeg H.hHitPos H.hHitNeg H.hOppSign H.hCoverHits
      (fun i => (stepFn (e i + 1)).hρ0 i (Nat.lt_succ_self _))
      H.hφG_cd H.hφG_inv hδQ0 H.hφG_pts hφF_ball_Q hφG_ball_Q W_obs
      (fun i s t hs ht => by
        dsimp only [Φ_g]
        rw [(stepFn (e i + 1)).hF_eq i (Nat.lt_succ_self _) s t
          (by change |s| ≤ 1 + (W_obs i).r_top / 8; linarith [min_le_right (δ_Q i) ((W_obs i).r_top / 8)])
          (le_trans ht (min_le_right _ _))]
        exact hΦ_sheetF_Q i s t
          (by linarith [min_le_left (δ_Q i) ((W_obs i).r_top / 8)])
          (le_trans ht (min_le_left _ _)))
      (fun i t s hs ht => by
        dsimp only [Φ_g]
        rw [(stepFn (e i + 1)).hG_eq i (Nat.lt_succ_self _) t s
          (by change |s| ≤ 1 + (W_obs i).r_top / 8; linarith [min_le_right (δ_Q i) ((W_obs i).r_top / 8)])
          (le_trans ht (min_le_right _ _))]
        exact hΦ_sheetG_Q i t s
          (by linarith [min_le_left (δ_Q i) ((W_obs i).r_top / 8)])
          (le_trans ht (min_le_left _ _)))
      (fun i k v s t hs ht hEq => by
        dsimp only [Φ_g] at hEq
        rw [(stepFn (e i + 1)).hF_eq i (Nat.lt_succ_self _) s t
          (by change |s| ≤ 1 + (W_obs i).r_top / 8; linarith [min_le_right (δ_Q i) ((W_obs i).r_top / 8)])
          (le_trans ht (min_le_right _ _))] at hEq
        exact H.hF_strip_clean i k v s t
          (by linarith [min_le_left (δ_Q i) ((W_obs i).r_top / 8), hδQ_le i])
          (le_trans ht ((min_le_left _ _).trans (hδQ_le i))) hEq)
      (fun i u t s hs ht hEq => by
        dsimp only [Φ_g] at hEq
        rw [(stepFn (e i + 1)).hG_eq i (Nat.lt_succ_self _) t s
          (by change |s| ≤ 1 + (W_obs i).r_top / 8; linarith [min_le_right (δ_Q i) ((W_obs i).r_top / 8)])
          (le_trans ht (min_le_right _ _))] at hEq
        exact (H.hG_strip_clean_all i (H.topIdx i) u t s
          (by linarith [min_le_left (δ_Q i) ((W_obs i).r_top / 8), hδQ_le i])
          (le_trans ht ((min_le_left _ _).trans (hδQ_le i))) hEq).2)
      hW_lf
      (fun i k => (stepFn (e i + 1)).hFin_MB i (Nat.lt_succ_self _) k)
      (fun i t => (stepFn (e i + 1)).hFin_top i (Nat.lt_succ_self _) t)
      (fun i t p u hp hEq => by
        by_contra hnot
        have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hnot)
        have hobs : (W_full i).wCore p ∈ s31cStepDNoWhitneyObs Qv hLift S1 S2_r1 := by
          change (W_obs i).wCore p ∈ _; rw [hEq, ← discCoreMap4D_eq_core]
          exact hTop_bdy_obs_noW t u.1 hu1
        exact Set.disjoint_left.mp (W_full i).disj_K
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (W_full i).hrW_pos _ ⟨rfl, rfl, parabLensInt2D_subset_parabLens2D hp⟩, rfl⟩
          hobs)
      (fun i t p u hp hEq => (stepFn (e i + 1)).hTr_top i (Nat.lt_succ_self _) t p u hp hEq)
      (fun i t p u hp hEq => (stepFn (e i + 1)).hNoDP_top_top i (Nat.lt_succ_self _) t p u hp hEq)
      (fun i j p hp s hs => by
        dsimp only [Φ_g]
        rw [(stepFn (e j + 1)).hF_eq j (Nat.lt_succ_self _) s 0
          (by change |s| ≤ 1 + (W_obs j).r_top / 8; linarith [min_le_right (δ_Q j) ((W_obs j).r_top / 8)])
          (by change |(0 : ℝ)| ≤ (W_obs j).r_top / 8; simp; linarith [(W_obs j).hrtop_pos])]
        exact (stepFn (e i + 1)).hOff_Farc i (Nat.lt_succ_self _) j p hp s
          (by linarith [min_le_left (δ_Q j) ((W_obs j).r_top / 8)]))
      (fun i j p hp s hs => by
        dsimp only [Φ_g]
        rw [(stepFn (e j + 1)).hG_eq j (Nat.lt_succ_self _) 0 s
          (by change |s| ≤ 1 + (W_obs j).r_top / 8; linarith [min_le_right (δ_Q j) ((W_obs j).r_top / 8)])
          (by change |(0 : ℝ)| ≤ (W_obs j).r_top / 8; simp; linarith [(W_obs j).hrtop_pos])]
        exact (stepFn (e i + 1)).hOff_Garc i (Nat.lt_succ_self _) j p hp s
          (by linarith [min_le_left (δ_Q j) ((W_obs j).r_top / 8)]))
  -- 5. Assemble the literal `BdyV2Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1`!
  refine ⟨{
    M_B0 := H.M_B0
    hMB0_collar := H.hMB0_collar
    hMB0_small := H.hMB0_small
    hMB0_outerCollar := H.hMB0_outerCollar
    hMB0_whitney := H.hMB0_whitney
    hMB0_tor := H.hMB0_tor
    hMB0_s2Body := H.hMB0_s2Body
    topCap0 := topCap0'
    hTop0_finDP := hdp'_fin
    hTop0_small := fun t => by rw [hfr'_eq t]; exact H.hTop0_small t
    hTop0_ownBranch := fun k j b1 b2 i => by rw [hopen'_eq _]; exact H.hTop0_ownBranch k j b1 b2 i
    hTop0_otherOwn := fun k j b1 b2 i => by rw [hcr'_eq _]; exact H.hTop0_otherOwn k j b1 b2 i
    hTop0_foreignBody := fun t m hm => by rw [hcr'_eq t]; exact H.hTop0_foreignBody t m hm
    hTop0_ownCollar := fun t => by rw [hcr'_eq t]; exact H.hTop0_ownCollar t
    hTop0_foreignCollar := fun t m hm => by rw [hcr'_eq t]; exact H.hTop0_foreignCollar t m hm
    hTop0_clear_neckSlab := fun k t => by rw [hcr'_eq t]; exact H.hTop0_clear_neckSlab k t
    Idx := H.Idx
    topIdx := H.topIdx
    capBIdx := H.capBIdx
    uPos := uPos'
    uNeg := uNeg'
    vPos := H.vPos
    vNeg := H.vNeg
    hHitPos := hHitPos'
    hHitNeg := hHitNeg'
    hOppSign := hOppSign'
    hCoverHits := hCoverHits'
    ρ_c := ρ_g
    hρc0 := fun i => (stepFn (e i + 1)).hρ0 i (Nat.lt_succ_self _)
    hρc1 := fun i => (stepFn (e i + 1)).hρ1 i (Nat.lt_succ_self _)
    Φ_col := Φ_g
    hΦ_sm := fun i => (stepFn (e i + 1)).hΦ_sm i (Nat.lt_succ_self _)
    hΦ_inj := fun i => (stepFn (e i + 1)).hΦ_inj i (Nat.lt_succ_self _)
    hΦ_bij := fun i => (stepFn (e i + 1)).hΦ_bij i (Nat.lt_succ_self _)
    φ_F := H.φ_F
    φ_G := φ_G'
    hφF_cd := H.hφF_cd
    hφF_inv := H.hφF_inv
    hφG_cd := hφG'_cd
    hφG_inv := hφG'_inv
    δ_strip := δ_strip'
    hδs0 := fun i => (hδ'_bds i).1
    hδs_lt := fun i => (hδ'_bds i).2.1
    hφF_pts := H.hφF_pts
    hφG_pts := hφG'_pts
    hφF_ball := hφF_ball'
    hφG_ball := hφG'_ball
    hΦ_sheetF := hΦ'_sheetF
    hΦ_sheetG := hΦ'_sheetG
    hF_strip_clean := hF_strip_clean'
    hG_strip_clean := hG_strip_clean'
    disc := W_obs
    hDisc_open_slope_off_capBdy := fun i k p_q v hp_q hEq => by
      obtain ⟨c_s, hc_s, hAvoid⟩ := (stepFn (e i + 1)).hSlope i (Nat.lt_succ_self _) p_q hp_q
        (Set.mem_iUnion.mpr ⟨k, ⟨v, hEq.symm⟩⟩)
      exact ⟨c_s, hc_s, fun τ hτ hmem => hAvoid τ hτ (Set.mem_iUnion.mpr ⟨k, hmem⟩)⟩
    hCol_lf := hW_lf
    hCol_bdry_pw := fun i j hij =>
      (hCol_bdry_pw_Q hij).mono
        ((stepFn (e i + 1)).hCol_sub i (Nat.lt_succ_self _))
        ((stepFn (e j + 1)).hCol_sub j (Nat.lt_succ_self _))
    hDisj_stage1 := fun i l => by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hl
      exact Set.disjoint_left.mp (W_full i).disj_K
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (W_full i).hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inl (Or.inl hl)⟩)))
    hDisj_s2Body := fun i l j => by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hA | hB)
      · exact Set.disjoint_left.mp (W_full i).disj_K
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (W_full i).hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hA⟩))⟩)))
      · exact Set.disjoint_left.mp (W_full i).disj_K
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
            Metric.self_subset_thickening (W_full i).hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)⟩)))
    hDisj_collar := fun i l => by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hl
      exact Set.disjoint_left.mp (W_full i).disj_K
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (W_full i).hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
        (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))
    hDisc_fin_whitney := fun i l =>
      ((stepFn (e i + 1)).hFin_whit i (Nat.lt_succ_self _) l).subset fun _ hp => ⟨hp.1, hp.2.2⟩
    hSmall := fun i => by
      intro x hx y hy
      rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
      exact (W_obs i).small _
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (W_obs i).hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
        _ ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0],
          Metric.self_subset_thickening (W_obs i).hrW_pos _ ⟨rfl, rfl, hq⟩, rfl⟩
    hDisc_fin_MB := fun i k => (stepFn (e i + 1)).hFin_MB i (Nat.lt_succ_self _) k
    hDisc_fin_top := hDisc_fin_top'
    hDisc_fin_cross := fun i j hij => by
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      have h := (stepFn N).hFin_cross i hiN j hjN hij
      rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN] at h
      exact h
    hDisc_cross_int := fun i j hij p hp q hq hEq => by
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      exact (stepFn N).hCross_int i hiN j hjN hij p hp q hq
        (by rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN]; exact hEq)
    hDisc_transv_MB := fun i k p v hp hEq => by
      refine ⟨?_, (stepFn (e i + 1)).hTr_MB i (Nat.lt_succ_self _) k p v hp hEq⟩
      by_contra hnot
      have hobs : (W_obs i).wCore p ∈ v0Stage4Obs_noCapBdy Qv := by
        rw [hEq, ← discCoreMap4D_eq_core]
        exact hMB_outer_obs k v.1 (not_lt.mp hnot) (mem_closedBall_zero_iff.mp v.2)
      exact Set.disjoint_left.mp (W_obs i).disj_K
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening (W_obs i).hrW_pos _ ⟨rfl, rfl, parabLensInt2D_subset_parabLens2D hp⟩, rfl⟩
        hobs
    hDisc_transv_top := hDisc_transv_top'
    hDisc_transv_cross := fun i j hij p hp q hq => by
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      have h := (stepFn N).hTr_cross i hiN j hjN hij p hp q hq
      rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN] at h
      exact h
    hDisc_MB_no_dp_W := fun i k p v hp hEq => (stepFn (e i + 1)).hNoDP_W_MB i (Nat.lt_succ_self _) k p v hp hEq
    hDisc_MB_no_dp_MB := fun i k p v hp hEq => (stepFn (e i + 1)).hNoDP_MB_MB i (Nat.lt_succ_self _) k p v hp hEq
    hDisc_MB_no_cross := fun i j hij k p v hp hEq => by
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      have h := (stepFn N).hNoMB_cross i hiN j hjN hij k p v hp (by rw [hW_wCore_at N i hiN]; exact hEq)
      rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN] at h
      exact h
    hDisc_MB_no_top := fun i k t p v hp hEq => by
      rw [hcr'_eq t]
      exact (stepFn (e i + 1)).hNoTop_MB i (Nat.lt_succ_self _) k t p v hp hEq
    hDisc_int_disj_Fstrip := hDisc_int_disj_Fstrip'
    hDisc_int_disj_Garc_self := hDisc_int_disj_Garc_self'
    hDisc_int_disj_Gstrip_ne := hDisc_int_disj_Gstrip_ne'
    hDisc_top_no_dp_W := fun i t p u hp hEq => by
      have hmem : (topCap0' t).disc.core u ∈ Set.range (H.topCap0 t).disc.core := by
        rw [← hcr'_eq t]; exact ⟨u, rfl⟩
      obtain ⟨u₀, hu₀⟩ := hmem
      exact (stepFn (e i + 1)).hNoDP_W_top i (Nat.lt_succ_self _) t p u₀ hp (hEq.trans hu₀.symm)
    hDisc_top_no_dp_top := hDisc_top_no_dp_top'
    hDisc_top_no_cross := fun i j hij t p u hp hEq => by
      have hmem : (topCap0' t).disc.core u ∈ Set.range (H.topCap0 t).disc.core := by
        rw [← hcr'_eq t]; exact ⟨u, rfl⟩
      obtain ⟨u₀, hu₀⟩ := hmem
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      have h := (stepFn N).hNoTop_cross i hiN j hjN hij t p u₀ hp
        (by rw [hW_wCore_at N i hiN]; exact hEq.trans hu₀.symm)
      rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN] at h
      exact h
    hDisc_cross_uniq := fun i p hp j₁ q₁ j₂ q₂ hne₁ hne₂ hq₁ hq₂ hEq₁ hEq₂ => by
      let N := max (e i) (max (e j₁) (e j₂)) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hj1N : e j₁ < N := Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
      have hj2N : e j₂ < N := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (stepFn N).hCross_uniq i hiN p hp j₁ hj1N q₁ j₂ hj2N q₂ hne₁ hne₂ hq₁ hq₂
        (by rw [hW_wCore_at N i hiN, hW_wCore_at N j₁ hj1N]; exact hEq₁)
        (by rw [hW_wCore_at N i hiN, hW_wCore_at N j₂ hj2N]; exact hEq₂)
    hDisc_cross_no_dp := fun i j hij p hp q hq hEq => by
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      have h := (stepFn N).hNoDP_cross i hiN j hjN hij p hp q hq
        (by rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN]; exact hEq)
      rw [hW_wCore_at N i hiN] at h
      exact h
    hDisc_cross_no_top := fun i j hij p hp q hq hEq t => by
      rw [hcr'_eq t]; rintro ⟨u₀, hu₀⟩
      let N := max (e i) (e j) + 1
      have hiN : e i < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hjN : e j < N := Nat.lt_succ_of_le (le_max_right _ _)
      have hp_int : p ∈ parabLensInt2D :=
        ((stepFn N).hCross_int i hiN j hjN hij p hp q hq
          (by rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN]; exact hEq)).1
      have hno := (stepFn N).hNoTop_cross i hiN j hjN hij t p u₀ hp_int
        (by rw [hW_wCore_at N i hiN]; exact hu₀.symm)
      rw [hW_wCore_at N i hiN, hW_wCore_at N j hjN] at hno
      exact hno ⟨q, hq, hEq.symm⟩ }⟩

/-- **Master Obstruction-12-Free Step D Packaging Theorem
(`s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff`)**:
Converts ANY `S31CSub32StepCHandoffFinWhitney` into a literal
`Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)`! -/
theorem s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (H : S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2_r1) :
    Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1) :=
  s31c_sub32_bdyV2Round2TubedWhitneyFamilyGen_of_stepC_handoff
    (v6attack_chain3_lipschitz_twelfth (extra05_topCapRadius η_fill)) H

end StepDFinWhitneyPackage

/-- **Direct Step C → Literal `F3-Sub3` (`ExtraCore`, `V0CanonicalInv2V2`) Bridge**:
combines `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff` with
`BdyV2_02.bdyV2_sub3_extraCore_of_finWhitneySub32`! -/
theorem s31c_sub3_extraCore_of_stepC_finWhitney_handoff
    (hStepC : ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraCorePred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
          (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1),
          V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B →
          Nonempty (S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2_r1)) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2 :=
  bdyV2_sub3_extraCore_of_finWhitneySub32 fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hEx S1 hTorNS hKind S2_r1 W S' =>
    let ⟨H⟩ := hStepC η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W S'
    s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff H

/-- **Direct Step C → Literal `F3-Sub3` (`ExtraFull`, `V0CanonicalInv2V2`) Bridge**:
combines `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff` with
`BdyV2_02.bdyV2_sub3_extraFull_of_finWhitneySub32`! -/
theorem s31c_sub3_extraFull_of_stepC_finWhitney_handoff
    (hStepC : ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFullPred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
          (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1),
          V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B →
          Nonempty (S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2_r1)) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2 :=
  bdyV2_sub3_extraFull_of_finWhitneySub32 fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull S1 hTorNS hKind S2_r1 W S' =>
    let ⟨H⟩ := hStepC η_fill Qv hLift hFull S1 hTorNS hKind S2_r1 W S'
    s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff H

#print axioms s31c_sub32_bdyV2Round2TubedWhitneyFamilyGen_of_stepC_handoff
#print axioms s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff
#print axioms s31c_sub3_extraCore_of_stepC_finWhitney_handoff
#print axioms s31c_sub3_extraFull_of_stepC_finWhitney_handoff

end Poincare4DModern.Core
