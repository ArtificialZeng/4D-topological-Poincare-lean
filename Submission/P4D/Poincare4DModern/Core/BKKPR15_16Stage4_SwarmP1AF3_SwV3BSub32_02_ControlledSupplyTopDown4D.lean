/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_05_FiberImageRealWallAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_01_V3BToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07D_ControlledSupplyFromDirectBranches4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Top-Down `k = 2` Endgame Reduction (`SwV3BSub32_02`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_02_ControlledSupplyTopDown4D`)

Compact (~17 KB) top-down upstream assembly wiring ALL already-compiled Cluster A `.olean` building
blocks (`SwM1Donor_01A`, `CdxAstraV3B_02C`, `SwCaseAAlt_05`, `Sub24_07B/07C/07D`, `Sub24Seal_03`,
`SwRootWire_04/05`, `CdxAstraV3B_01B5`, and `SwV3BSub32_01`) straight into
`SwRootWireEnrichedV3BControlledSupply`, `CdxAstraV3BControlledSupply`, and untouched frozen
`Poincare4DModern.Core.hP1A_v3`.

## Exact Minimal Remaining Obligations (`k = 2`)
- **Stage 0 (`k = 0`, CLOSED unconditionally here)**:
  - `swV3BSub32_exists_twoDonorBank_of_stage1` & `swV3BSub32_exists_enriched_stage1_and_twoDonorBank`:
    preserves the exact original `(G, Sel, p)` from `s2b_step1_generic_and_selection` together with
    two disjoint donor banks `(D, E)` below any `cut > 0`, their full exterior donor tubes
    (`SwV3BSub32TwoDonorBankGood sep D E`), and `SwM1DonorSepExtra sep` (`SwM1Donor_01A`).
- **`P₁` (`SwV3BSub32P1Good sep st`)** — *Localized Multi-Crossing `V3B` `.parallelTorus` Stage-2 Bodies*:
  - For every `.parallelTorus` branch `x`, `st x : SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x)`
    carries `CdxAstraV3BStagePaths (st x) (v6StepDKbB Qv)` (NO frozen `hOpen_bB`! Directly dischargeable
    via `swV3BSub32_P1_hV3B_of_convex_signed_fiber_images` (`GPT-V3B-38` `SwRootWire_05`: NO `n = v`
    and NO manual `hExit`!), `SwAlphaBody_03`, `CdxSolUltra_03`, `Sub24_07B`, or `Sub24Seal_03`),
    exact Stage-1 seam, pairwise-disjoint bodies, foreign-Stage1 / local-fill / collar /
    `exactDualCore` / crescent avoidance, and `extra05E_r1BodyRadius η_fill` control diameter.
- **`P₂` (`SwV3BSub32P2Good sep st CA CB`)** — *Both-Sides Reserved-Donor Top Caps on `st`*:
  - For every `.parallelTorus` branch `x` and handle `j₂`, smooth top caps `(CA x j₂, CB x j₂)` carry
    `doublePoints.Finite`, `CdxUltra25TopCapGood (sep := sep)`, and open-cap clearance from all
    Stage-2 bodies, Stage-1 thickenings, `s2bLocalFillGropeUnion S1`, and own/foreign collars
    (directly discharged on reserved donors by compiled `SwM1Donor_03` / `SwPosGenus_01A`).
  - Full-branch `SwarmV5.swarmGuidePieceRadius η_fill` diameter (`S2_r1.branchSmall`) is
    **proved automatically** from `P₁.hBody_small` + `P₂.hGoodA/hGoodB` via
    `extra05E_sub25_fullBranch_small`, and every `.localFill` branch + literal `V0Round1WitnessV2`
    are **proved automatically** with ZERO rebuilding of `st` via compiled `Sub24_07D`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unconditional Enriched Two-Donor + Exterior-Tube Stage-1 Context (`k = 0`) -/

section Stage1TwoDonorBank

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Public closedness of `cdxAstraV3B_donorTubeObstacle sep`. -/
lemma swV3BSub32_donorTubeObstacle_isClosed
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :
    IsClosed (cdxAstraV3B_donorTubeObstacle sep) := by
  have hA : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) :=
    ((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed)
  have hB : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
    ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  unfold cdxAstraV3B_donorTubeObstacle
  rw [Set.iUnion_union_distrib]
  exact (Qv.Q.S.isClosed_obstacleW.union (v0AllCapBdy_isClosed Qv)).union (hA.union hB)

/-- Public exterior-tube builder for any `CdxAstraV3BDonorFamily Sel` using `Sub24ProtStage1HalfwayNeck`. -/
lemma swV3BSub32_donorFamily_assignedExteriorTube
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    CdxAstraV3BAssignedExteriorTube D p := by
  let tIdx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let k := tIdx.1
  obtain ⟨z, hz, hpole, hzc, _, _⟩ := D.properties.2.2.2.2.2 p
  refine ⟨z, (S1.B.swarmF_core_eq S1.ρ k z).trans hpole, fun θ => ?_⟩
  refine cdxAstraV3B_halfway_neck_to_retained_fibre H k tIdx.2.1 tIdx.2.2 θ z.1
    (hz.trans (Qv.Q.bandStart_lt_half _)) hzc (swV3BSub32_donorTubeObstacle_isClosed sep) ?_
  exact (((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.2.1.union_right (hw k)).union_right
    (disjoint_iUnion_right.mpr (fun m => sep.hM1_clear_retBase m k))

/-- **Unconditional Stage-1 Two-Donor + Exterior-Tube Predicate (`SwV3BSub32TwoDonorBankGood`)**:
Certifies pairwise disjointness and full exterior neck-to-pole tubes (`CdxAstraV3BAssignedExteriorTube`)
for two donor families `(D, E)` on the exact original `(G, Sel)` from `s2b_step1_generic_and_selection`. -/
structure SwV3BSub32TwoDonorBankGood
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (D E : CdxAstraV3BDonorFamily Sel) : Prop where
  hDE_disj : ∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
    ((E.torus q).torusMap '' swarmFullThickTorus4D)
  hTubeD : ∀ p, CdxAstraV3BAssignedExteriorTube D p
  hTubeE : ∀ p, CdxAstraV3BAssignedExteriorTube E p

/-- **`k = 0` Stage-1 Donor-Bank Preparation (`swV3BSub32_exists_twoDonorBank_of_stage1`)**:
Given the exact Stage-1 hypotheses of `SwRootWireEnrichedV3BControlledSupply` (or `CdxAstraV3BControlledSupply`)
and any positive `cut : Qv.Q.S.κ → ℝ`, unconditionally constructs `(G, Sel, D, E)` below `cut` with
`SwV3BSub32TwoDonorBankGood sep D E`. -/
theorem swV3BSub32_exists_twoDonorBank_of_stage1
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (D E : CdxAstraV3BDonorFamily Sel),
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      SwV3BSub32TwoDonorBankGood sep D E := by
  obtain ⟨G, ⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  obtain ⟨D, E, hD, hE, hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear cut hcut
  have hw (k : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps outCaps).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  exact ⟨G, Sel, D, E, hD, hE,
    { hDE_disj := hDE
      hTubeD := swV3BSub32_donorFamily_assignedExteriorTube hHalfway hw D
      hTubeE := swV3BSub32_donorFamily_assignedExteriorTube hHalfway hw E }⟩

/-- **`k = 0` Full Enriched Stage-1 + Two-Donor Context (`swV3BSub32_exists_enriched_stage1_and_twoDonorBank`)**:
Packages `SwM1Donor_01A` (`SwM1DonorSepExtra sep` + `probe` + `hClear` + `hHalfway`) together with
`(G, Sel, D, E)` below any `cut > 0` and `SwV3BSub32TwoDonorBankGood sep D E` directly from `Sub24ProtStage3Extra`. -/
theorem swV3BSub32_exists_enriched_stage1_and_twoDonorBank
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ),
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) ∧
      ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 ∧
        Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
        SwM1DonorSepExtra sep ∧
        ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G) (D E : CdxAstraV3BDonorFamily Sel),
          (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
          (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
          SwV3BSub32TwoDonorBankGood sep D E := by
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, hClear, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨G, Sel, D, E, hD, hE, hBank⟩ :=
    swV3BSub32_exists_twoDonorBank_of_stage1 sep hEx.toFull probe hClear hHalfway cut hcut
  exact ⟨oc, probe, ε, hε, hεA, S1, sep, hClear, hHalfway, hExtra, G, Sel, D, E, hD, hE, hBank⟩

end Stage1TwoDonorBank

/-! ## Section 2: Minimal `k = 2` Obligations (`P₁` + `P₂`) & Zero-Rebuild `V3B` Assembly via `Sub24_07D` -/

section MinimalTwoObligations

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Open-caps carrier of a top-cap pair `(CA, CB)` on one `.parallelTorus` stage `S`. -/
abbrev swV3BSub32OpenCaps {K' : Set M} {b : FramedDiskBoundary M K'}
    (S : SmoothModelSurfaceStage4D b)
    (CA : ∀ j₂ : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j₂))
    (CB : ∀ j₂ : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j₂)) : Set M :=
  (⋃ j₂, (CA j₂).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
  (⋃ j₂, (CB j₂).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})

/-- **Obligation `P₁` (`SwV3BSub32P1Good sep st`)**:
Minimal localized multi-crossing `V3B` Stage-2 body predicate on every `.parallelTorus` branch
(NO frozen `hOpen_bB`! Directly consumes `CdxAstraV3BStagePaths`, preserved verbatim in `S2_r1`). -/
structure SwV3BSub32P1Good
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x)) : Prop where
  hV3B : ∀ x, CdxAstraV3BStagePaths (st x) (v6StepDKbB Qv)
  hSeam : ∀ x, (st x).toThickened.thickening ∩ (S1.T x.1).stage.toThickened.thickening =
    Set.range (extra05E_sub25_parBdry x).map
  hBody_pw : Pairwise fun x y =>
    Disjoint (st x).toThickened.thickening (st y).toThickened.thickening
  hBody_disj_foreign_stage1 : ∀ x (l : Qv.Q.S.κ), x.1 ≠ l →
    Disjoint (st x).toThickened.thickening (S1.T l).stage.toThickened.thickening
  hBody_disj_localFill : ∀ x,
    Disjoint (st x).toThickened.thickening (s2bLocalFillGropeUnion S1)
  hBody_ownCollar : ∀ x,
    Disjoint (st x).toThickened.thickening ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  hBody_foreignCollar : ∀ x (l : Qv.Q.S.κ), x.1 ≠ l →
    Disjoint (st x).toThickened.thickening (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hBody_exact : ∀ x (m : Qv.Q.S.κ),
    Disjoint (st x).toThickened.thickening (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hBody_crescent : ∀ x (m : Qv.Q.S.κ),
    Disjoint (st x).toThickened.thickening ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hBody_small : ∀ x,
    HasControlDiameter r (extra05E_r1BodyRadius η_fill) (st x).toThickened.thickening

/-- **Obligation `P₂` (`SwV3BSub32P2Good sep st CA CB`)**:
Minimal both-sides reserved-donor Stage-2 top-cap predicate on `st`.
Full-branch `swarmGuidePieceRadius` control diameter is NOT required here — it is derived
automatically from `P₁.hBody_small` + `P₂.hGoodA/hGoodB` via `extra05E_sub25_fullBranch_small`. -/
structure SwV3BSub32P2Good
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
    (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
    (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)) : Prop where
  hFinA : ∀ x j₂, (CA x j₂).disc.doublePoints.Finite
  hFinB : ∀ x j₂, (CB x j₂).disc.doublePoints.Finite
  hGoodA : ∀ x j₂, CdxUltra25TopCapGood (sep := sep) (CA x j₂)
  hGoodB : ∀ x j₂, CdxUltra25TopCapGood (sep := sep) (CB x j₂)
  hOpen_disj_allParBodies : ∀ x y,
    Disjoint (swV3BSub32OpenCaps (st x) (CA x) (CB x)) (st y).toThickened.thickening
  hOpen_disj_stage1 : ∀ x (l : Qv.Q.S.κ),
    Disjoint (swV3BSub32OpenCaps (st x) (CA x) (CB x)) (S1.T l).stage.toThickened.thickening
  hOpen_disj_localFill : ∀ x,
    Disjoint (swV3BSub32OpenCaps (st x) (CA x) (CB x)) (s2bLocalFillGropeUnion S1)
  hOpen_ownCollar : ∀ x,
    Disjoint (swV3BSub32OpenCaps (st x) (CA x) (CB x))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  hOpen_foreignCollar : ∀ x (l : Qv.Q.S.κ), x.1 ≠ l →
    Disjoint (swV3BSub32OpenCaps (st x) (CA x) (CB x)) (Set.range (Qv.Q.S.outerCollar l).collarMap)

omit [SecondCountableTopology M] in
/-- Exact conversion `CdxAstraV3BStagePaths st wall → Sub24V3BStageClearAt st (3 / 4) wall`. -/
lemma swV3BSub32_sub24StageClearAt_of_stagePaths
    {K' : Set M} {b : FramedDiskBoundary M K'} {st : SmoothModelSurfaceStage4D b} {wall : Set M}
    (h : CdxAstraV3BStagePaths st wall) :
    Sub24V3BStageClearAt st (3 / 4) wall where
  hTor_clear := h.hTor_clear
  hOuter_clear := h.hOuter_clear
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ hp₀ hp₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαok⟩ := h.hPath_clear u₀ u₁ ⟨hu₀, hp₀⟩ ⟨hu₁, hp₁⟩ h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨(hαok s).1.1, (hαok s).1.2, (hαok s).2⟩⟩

/-- **`GPT-V3B-38` `P₁.hV3B` Adapter (`SwRootWire_05`)**:
Discharges `P₁.hV3B x` from convex signed-wall fiber-image patches (`∀ v ∃ n : ClosedD2`, NEITHER
`n = v` alignment NOR manual `hExit`/`hLocal` needed!). -/
theorem swV3BSub32_P1_hV3B_of_convex_signed_fiber_images
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    (J : SwRootWireConvexFiberImagePatches Qv st) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) :=
  swRootWire_stagePaths_of_convex_signed_fiber_images Qv hLift hCorner_pw st
    J.c J.d J.D J.hd J.hD J.hRoom J.hSep J.hInner J.hTor J.l J.θ J.θ₀ J.e J.ru J.w
    J.hθ J.he J.hBounds J.hConvex J.hImage J.hOutside

/-- **Core `k = 2` Zero-Rebuild Assembler (`swV3BSub32_controlledInvariant_of_P1_P2`)**:
Directly combines `P₁` (`SwV3BSub32P1Good sep st`) and `P₂` (`SwV3BSub32P2Good sep st CA CB`) via
compiled `Sub24_07D` + automatic `extra05E_sub25_fullBranch_small` into literal
`∃ S2_r1, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1` (preserving `(S2_r1.GA/GB k j).stage = st x`
verbatim — zero rebuilding, ZERO `hOpen_bB`!). -/
theorem swV3BSub32_controlledInvariant_of_P1_P2
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
    (hP1 : SwV3BSub32P1Good sep st)
    (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
    (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂))
    (hP2 : SwV3BSub32P2Good sep st CA CB) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1 := by
  let G_par (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      SmoothModelGrope4D (extra05E_sub25_parBdry x) 1 :=
    smoothModelGropeOne_of_basis_caps (st x) (CA x) (CB x)
      (fun j₂ => (hP2.hOpen_disj_allParBodies x x).mono_left
        ((Set.subset_iUnion (fun i => (CA x i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) j₂).trans
          subset_union_left))
      (fun j₂ => (hP2.hOpen_disj_allParBodies x x).mono_left
        ((Set.subset_iUnion (fun i => (CB x i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) j₂).trans
          subset_union_right))
  have hBody (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (G_par x).bodyCarrier = (st x).toThickened.thickening :=
    SwarmV5.swarmGuide_height1_bodyCarrier_eq (G_par x)
  have hOpen (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (G_par x).openCapsCarrier = swV3BSub32OpenCaps (st x) (CA x) (CB x) := rfl
  have hBranch (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
        ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier) := by
    let S := st x
    let C_top : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → Set M :=
      Sum.elim (fun j₂ => Set.range (CA x j₂).disc.framing)
        (fun j₂ => Set.range (CB x j₂).disc.framing)
    have hC_diam : ∀ i, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top i) := by
      rintro (j₂ | j₂); exact (hP2.hGoodA x j₂).1; exact (hP2.hGoodB x j₂).1
    have hBC : ∀ i, (S.toThickened.thickening ∩ C_top i).Nonempty := by
      rintro (j₂ | j₂)
      · exact ⟨(S.toThickened.basisA j₂).map extra05E_baseAttPt,
          S.toThickened.basisA_subset j₂ ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (CA x j₂).disc.agrees_boundary extra05E_baseAttPt⟩⟩
      · exact ⟨(S.toThickened.basisB j₂).map extra05E_baseAttPt,
          S.toThickened.basisB_subset j₂ ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (CB x j₂).disc.agrees_boundary extra05E_baseAttPt⟩⟩
    refine (extra05E_sub25_fullBranch_small η_fill (hP1.hBody_small x) hC_diam hBC).2.mono ?_
    rw [hBody x, hOpen x]
    refine union_subset subset_union_left (union_subset ?_ ?_)
    · exact iUnion_subset fun j₂ =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inl j₂)).trans subset_union_right)
    · exact iUnion_subset fun j₂ =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inr j₂)).trans subset_union_right)
  exact sub24_07D_controlledInvariant_of_direct_v3b_branches (sep := sep) probe hClear
    (R_out := 3 / 4) (by norm_num) le_rfl G_par
    (fun x => by rw [hBody x]; exact hP1.hSeam x)
    (fun x => swV3BSub32_sub24StageClearAt_of_stagePaths (hP1.hV3B x))
    hP2.hFinA hP2.hFinB hP2.hGoodA hP2.hGoodB
    (fun x => by rw [hBody x]; exact hP1.hBody_small x)
    hBranch
    (fun x y hne => by dsimp only; rw [hBody x, hBody y]; exact hP1.hBody_pw hne)
    (fun x l hxl => by rw [hBody x]; exact hP1.hBody_disj_foreign_stage1 x l hxl)
    (fun x => by rw [hBody x, hOpen x]; exact Disjoint.union_left (hP1.hBody_disj_localFill x) (hP2.hOpen_disj_localFill x))
    (fun x l => by rw [hOpen x]; exact hP2.hOpen_disj_stage1 x l)
    (fun x y _ => by rw [hOpen x, hBody y]; exact hP2.hOpen_disj_allParBodies x y)
    (fun x => by rw [hBody x, hOpen x]; exact Disjoint.union_left (hP1.hBody_ownCollar x) (hP2.hOpen_ownCollar x))
    (fun x l hxl => by rw [hBody x, hOpen x]; exact Disjoint.union_left (hP1.hBody_foreignCollar x l hxl) (hP2.hOpen_foreignCollar x l hxl))
    (fun x m => by rw [hBody x]; exact hP1.hBody_exact x m)
    (fun x m => by rw [hBody x]; exact hP1.hBody_crescent x m)

end MinimalTwoObligations

/-! ## Section 3: Master `k = 2` Top-Down Endgame Reductions → `Poincare4DModern.Core.hP1A_v3` -/

section TopDownEndgame

/-- **Enriched `k = 2` Producer Contract (`SwV3BSub32EnrichedP1P2Supply`)**:
Hands the producer the exact enriched Stage-1 context (`SwM1DonorSepExtra sep` + `probe` +
`hClear` + `hHalfway`) PLUS a `cut`-parameterized two-donor bank factory (`SwV3BSub32TwoDonorBankGood`),
and asks ONLY for `st` satisfying `P₁` (`SwV3BSub32P1Good sep st`) and `(CA, CB)` satisfying `P₂`
(`SwV3BSub32P2Good sep st CA CB`). -/
def SwV3BSub32EnrichedP1P2Supply : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        (∀ (cut : Qv.Q.S.κ → ℝ), (∀ k, 0 < cut k) →
          ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G) (D E : CdxAstraV3BDonorFamily Sel),
            (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
            (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
            SwV3BSub32TwoDonorBankGood sep D E) →
        ∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
            SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x)),
          SwV3BSub32P1Good sep st ∧
          ∃ (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
            (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
            SwV3BSub32P2Good sep st CA CB

/-- **Plain (Non-Enriched) `k = 2` Producer Contract (`SwV3BSub32PlainP1P2Supply`)**:
Same as `SwV3BSub32EnrichedP1P2Supply` without requiring `SwM1DonorSepExtra sep` — directly closes
`CdxAstraV3B_01B5.CdxAstraV3BControlledSupply`. -/
def SwV3BSub32PlainP1P2Supply : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        (∀ (cut : Qv.Q.S.κ → ℝ), (∀ k, 0 < cut k) →
          ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G) (D E : CdxAstraV3BDonorFamily Sel),
            (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
            (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
            SwV3BSub32TwoDonorBankGood sep D E) →
        ∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
            SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x)),
          SwV3BSub32P1Good sep st ∧
          ∃ (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
            (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
            SwV3BSub32P2Good sep st CA CB

/-- Reduces `SwV3BSub32EnrichedP1P2Supply` (`k = 2`) directly to compiled
`SwRootWire_04.SwRootWireEnrichedV3BControlledSupply`. -/
theorem swV3BSub32_enrichedV3BSupply_of_P1_P2
    (hP1P2 : SwV3BSub32EnrichedP1P2Supply) :
    SwRootWireEnrichedV3BControlledSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 sep hClear hHalfway hExtra
  obtain ⟨st, hP1, CA, CB, hP2⟩ := hP1P2 η_fill Qv hLift hFull outCaps probe hε hεA S1 sep hClear hHalfway hExtra
    (swV3BSub32_exists_twoDonorBank_of_stage1 sep hFull probe hClear hHalfway)
  exact swV3BSub32_controlledInvariant_of_P1_P2 sep probe
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1 st hP1 CA CB hP2

/-- Reduces `SwV3BSub32PlainP1P2Supply` (`k = 2`) directly to compiled
`CdxAstraV3B_01B5.CdxAstraV3BControlledSupply`. -/
theorem swV3BSub32_controlledSupply_of_plain_P1_P2
    (hP1P2 : SwV3BSub32PlainP1P2Supply) :
    CdxAstraV3BControlledSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear hHalfway hSep
  obtain ⟨sep⟩ := hSep
  obtain ⟨st, hP1, CA, CB, hP2⟩ := hP1P2 η_fill Qv hLift hFull outCaps probe hε hεA S1 sep hClear hHalfway
    (swV3BSub32_exists_twoDonorBank_of_stage1 sep hFull probe hClear hHalfway)
  exact swV3BSub32_controlledInvariant_of_P1_P2 sep probe
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1 st hP1 CA CB hP2

/-- **Master `k = 2` Endgame Theorem (Route 1 — via audited `SwRootWire_04` / `CdxAstraV3B_01B5`)**:
Closes untouched frozen `Poincare4DModern.Core.hP1A_v3` from `SwV3BSub32EnrichedP1P2Supply` (`P₁ + P₂`). -/
theorem swV3BSub32_hP1A_v3_of_enriched_P1_P2
    (hP1P2 : SwV3BSub32EnrichedP1P2Supply) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply (swV3BSub32_enrichedV3BSupply_of_P1_P2 hP1P2)

/-- **Master `k = 2` Endgame Theorem (Route 2 — via independent `SwV3BSub32_01`)**:
Closes untouched frozen `Poincare4DModern.Core.hP1A_v3` from `SwV3BSub32EnrichedP1P2Supply` (`P₁ + P₂`)
through our independent full-width `b_B` `V3B` `Sub3.2` adapter `SwV3BSub32_01.swV3BSub32_finWhitney_of_v3b`. -/
theorem swV3BSub32_hP1A_v3_of_enriched_P1_P2_via_SwV3BSub32_01
    (hP1P2 : SwV3BSub32EnrichedP1P2Supply) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, hClear, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, ⟨W⟩, F⟩ := swV3BSub32_enrichedV3BSupply_of_P1_P2 hP1P2
    η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 sep hClear hHalfway hExtra
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨D⟩ := swV3BSub32_finWhitney_of_v3b hEx.toFull ownProbe hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 W
    (fun l j => F ⟨l, .inl j⟩) (fun l j => F ⟨l, .inr j⟩)
  obtain ⟨sep2⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  obtain ⟨U⟩ := swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **Plain `k = 2` Endgame Theorem → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**
via `CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply`. -/
theorem swV3BSub32_hP1A_v3_of_plain_P1_P2
    (hP1P2 : SwV3BSub32PlainP1P2Supply) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxAstraV3B_hP1A_v3_of_controlled_supply (swV3BSub32_controlledSupply_of_plain_P1_P2 hP1P2)

end TopDownEndgame

#print axioms swV3BSub32_donorTubeObstacle_isClosed
#print axioms swV3BSub32_donorFamily_assignedExteriorTube
#print axioms swV3BSub32_exists_twoDonorBank_of_stage1
#print axioms swV3BSub32_exists_enriched_stage1_and_twoDonorBank
#print axioms swV3BSub32_sub24StageClearAt_of_stagePaths
#print axioms swV3BSub32_P1_hV3B_of_convex_signed_fiber_images
#print axioms swV3BSub32_controlledInvariant_of_P1_P2
#print axioms swV3BSub32_enrichedV3BSupply_of_P1_P2
#print axioms swV3BSub32_controlledSupply_of_plain_P1_P2
#print axioms swV3BSub32_hP1A_v3_of_enriched_P1_P2
#print axioms swV3BSub32_hP1A_v3_of_enriched_P1_P2_via_SwV3BSub32_01
#print axioms swV3BSub32_hP1A_v3_of_plain_P1_P2

end Poincare4DModern.Core
