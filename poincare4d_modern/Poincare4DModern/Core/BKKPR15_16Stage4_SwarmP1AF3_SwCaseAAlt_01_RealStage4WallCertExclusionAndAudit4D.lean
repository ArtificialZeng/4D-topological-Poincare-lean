/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D

/-!
# `SwCaseAAlt_01`: Unconditional Real-Stage-4 Exclusion of Uncovered Wall-Crossing Certificates & Part (a) Audit
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_01_RealStage4WallCertExclusionAndAudit4D`)

Directly resolves Part (a) of `CLAUDE_LEAD_MSG_32.md` §2 (`CaseASep_07` / `07A` / `08A`):

1. **Unconditional Real-Stage-4 Exclusion of Uncovered `Sub25BInjGlobalWallCrossingCert`**:
   - `swCaseAAlt_isManifoldTransverseAt_of_sign_abs_eq_one`: `|manifoldTransverseSign4D ...| = 1`
     implies `IsManifoldTransverseAt 4`.
   - `swCaseAAlt_sub24_parCap0_open_clear_s2bZopen`: every Stage-0 parallel subcap
     `sub24_parCap0 outCaps S1 ... c` clears the full Stage-2 open obstacle `s2bZopen Qv S1`
     on `OpenD2` directly from `sub24_parCap0_clearances`.
   - `swCaseAAlt_no_globalWallCrossing_of_stage0_pairing`: combines `CaseASep_08A`'s odd-hit parity
     theorem with `CdxUltra25B_38`'s native Stage-0 B–B `SwarmFilledPairing` to prove that for EVERY
     pair of distinct Stage-1 `.parallelTorus` punctures `x ≠ y`,
     `IsEmpty (Sub25BInjGlobalWallCrossingCert (basisB j_x) (basisB j_y) (s2bZopen Qv S1))`!
   - `swCaseAAlt_exists_stage0_threshold_no_globalWallCrossing`: produces the native threshold
     `ε₀` unconditionally from `SwarmP1AStage3ExtraFull` so EVERY Stage-1 handoff `S1` with
     `P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1` and `ε ≤ ε₀` has ZERO uncovered
     global wall-crossing certificates on any distinct pair of Stage-1 parallel B-boundaries!
   - `swCaseAAlt_monotone_S1_and_sep_avoiding_no_globalWallCrossing`: upgrades `Sub24Prot_03B`'s
     unconditional monotone-entry `(S1, hClearV3_CL, hHalfway, sep)` supply (avoiding arbitrary
     admissible `Z_user`, e.g. `cdxUltra25B_angularReserveUnion Qv` or `∅`) with the unconditional
     guarantee that ALL uncovered `Sub25BInjGlobalWallCrossingCert`s (`CaseASep_07` L135/172) are
     provably `IsEmpty`!
2. **Sharp Part (a) Logical Classification (`swCaseAAlt_partA_stage4_certificate_audit`)**:
   - Uncovered `Sub25BInjGlobalWallCrossingCert` (`CaseASep_07` L135/172) is **provably excluded**
     from real Stage-4 inputs by Stage-0 `λ = 0` pairing;
   - The current wide-shell template `CdxUltra25WideGlobalPlanGen` (`CaseASep_07A`) still forces
     all partners to be Case A and hence smooth sliceness of all Stage-1 parallel B-caps in
     `M \ stage3WhitneyObstacle` (`Sub25BInj_04A`);
   - Obstruction certificates NOT excluded by `λ = 0` (`Sub25BInjGlobalSelfPlumbingCert` in
     `CaseASep_07` L155/203, `Sub25BInjSmoothSliceObstructionCert` in `Sub25BInj_04A`) remain
     valid conditional refuters, while **NOT** refuting `V0D03StageAwareCaseAChoice_ClosedLoc`
     absent a compiled realization on a full legal `TwoScaleGenuineSmoothCInfDETInput`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RealStage4WallCertExclusion

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Nonzero oriented transverse intersection sign `|manifoldTransverseSign4D ...| = 1`
unconditionally implies `IsManifoldTransverseAt 4`. -/
lemma swCaseAAlt_isManifoldTransverseAt_of_sign_abs_eq_one
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) (x y : Euc 2)
    (habs : |manifoldTransverseSign4D orient α β x y| = 1) :
    IsManifoldTransverseAt 4 α β x y := by
  intro _
  let e := chartAt Euc4 (α x)
  have hts_ne : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y ≠ 0 := by
    intro h0
    have hzero : manifoldTransverseSign4D orient α β x y = 0 := by
      unfold manifoldTransverseSign4D
      change orient.chartSign e (α x) * transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y = 0
      rw [h0, mul_zero]
    rw [hzero] at habs
    norm_num at habs
  have hdet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap ≠ 0 := by
    intro hd0
    apply hts_ne
    unfold transverseSign
    rw [hd0]
    simp
  exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).mp hdet_ne

/-- Every Stage-0 parallel subcap `sub24_parCap0` clears the entire Stage-2 open obstacle
`s2bZopen Qv S1` on `OpenD2` directly from `sub24_parCap0_clearances`. -/
lemma swCaseAAlt_sub24_parCap0_open_clear_s2bZopen
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1)
    (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2) :
    (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core u ∉ s2bZopen Qv S1 := by
  have hCl := sub24_parCap0_clearances outCaps S1 hClear hG_eq hB_A hB_B c
  have hmem : (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core u ∈
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
  rintro ((hS1 | hObs) | hCr)
  · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
    exact Set.disjoint_left.mp (hCl.2.1 m) hmem hm
  · exact Set.disjoint_left.mp hCl.2.2.2.2.1 hmem hObs
  · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
    exact Set.disjoint_left.mp (hCl.2.2.2.2.2 m) hmem hm

/-- **Stage-0 Pairing Excludes Uncovered Global Wall-Crossing Certificates**:
Given ANY Stage-1 handoff `S1` with `P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1`
and ANY opposite-sign `SwarmFilledPairing` on the Stage-0 parallel B-caps `C, D` for distinct
Stage-1 `.parallelTorus` punctures `x ≠ y`, the uncovered `Sub25BInjGlobalWallCrossingCert` of
`CaseASep_07` L135/172 is **PROVABLY EMPTY**. -/
theorem swCaseAAlt_no_globalWallCrossing_of_stage0_pairing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    {x y : SwarmV5.SwarmStage1ParPunctureIdx S1} (hxy : x ≠ y)
    {η_p : ControlRadius} {K_p : Set M}
    (pair : SwarmV5.SwarmFilledPairing r η_p K_p
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core
      {p : ClosedD2 × ClosedD2 |
        (x, p.1) ≠ (y, p.2) ∧
        (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core p.1 =
          (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc)
        (discCoreMap4D (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc) p.1.1 p.2.1)) :
    IsEmpty (Sub25BInjGlobalWallCrossingCert
      ((S1.T x.1).stage.toThickened.basisB (x.2.1.cast (hG_eq x.1).symm))
      ((S1.T y.1).stage.toThickened.basisB (y.2.1.cast (hG_eq y.1).symm))
      (s2bZopen Qv S1)) := by
  let C₁ : SmoothCap4D ((S1.T x.1).stage.toThickened.basisB (x.2.1.cast (hG_eq x.1).symm)) :=
    sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)
  let C₂ : SmoothCap4D ((S1.T y.1).stage.toThickened.basisB (y.2.1.cast (hG_eq y.1).symm)) :=
    sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)
  let S_pair : Set (ClosedD2 × ClosedD2) :=
    {p | (x, p.1) ≠ (y, p.2) ∧ C₁.disc.core p.1 = C₂.disc.core p.2}
  let S_hit : Set (ClosedD2 × ClosedD2) :=
    {p | C₁.disc.core p.1 = C₂.disc.core p.2}
  have hS_eq : S_pair = S_hit := by
    ext p
    simp only [S_pair, S_hit, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro _ hEq
    exact hxy (congrArg Prod.fst hEq)
  have hFin : S_hit.Finite := hS_eq ▸ pair.finite
  have hTransv : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1 := by
    intro u v huv
    have hp : (u, v) ∈ S_pair := ⟨fun h => hxy (congrArg Prod.fst h), huv⟩
    exact swCaseAAlt_isManifoldTransverseAt_of_sign_abs_eq_one P.orient
      (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1 (pair.sign_abs ⟨(u, v), hp⟩)
  let eS : S_hit → {p : ClosedD2 × ClosedD2 |
      (x, p.1) ≠ (y, p.2) ∧
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core p.1 =
        (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core p.2} :=
    fun p => ⟨p.1, ⟨fun h => hxy (congrArg Prod.fst h), p.2⟩⟩
  let inv : S_hit → S_hit := fun p => ⟨(pair.inv (eS p)).1, (pair.inv (eS p)).2.2⟩
  have hInv : Function.Involutive inv := fun p => by
    apply Subtype.ext
    have he : eS (inv p) = pair.inv (eS p) := Subtype.ext rfl
    change (pair.inv (eS (inv p))).1 = p.1
    rw [he, pair.involutive]
  have hNoFix : ∀ p : S_hit, inv p ≠ p := by
    intro p hfix
    have hval : (pair.inv (eS p)).1 = (eS p).1 := congrArg (fun q : S_hit => q.1) hfix
    have hfix' : pair.inv (eS p) = eS p := Subtype.ext hval
    have hopp := pair.opposite (eS p)
    rw [hfix'] at hopp
    have habs := pair.sign_abs (eS p)
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with h1 | h1 <;>
      rw [h1] at hopp <;> norm_num at hopp
  exact caseASep_no_globalWallCrossing_of_paired_transverse_caps C₁ C₂
    (swCaseAAlt_sub24_parCap0_open_clear_s2bZopen outCaps S1 hClear hG_eq hB_A hB_B (x, true))
    (swCaseAAlt_sub24_parCap0_open_clear_s2bZopen outCaps S1 hClear hG_eq hB_A hB_B (y, true))
    hFin hTransv inv hInv hNoFix

/-- **Native Threshold Unconditional Exclusion (`swCaseAAlt_exists_stage0_threshold_no_globalWallCrossing`)**:
Unconditionally from `SwarmP1AStage3ExtraFull`, produces a positive offset threshold `ε₀` such that
for EVERY `outCaps`, EVERY `ε ≤ ε₀`, EVERY Stage-1 handoff `S1` satisfying
`P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1`, and EVERY pair of distinct Stage-1
`.parallelTorus` punctures `x ≠ y`, the uncovered `Sub25BInjGlobalWallCrossingCert` of
`CaseASep_07` L135/172 is **UNCONDITIONALLY EMPTY**! -/
theorem swCaseAAlt_exists_stage0_threshold_no_globalWallCrossing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε₀ i ∧ ε₀ i ≤ 1 / 4) ∧
      ∀ (outCaps : Sub24OutwardCaps Qv hLift)
        {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
        (_hε_le : ∀ i, ε i ≤ ε₀ i)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 →
        ∀ (x y : SwarmV5.SwarmStage1ParPunctureIdx S1), x ≠ y →
          IsEmpty (Sub25BInjGlobalWallCrossingCert
            ((S1.T x.1).stage.toThickened.basisB (x.2.1.cast (S1.stage1_basis_props x.1).1.symm))
            ((S1.T y.1).stage.toThickened.basisB (y.2.1.cast (S1.stage1_basis_props y.1).1.symm))
            (s2bZopen Qv S1)) := by
  obtain ⟨ε₀, hε₀, hPairAll⟩ := cdxUltra25B_exists_stage0_BB_pairing (Qv := Qv) (hLift := hLift) hFull
  refine ⟨ε₀, hε₀, fun outCaps ε hε_le S1 hClear x y hxy => ?_⟩
  choose hG_eq _ hB_A hB_B using S1.stage1_basis_props
  have hOff : ∀ z : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel z.1 z.2.1 z.2.2
      let α := S1.parTorusAlpha z.1 z.2.1 z.2.2
      |8 * α| < ε₀ ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε₀ ⟨l, extra05_capBIdx Qv l⟩ := fun z =>
    ⟨lt_of_lt_of_le (hClear.1 z).2.2.2.1 (hε_le _), lt_of_lt_of_le (hClear.1 z).2.2.2.2 (hε_le _)⟩
  obtain ⟨_, _, _, hBB⟩ := hPairAll outCaps S1 hOff hG_eq hB_A hB_B
  obtain ⟨pair, _⟩ := hBB x y
  exact swCaseAAlt_no_globalWallCrossing_of_stage0_pairing outCaps S1 hClear hG_eq hB_A hB_B hxy pair

/-- **Zero-Hypothesis Real-Stage-4 Monotone Supply + Unconditional Wall-Cert Exclusion**:
Directly from closed Frontier #2's `Sub24ProtStage3Extra` and ANY admissible `Z_user`
(e.g., `∅` or `cdxUltra25B_angularReserveUnion Qv`), produces the FULL monotone-entry Stage-1 +
Round-1 separated-cap bundle `(oc, probe, ε, hε, hεA, S1, hClearV3_CL, hHalfway, hSep)` (matching
`Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding`) **TOGETHER WITH** the unconditional
theorem that EVERY distinct pair of Stage-1 `.parallelTorus` B-boundaries has
`IsEmpty (Sub25BInjGlobalWallCrossingCert ... (s2bZopen Qv S1))`! -/
theorem swCaseAAlt_monotone_S1_and_sep_avoiding_no_globalWallCrossing
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (Z_user : Set M) (hZuser_cl : IsClosed Z_user)
    (hZuser_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_user)
    (hZuser_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_user) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) ∧
      (∀ (x y : SwarmV5.SwarmStage1ParPunctureIdx S1), x ≠ y →
        IsEmpty (Sub25BInjGlobalWallCrossingCert
          ((S1.T x.1).stage.toThickened.basisB (x.2.1.cast (S1.stage1_basis_props x.1).1.symm))
          ((S1.T y.1).stage.toThickened.basisB (y.2.1.cast (S1.stage1_basis_props y.1).1.symm))
          (s2bZopen Qv S1))) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_user
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZuser_cl
  have hZcar_whit : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (Qv.Q.S.whitney k).core) oc.toF3S2.clean.carrierUnion := fun k =>
    disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
        (oc.toF3S2.clean.capB_disj_whitney m k).symm
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((hZcar_whit k).union_right (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZuser_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    ((((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZuser_col k))
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  have hSphUnion_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) :=
    sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph₀
  obtain ⟨bundle⟩ := sub24_exists_preS1_narrowBundle Qv hLift hEx
    oc.toF3S2.carrierUnion_closed (fun k => (hZcar_whit k).symm) sph₀ hSphUnion_cl
  obtain ⟨S1, hClearV3_CL, hHalfway, hSphTor, hSphForRet, hSphLoc, hρ_le, hδ_le, hZfor_disj⟩ :=
    sub24Prot_exists_monotone_stage1_handoff_V3 η_fill Qv hLift hEx oc sph₀
      ε (fun i => (hε_bounds i).1)
      Z_extra hZextra_cl hZextra_whit hZextra_col
      bundle.Z_for bundle.hZfor_cl bundle.hZfor_whit bundle.hZfor_col
      bundle.ρ_cap bundle.hρ_cap bundle.δ_cap bundle.hδ_cap
  let hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩ :=
    fun x => ⟨(hClearV3_CL.1.1.1 x).2.2.2.1, (hClearV3_CL.1.1.1 x).2.2.2.2⟩
  let F := extra05E_combinedCapFamily hε_bounds S1 hOff
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3_CL.1.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hε_capA
    S1 hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear_car C0
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass012A_rawFamily_narrowShell_256 Qv hLift hEx oc probe sph₀ bundle
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.2
      hSphTor hSphForRet hSphLoc hρ_le hδ_le hZfor_disj C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  let G_all : ∀ l : Qv.Q.S.κ,
      Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
        (sph l).x_hit.1 (Set.range (sph l).sphere.core) := fun l =>
    sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l
  have hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) :=
    fun k j hpar => sub24_guardData_nar_disj_notCar hEx bundle S1 hρ_le hδ_le hZfor_disj k j
      (hHalfway.parTorus_not_mem_carrier k j hpar)
  have hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :=
    sub24Prot_exact_sep_of_pass2A Qv hLift hFull oc probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.1.2.2.1 hClearV3_CL.2
      hHalfway sph G_all hPar_disj_Dnar hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  refine ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hHalfway, hSep, fun x y hxy => ?_⟩
  choose hG_eq _ hB_A hB_B using S1.stage1_basis_props
  have hNative : CdxUltra25BPairingInSlab (Qv := Qv) (F.cap (Sum.inl (x, true))).disc.core
      (F.cap (Sum.inl (y, true))).disc.core
      (cdxUltra25B_nativeHits F (Sum.inl (x, true)) (Sum.inl (y, true)))
      (cdxUltra25B_nativeSign F (Sum.inl (x, true)) (Sum.inl (y, true))) Z_slab :=
    ⟨pair (Sum.inl (x, true)) (Sum.inl (y, true)),
      fun p => hZsl_disc (Sum.inl (x, true)) (Sum.inl (y, true)) p⟩
  obtain ⟨pairStage0, _⟩ :=
    cdxUltra25B_stage0_BB_pair_of_native oc hε_bounds S1 hOff hG_eq hB_A hB_B Z_slab x y hNative
  exact swCaseAAlt_no_globalWallCrossing_of_stage0_pairing oc S1 hClear_car hG_eq hB_A hB_B hxy pairStage0

end RealStage4WallCertExclusion

section PartAUnifiedAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Part (a) Master Classification (`swCaseAAlt_partA_stage4_certificate_audit`)**:
Combines our unconditional real-Stage-4 wall-crossing exclusion with `CaseASep_07`, `CaseASep_07A`,
and `Sub25BInj_04A` into one clean audit theorem:
1. Uncovered `Sub25BInjGlobalWallCrossingCert` (`CaseASep_07` L135/172) is **provably empty** on
   every monotone-entry real Stage-4 Stage-1 handoff (for arbitrary admissible `Z_user`, including
   `cdxUltra25B_angularReserveUnion Qv`).
2. On the current wide-shell template (`CdxUltra25WideGlobalPlanGen`), every plan forces all
   partners to be Case A (`CaseASep_07A`) and hence forces every Stage-1 `.parallelTorus` B-cap
   to bound a smooth embedded slice disc (`Sub25BInjIsSmoothSliceDisc4D`) in `M \ stage3WhitneyObstacle`
   (`Sub25BInj_04A`).
3. Conditional obstructions NOT excluded by `λ = 0` (`Sub25BInjGlobalSelfPlumbingCert` in
   `CaseASep_07` L155/203, `Sub25BInjSmoothSliceObstructionCert` in `Sub25BInj_04A`) still
   conditionally refute `V0D03StageAwareCaseAChoice_ClosedLoc`, without falsely claiming
   unconditional refutation absent a full legal `TwoScaleGenuineSmoothCInfDETInput` realization. -/
theorem swCaseAAlt_partA_stage4_certificate_audit
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (Z_user : Set M) (hZuser_cl : IsClosed Z_user)
    (hZuser_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_user)
    (hZuser_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_user) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) ∧
      -- (1) Uncovered wall-crossing certificates are unconditionally empty on `S1`:
      (∀ (x y : SwarmV5.SwarmStage1ParPunctureIdx S1), x ≠ y →
        IsEmpty (Sub25BInjGlobalWallCrossingCert
          ((S1.T x.1).stage.toThickened.basisB (x.2.1.cast (S1.stage1_basis_props x.1).1.symm))
          ((S1.T y.1).stage.toThickened.basisB (y.2.1.cast (S1.stage1_basis_props y.1).1.symm))
          (s2bZopen Qv S1))) ∧
      -- (2) Any wide-shell plan forces Case A + smooth slice discs on all Stage-1 parallel B-caps:
      (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1),
        CdxUltra25BNoPuncturesOrCoreEntry sep →
        CdxUltra25BSelectedCaseA sep ∧
        ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
          S1.isParTorus k (j.cast (sep.hG_eq k)) →
          Sub25BInjIsSmoothSliceDisc4D (cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j))) ∧
      -- (3) Self-plumbing & smooth-slice certs remain valid conditional refuters (not excluded by λ=0):
      ((∀ {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus},
          Sub25BInjGlobalSelfPlumbingCert ((S1.T kx).stage.toThickened.basisB jx) (s2bZopen Qv S1) →
          (∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
            S1.isParTorus kx (jx.cast (hG_eq kx))) →
          ¬ V0D03StageAwareCaseAChoice_ClosedLoc) ∧
       (∀ {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus},
          Sub25BInjSmoothSliceObstructionCert ((S1.T kx).stage.toThickened.basisB jx) (s2bZopen Qv S1) →
          (∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
            S1.isParTorus kx (jx.cast (hG_eq kx))) →
          ¬ V0D03StageAwareCaseAChoice_ClosedLoc)) := by
  obtain ⟨oc, probe, ε, hε, hεA, S1, hClearV3_CL, hHalfway, hSep, hNoWall⟩ :=
    swCaseAAlt_monotone_S1_and_sep_avoiding_no_globalWallCrossing η_fill Qv hLift hEx
      Z_user hZuser_cl hZuser_whit hZuser_col
  have hClearCore : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 :=
    ⟨v0Stage1ClearV3_mono_Z Set.subset_union_left hClearV3_CL.1, hClearV3_CL.2⟩
  refine ⟨oc, probe, ε, hε, hεA, S1, hClearV3_CL, hHalfway, hSep, hNoWall, ?_, ?_, ?_⟩
  · intro sep hReady
    have hCaseA : CdxUltra25BSelectedCaseA sep :=
      caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA hReady
    refine ⟨hCaseA, fun k j hpar => ?_⟩
    obtain ⟨_, _, _, _, _, hSlice⟩ :=
      sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc sep hCaseA k j hpar
    exact hSlice
  · intro kx jx H hpar hV0
    have hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1) :=
      let ⟨sep⟩ := hSep; ⟨sep.toNoPar⟩
    exact (caseASep_refute_all_ten_targets_of_selfPlumbing hEx.toFull probe hε hεA
      hClearCore hNoPar hSep H hpar).2.1 hV0
  · intro kx jx H hpar hV0
    obtain ⟨sep', G, Sel, hSel⟩ := hV0 η_fill Qv hLift hEx.toFull oc probe hε hεA S1 hClearCore hSep
    have hCaseA : CdxUltra25BSelectedCaseA sep' := ⟨G, Sel, hSel⟩
    obtain ⟨C, hInj, hOpen, _, _, _⟩ :=
      sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc sep' hCaseA kx jx (hpar sep'.hG_eq)
    exact sub25BInj_no_embedded_cap_of_smoothSliceCert H C hOpen hInj

end PartAUnifiedAudit

#print axioms swCaseAAlt_isManifoldTransverseAt_of_sign_abs_eq_one
#print axioms swCaseAAlt_sub24_parCap0_open_clear_s2bZopen
#print axioms swCaseAAlt_no_globalWallCrossing_of_stage0_pairing
#print axioms swCaseAAlt_exists_stage0_threshold_no_globalWallCrossing
#print axioms swCaseAAlt_monotone_S1_and_sep_avoiding_no_globalWallCrossing
#print axioms swCaseAAlt_partA_stage4_certificate_audit

end Poincare4DModern.Core
