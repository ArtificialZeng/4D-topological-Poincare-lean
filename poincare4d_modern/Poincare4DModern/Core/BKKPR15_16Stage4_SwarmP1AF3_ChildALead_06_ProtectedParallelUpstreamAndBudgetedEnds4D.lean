/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_05_UpstreamParallelTorusAndBalancedKink4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_NormalizedPrepared4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_96_PositiveChildAWithBudgetedChildBEnds4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D

/-!
# Frontier #3 `ChildA` Positive-Genus Lead — Module 06: Protected Monotone-Entry `.parallelTorus` Upstream & Budgeted `ChildB`-Ends Validation
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_06_ProtectedParallelUpstreamAndBudgetedEnds4D`)

Bridges two complementary lanes of the positive-genus nonvacuous upstream program:

1. **Zero-Hypothesis Protected Normalized Whitney Collision (`Sub24ProtStage3Extra` + `Subsingleton κ`)**:
   - `childALead_06_concrete_protected_normalized_whitney_hit`:
     On concrete `a4WitnessDETInput`, combines `CdxAstra25_ProtectedWhitneyCharts4D`,
     `CdxAstra25_ProtectedBandTransport4D`, and `CdxAstra25_NormalizedPrepared4D` to produce a
     **zero-hypothesis** prepared witness `(Qv_n, hLift_n, k, u', v')` carrying ALL 5 fields of
     `Sub24ProtStage3Extra` (including literal `bandStart = 7 / 16`, `body_disc_core`,
     `body_own_core_inj`, and `body_quarter_chart`), `Subsingleton Qv_n.Q.S.κ`, AND a genuine
     Whitney-core self-collision `u' ≠ v' ∧ (Qv_n.Q.S.whitney k).core u' = (Qv_n.Q.S.whitney k).core v'`
     strictly outside `⋃ l, Qv_n.swarmClosedTorusCarrier l`.
   - `childALead_06_upstream_a4_protected_monotone_parallelTorus`:
     Feeds `(Qv_n, hLift_n, hProt_n)` directly into `Sub24Prot_02C2.sub24Prot_exists_monotone_stage1_handoff_V3`
     to produce a **zero-hypothesis** monotone-entry Stage-1 handoff `S1` on `a4WitnessDETInput` with:
     - `Sub24ProtStage3Extra` and `Subsingleton Qv_n.Q.S.κ`,
     - an ACTUAL `.parallelTorus` branch `S1.isParTorus k j₀` and `0 < (S1.T k).stage.toThickened.genus`,
     - literal `V0Stage1ClearV3_ClosedLoc` clearing `Z_core ∪ Z_user`,
     - literal `Sub24ProtStage1HalfwayNeck Qv_n hLift_n S1` (with `parTorus_not_mem_carrier` and
       `outer_collar_eq`, ready to plug directly into `Sub24Prot_03A` / `Sub24Prot_03B`!).

2. **Real Nonempty `s2bZcore sep` → Derived `p : S2BPuncIdx Sel'` → Full `Cdx25P1_52` + `Cdx25B_96` Validation**:
   - `childALead_06_kink_branchA_of_no_BB_hits_fires_cdx25B_96` &
     `childALead_06_kink_branchA_of_caseA_fires_cdx25B_96`:
     Given ANY legal separator `sep` with `S1.isParTorus k j` and ANY `G` with zero B–B hits
     (or any `(G, Sel, hCaseA)`, even vacuous `Sel.P = ∅`) and any positive seam budget `C > 0`,
     inserts a balanced 2-kink on an explicit A-branch respecting real nonempty `s2bZcore sep`,
     derives `p : S2BPuncIdx Sel'` (`p.1.2.1.isRight = false`, zero postulated `p`), and fires
     `Cdx25B_96.cdx25B_positive_actual_childA_budgeted_childB_ends` (certifying `D, j_g, CA,
     p → j_g, 0 < g, PathSpec, OutCor, coreEntry, Sph, A, d, E, Cdx25BActualBudgetedSeamReady,
     Cdx25BWideExitReady, E ∩ ChildA = ∅, E ∩ A = ∅` on that identical `D`!).
   - `childALead_06_sep_of_actual_parallelTorus_gives_derived_A_puncture_and_forced_B_counterexample`:
     Given ANY literal `sep : Extra05Round1SeparatedCapsV2` with `S1.isParTorus k j` (no `hB`
     assumed!), produces BOTH a derived puncture `p : S2BPuncIdx Sel` on an A-branch with real
     nonempty `s2bZcore sep p.1` AND a legal generic family on the exact same `sep` whose every
     puncture selection retains a B-partner (`¬ ∀ q, (Sel.partner q.1 q.2).1.2.1.isRight = false`),
     making the exact role of `hB` / `V0D03` transparent.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Zero-Hypothesis Protected Normalized Whitney Collision & Monotone Stage-1 Handoff -/

section ProtectedNormalizedParallelUpstream

/-- **Zero-Hypothesis Concrete Protected Normalized Whitney Collision (`Sub24ProtStage3Extra` + `Subsingleton κ`)**:
Starts from `a4WitnessDETInput`, constructs a protected Stage-3 witness with a genuine Whitney-core
self-collision, and renormalizes `bandStart` back to literal `7 / 16` via `CdxAstra25_ProtectedBandTransport4D`
+ `CdxAstra25_NormalizedPrepared4D`, preserving EVERY field of `Sub24ProtStage3Extra`. -/
theorem childALead_06_concrete_protected_normalized_whitney_hit (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv_n : P1APreparedStage3Output_v5 η P)
      (hLift_n : SwarmCliffordModelLiftEq_v5 Qv_n)
      (k : Qv_n.Q.S.κ) (u' v' : ClosedD2),
      Subsingleton Qv_n.Q.S.κ ∧
      Sub24ProtStage3Extra η P Qv_n hLift_n ∧
      u' ≠ v' ∧
      (Qv_n.Q.S.whitney k).core u' = (Qv_n.Q.S.whitney k).core v' ∧
      (Qv_n.Q.S.whitney k).core u' ∉ ⋃ l, Qv_n.swarmClosedTorusCarrier l := by
  intro P
  obtain ⟨Qv, hLift, R, k, u, v, hprot, hSubsing, hFullR, hChartsR, huv, hHit, hNotCar⟩ :=
    cdxAstra25_concrete_protected_whitney_hit η
  have hlo : ∀ l : R.prepared.Q.S.κ, (7 : ℝ) / 16 ≤ R.prepared.Q.bandStart l := fun l => by
    change (7 : ℝ) / 16 ≤ R.band l
    simpa only [hprot.bandStart_eq l] using R.band_ge l
  have hhi : ∀ l : R.prepared.Q.S.κ, R.prepared.Q.bandStart l < 1 / 2 := fun l =>
    R.band_lt l
  let bp : ∀ l : R.prepared.Q.S.κ, CdxAstra25BandParam (R.prepared.Q.bandStart l) := fun l =>
    cdxAstra25_bandParam (hlo l) (hhi l)
  let a : R.prepared.Q.S.κ → SwarmInteriorPunctureParam := fun l =>
    (bp l).toSwarmInteriorPunctureParam
  let Qv_n : P1APreparedStage3Output_v5 η P :=
    cdxAstra25_normPrepared R.prepared a (fun l => (bp l).zero) (fun l => (bp l).lt_band_iff)
  let hLiftR : SwarmCliffordModelLiftEq_v5 R.prepared := R.lift hLift
  let hLift_n : SwarmCliffordModelLiftEq_v5 Qv_n := {
    body_thickening_eq := hLiftR.body_thickening_eq
    puncture_framing_eq := hLiftR.puncture_framing_eq
    basisA_map_eq := hLiftR.basisA_map_eq
    basisB_map_eq := hLiftR.basisB_map_eq
  }
  have hFull_n : SwarmP1AStage3ExtraFull η P Qv_n hLift_n := {
    capA_matches_model_collar := hFullR.capA_matches_model_collar
    cap_inner_disj_own_body := hFullR.cap_inner_disj_own_body
    cornerChart_imgBall_pairwise_disjoint := hFullR.cornerChart_imgBall_pairwise_disjoint
    cornerChart_lf := hFullR.cornerChart_lf
    cap_outer_meridian_disj := hFullR.cap_outer_meridian_disj
  }
  have hProt_n : Sub24ProtStage3Extra η P Qv_n hLift_n := {
    toFull := hFull_n
    bandStart_eq := fun _ => rfl
    body_disc_core := fun l => cdxAstra25_band_body_disc_core hChartsR l (bp l) (hlo l)
    body_own_core_inj := fun l => cdxAstra25_band_body_own_inj hChartsR l (bp l)
    body_quarter_chart := fun l => by
      obtain ⟨D, hD, hzero, hcov, hquarter⟩ :=
        cdxAstra25_band_body_quarter_chart hChartsR l (bp l) (hlo l)
      refine ⟨D, hD, hzero, hcov, fun w hw => ?_⟩
      change discCoreMap4D (cdxAstra25_paramWhitney (R.prepared.Q.S.whitney l) (a l)) (D.φ w) = _
      rw [cdxAstra25_paramWhitney_coreMap]
      exact hquarter w hw
  }
  let u' : ClosedD2 := (a k).discEquiv.symm u
  let v' : ClosedD2 := (a k).discEquiv.symm v
  have huv' : u' ≠ v' := fun h => huv ((a k).discEquiv.symm.injective h)
  have hu_eq : (Qv_n.Q.S.whitney k).core u' = (R.prepared.Q.S.whitney k).core u := by
    change (R.prepared.Q.S.whitney k).core ((a k).discEquiv ((a k).discEquiv.symm u)) = _
    rw [(a k).discEquiv.apply_symm_apply]
  have hv_eq : (Qv_n.Q.S.whitney k).core v' = (R.prepared.Q.S.whitney k).core v := by
    change (R.prepared.Q.S.whitney k).core ((a k).discEquiv ((a k).discEquiv.symm v)) = _
    rw [(a k).discEquiv.apply_symm_apply]
  refine ⟨Qv_n, hLift_n, k, u', v', hSubsing, hProt_n, huv',
    hu_eq.trans (hHit.trans hv_eq.symm), ?_⟩
  rw [hu_eq]
  intro hmem
  exact hNotCar hmem

/-- **Zero-Hypothesis Protected Monotone-Entry `.parallelTorus` Upstream on `a4WitnessDETInput`**:
Starts from `childALead_06_concrete_protected_normalized_whitney_hit`, builds outward caps, foreign
base probe, pre-Stage-1 Round-1 spheres, and runs `Sub24Prot_02C2.sub24Prot_exists_monotone_stage1_handoff_V3`
to deliver a **zero-hypothesis** monotone-entry Stage-1 handoff `S1` carrying:
- literal `Sub24ProtStage3Extra` and `Subsingleton Qv_n.Q.S.κ`,
- an ACTUAL `.parallelTorus` branch `S1.isParTorus k j₀` and `0 < (S1.T k).stage.toThickened.genus`,
- literal `V0Stage1ClearV3_ClosedLoc`, and
- literal `Sub24ProtStage1HalfwayNeck Qv_n hLift_n S1` (with `parTorus_not_mem_carrier` + `outer_collar_eq`). -/
theorem childALead_06_upstream_a4_protected_monotone_parallelTorus :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv_n : P1APreparedStage3Output_v5 η P)
      (hLift_n : SwarmCliffordModelLiftEq_v5 Qv_n)
      (oc : Sub24OutwardCaps Qv_n hLift_n)
      (probe : Sub24ForeignBaseProbe Qv_n hLift_n)
      (ε : SwarmV5.SwarmV4CapLabel Qv_n → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv_n hLift_n)
      (k : Qv_n.Q.S.κ) (j₀ : Fin (S1.C k).g),
      Subsingleton Qv_n.Q.S.κ ∧
      Sub24ProtStage3Extra η P Qv_n hLift_n ∧
      S1.isParTorus k j₀ ∧
      0 < (S1.T k).stage.toThickened.genus ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      (∀ l, ε ⟨l, extra05_capAIdx Qv_n l⟩ ≤ oc.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv_n) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv_n hLift_n S1 := by
  intro η_fill η P
  obtain ⟨Qv_n, hLift_n, k, u', v', hSubsing, hProt_n, huv', hHit', _⟩ :=
    childALead_06_concrete_protected_normalized_whitney_hit η
  have hFull_n := hProt_n.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv_n hLift_n hFull_n
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv_n hLift_n hFull_n
  obtain ⟨ε₀, hε₀, _⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv_n hLift_n hFull_n
  let ε : SwarmV5.SwarmV4CapLabel Qv_n → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨l, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨l, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos l)),
        (min_le_left _ _).trans (hε₀ ⟨l, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨l, Sum.inr j⟩
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv_n l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let Z_core : Set Euc4 :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv_n
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv_n hLift_n hFull_n)
  have hZcore_whit : ∀ l : Qv_n.Q.S.κ, Disjoint (Set.range (Qv_n.Q.S.whitney l).core) Z_core :=
    fun l =>
      ((disjoint_iUnion_right.mpr fun m =>
          Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m l).symm
            (oc.toF3S2.clean.capB_disj_whitney m l).symm).union_right
        (probe.hDisj_whitney l)).union_right
        (extra05E_crescentUnion_disj_whitney Qv_n hLift_n l)
  have hZcore_col : ∀ l : Qv_n.Q.S.κ, Disjoint (Set.range (Qv_n.Q.S.outerCollar l).collarMap) Z_core :=
    fun l =>
      ((disjoint_iUnion_right.mpr fun m =>
          Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m l).symm
            (oc.toF3S2.clean.capB_disj_collar m l).symm).union_right
        (probe.hDisj_collar l)).union_right
        (extra05E_crescentUnion_disj_collar Qv_n hLift_n l)
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv_n hLift_n hFull_n oc
  obtain ⟨S1, hClearV3_CL, hHalfway, _, _, _, _, _, _⟩ :=
    sub24Prot_exists_monotone_stage1_handoff_V3 η_fill Qv_n hLift_n hProt_n oc sph₀
      ε (fun i => (hε_bounds i).1) Z_core hZcore_cl hZcore_whit hZcore_col
      (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
      (fun _ => 1) (fun _ => one_pos) (fun _ _ => 1) (fun _ _ => one_pos)
  obtain ⟨i₁, i₂, _, _, hPar⟩ :=
    cdxUltra25_positiveJoint_stage1_collision_forces_parallel
      S1 (k := k) (l := k) (u := u') (v := v') (fun h => huv' (congrArg Prod.snd h)) hHit'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (S1.C k).g, S1.isParTorus k j₀ := by
    rcases hPar with h1 | h2
    · exact ⟨i₁, h1⟩
    · exact ⟨i₂, h2⟩
  obtain ⟨hg, _⟩ := S1.stage1_basis_props k
  have hpos : 0 < (S1.T k).stage.toThickened.genus := by
    rw [hg]; exact (S1.C k).hg
  exact ⟨Qv_n, hLift_n, oc, probe, ε, S1, k, j₀,
    hSubsing, hProt_n, hj₀, hpos, hε_bounds, hεA, hClearV3_CL, hHalfway⟩

end ProtectedNormalizedParallelUpstream

/-! ## Section 2: Real Nonempty `s2bZcore sep` → Derived `p : S2BPuncIdx Sel'` → `Cdx25B_96` Budgeted ChildB Ends -/

section BudgetedChildBEndsValidation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Balanced 2-Kink on Explicit A-Branch of Any B–B-Free Family Fires `Cdx25B_96` Budgeted ChildB Ends**:
Given ANY legal separator `sep` with `S1.isParTorus k j`, ANY generic family `G` with zero B–B hits,
and ANY positive seam budget `C > 0`, inserts a balanced 2-kink on the explicit A-branch respecting
the real nonempty core obstacle `s2bZcore sep`, derives `p : S2BPuncIdx Sel'` (`p.1.2.1.isRight = false`,
zero postulated `p`), and fires `Cdx25B_96.cdx25B_positive_actual_childA_budgeted_childB_ends` on that
exact derived `p` and identical `D`! -/
theorem childALead_06_kink_branchA_of_no_BB_hits_fires_cdx25B_96
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j)
    (G : Cdx25p1CorridorGenericFamily sep)
    (hNoBB : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (a b : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true → (x, a) ≠ (y, b) →
      (G.C x).disc.core a ≠ (G.C y).disc.core b)
    {C : ℝ} (hC : 0 < C) :
    ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
      (p : S2BPuncIdx Sel'),
      (∀ q : S2BPuncIdx Sel', (Sel'.partner q.1 q.2).1.2.1.isRight = false) ∧
      p.1.2.1.isRight = false ∧
      (s2bZcore sep p.1).Nonempty ∧
      ∃ (D : CdxUltra25SelectedWideBodyData Sel') (j_g : Fin (D.Body.branch p.1).genus)
        (CA : Extra05ESub25ChildAData D.Body),
        cdx25p1_selectedPunc D p.1 j_g = p ∧
        0 < (D.B.branch p.1).g ∧
        Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
        Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
        (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)) ∧
        let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1, j_g⟩
        ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
          (A : Cdx25B2RegularAnnulus M) (d : ℝ) (E : Cdx25B2RegularAnnulus M),
          Cdx25BActualBudgetedSeamReady D.B p.1 (D.f p.1 j_g) C Sph A ∧
          Cdx25BWideExitReady D.B p.1 (D.f p.1 j_g) Sph d ∧
          E.F = cdx25p1_nativeExit D i d ∧
          (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
            cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 j_g)
              (D.GN.glued (cdx25p1_selectedPunc D p.1 j_g)).sgnV1
                (cdxUltra25_wideExitRawFramed d (1, q))) ∧
          (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            ((D.Body.branch p.1).bB j_g).map q) ∧
          Disjoint (E.F '' cdx25B_annulus) (cdx25p1_actualChildAFullUnion D CA) ∧
          Disjoint (E.F '' cdx25B_annulus) (A.F '' cdx25B_annulus) := by
  obtain ⟨G', Sel', p, hCaseA', hpA, hObs, _⟩ :=
    childALead_05_kink_branchA_of_no_BB_hits_fires_cdx25p1_52
      Qv hLift hFull outCaps probe hε hεA S1 hClear sep hpar G hNoBB
  exact ⟨G', Sel', p, hCaseA', hpA, hObs,
    cdx25B_positive_actual_childA_budgeted_childB_ends
      hFull probe hε hεA hClear hCaseA' p hC⟩

/-- **Corollary from Any All-Case-A `(G, Sel, hCaseA)` Directly into `Cdx25B_96`**:
Extracts zero B–B hits directly from `(Sel, hCaseA)` (no extra full-family embeddedness!) and
fires `Cdx25B_96.cdx25B_positive_actual_childA_budgeted_childB_ends` on a genuinely derived
`p : S2BPuncIdx Sel'` under real nonempty `s2bZcore sep`. -/
theorem childALead_06_kink_branchA_of_caseA_fires_cdx25B_96
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {C : ℝ} (hC : 0 < C) :
    ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
      (p : S2BPuncIdx Sel'),
      (∀ q : S2BPuncIdx Sel', (Sel'.partner q.1 q.2).1.2.1.isRight = false) ∧
      p.1.2.1.isRight = false ∧
      (s2bZcore sep p.1).Nonempty ∧
      ∃ (D : CdxUltra25SelectedWideBodyData Sel') (j_g : Fin (D.Body.branch p.1).genus)
        (CA : Extra05ESub25ChildAData D.Body),
        cdx25p1_selectedPunc D p.1 j_g = p ∧
        0 < (D.B.branch p.1).g ∧
        Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
        Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
        (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)) ∧
        let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1, j_g⟩
        ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
          (A : Cdx25B2RegularAnnulus M) (d : ℝ) (E : Cdx25B2RegularAnnulus M),
          Cdx25BActualBudgetedSeamReady D.B p.1 (D.f p.1 j_g) C Sph A ∧
          Cdx25BWideExitReady D.B p.1 (D.f p.1 j_g) Sph d ∧
          E.F = cdx25p1_nativeExit D i d ∧
          (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
            cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 j_g)
              (D.GN.glued (cdx25p1_selectedPunc D p.1 j_g)).sgnV1
                (cdxUltra25_wideExitRawFramed d (1, q))) ∧
          (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            ((D.Body.branch p.1).bB j_g).map q) ∧
          Disjoint (E.F '' cdx25B_annulus) (cdx25p1_actualChildAFullUnion D CA) ∧
          Disjoint (E.F '' cdx25B_annulus) (A.F '' cdx25B_annulus) :=
  childALead_06_kink_branchA_of_no_BB_hits_fires_cdx25B_96
    Qv hLift hFull outCaps probe hε hεA S1 hClear sep hpar G
    (childALead_05_no_BB_hits_of_caseA_selection Sel hCaseA) hC

/-- **Sharp `hB`-Free Audit on Any Literal `sep` with Actual `S1.isParTorus k j`**:
Without assuming `hB` or `hCaseA`, ANY literal `sep : Extra05Round1SeparatedCapsV2` with an actual
`.parallelTorus` branch `S1.isParTorus k j` simultaneously yields:
1. a derived puncture `p : S2BPuncIdx Sel` (`p.1 = x_A`, `x_A.2.1.isRight = false`) under the real
   nonempty core obstacle `(s2bZcore sep x_A).Nonempty`, AND
2. a legal generic family `H_B` on the exact same `sep` for which EVERY puncture selection retains
   a B-partner (`¬ ∀ q, (Sel_B.partner q.1 q.2).1.2.1.isRight = false`), isolating the exact logical
   role of `hB` / `V0D03`. -/
theorem childALead_06_sep_of_actual_parallelTorus_gives_derived_A_puncture_and_forced_B_obstruction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j) :
    let j' : Fin (S1.T k).stage.toThickened.genus := j.cast (sep.hG_eq k).symm
    have hpar' : S1.isParTorus k (j'.cast (sep.hG_eq k)) := by simpa [j'] using hpar
    let x_A : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inl j', hpar'⟩⟩
    let x_B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j', hpar'⟩⟩
    (s2bZcore sep x_A).Nonempty ∧
    (∃ (H_A : Cdx25p1CorridorGenericFamily sep) (Sel_A : Extra05EPunctureSelection H_A)
      (p : S2BPuncIdx Sel_A), p.1 = x_A) ∧
    (∃ (H_B : Cdx25p1CorridorGenericFamily sep) (u v : ClosedD2),
      u ≠ v ∧ (H_B.C x_B).disc.core u = (H_B.C x_B).disc.core v ∧
      ∀ Sel_B : Extra05EPunctureSelection H_B,
        CdxAstra25SelectedSelfPair Sel_B x_B u v ∧
        ¬ (∀ q : S2BPuncIdx Sel_B, (Sel_B.partner q.1 q.2).1.2.1.isRight = false)) := by
  intro j' hpar' x_A x_B
  refine ⟨gpt32_actual_core_obstacle_nonempty sep x_A, ?_, ?_⟩
  · exact cdxUltra25_actual_parallel_nonempty_selected_puncture (sep := sep) hFull x_A
  · exact cdxAstra25_forced_B_partner_on_one_family (sep := sep) hFull x_B rfl

end BudgetedChildBEndsValidation

#print axioms Poincare4DModern.Core.childALead_06_concrete_protected_normalized_whitney_hit
#print axioms Poincare4DModern.Core.childALead_06_upstream_a4_protected_monotone_parallelTorus
#print axioms Poincare4DModern.Core.childALead_06_kink_branchA_of_no_BB_hits_fires_cdx25B_96
#print axioms Poincare4DModern.Core.childALead_06_kink_branchA_of_caseA_fires_cdx25B_96
#print axioms Poincare4DModern.Core.childALead_06_sep_of_actual_parallelTorus_gives_derived_A_puncture_and_forced_B_obstruction

end Poincare4DModern.Core
