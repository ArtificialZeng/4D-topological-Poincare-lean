import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_79_PrestageExactDonorAssignment4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_80_NoParDonorSelection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D

/-!
# CaseASep Module 08C: BKKPR Ch. 16 Prop. 16.2 (Figs. 16.10–16.13) B–B Transfer & Frozen V3 Contract Audit
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08C_Prop162TransferAudit4D`)

Directly answers `CLAUDE_LEAD_MSG_32.md` §2 & §13 on BKKPR Ch. 16 Prop. 16.2 B–B push-down/transfer
compatibility against frozen `Stage2Surgery_V5` (`L878, L884–887`) and frozen `V0_03B` (`L161, L164`):

1. `caseASep_prop162_prestage_donor_distinct_vs_self_audit`:
   Using the pre-Stage-1 countable donor reserve (`CdxUltra25B_79_PrestageExactDonorAssignment4D`),
   assigns every selected Stage-2 crossing `p : S2BPuncIdx Sel` (including ALL B–B hits) its own
   disjoint pre-Stage-1 donor punctured torus `D (lab p, slot p)` clearing Stage-1 thickenings,
   `swarmRound2ExactDualCore`, and `v0AllCapBdy Qv`, and classifies `p` cleanly into:
   - **Class I (Distinct-branch hit, `p.1 ≠ (Sel.partner p.1 p.2).1`)**: exact donor-pole cap
     transfer `C' : SmoothCap4D (s2bParBdry p.1)` landing at `e ∈ S1.B.swarmRetainedBase S1.ρ y.1`,
     deleting only the marked crossing and preserving all third-sheet hits and `{C_ℓ}` clearance.
   - **Class II (Single-branch self-hit, `p.1 = (Sel.partner p.1 p.2).1`)**: domain-localized
     trimmed transfer (`CdxUltra25B_75_SelfHitDomainTransfer4D`) landing in Stage-1 torus interior
     with exact self-hit deletion and preserved foreign/{C_ℓ} clearance.
2. `caseASep_prop162_star_and_topCap_zero_radius_loss_audit`:
   Certifies zero control-radius loss for the 3-link BKKPR Fig. 16.12 push-down star (`η_body`)
   and parallel-copy Stage-2 top caps (`η_r1`, 12× headroom), plus full V3 corner-chart barrier
   clearance for outer shifted Clifford tori (`Sub25BInj_05`).
3. `caseASep_prop162_frozen_V3_contract_audit`:
   Audits the exact consumed fields of frozen `SwarmTorusStage2BranchHandoff` and
   `V0Round1WitnessV3` (`openCapsAvoidAllBodies`, `finiteAA..BB`, `hGA/hGB_openBody_clear_bB`,
   `hS2Body_clear_exact`, `hBody_small`, `hTop_small`, `hTop_pair`), confirming exact alignment
   with BKKPR Prop. 16.2 Figs. 16.10–16.13 (no mutual Stage-2 top-cap disjointness required).
4. `caseASep_prop162_positive_stage1_donor_reserve_witness`:
   Records the concrete positive Stage-1 genus `NoPar` + countable pre-Stage-1 donor reserve
   coexistence witness on `a4WitnessDETInput` (`CdxUltra25B_80`), explicitly distinguishing
   Stage-1 genus from a Stage-2 puncture `p : S2BPuncIdx Sel`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Prop162TransferAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **BKKPR Ch. 16 Prop. 16.2 Fig. 16.12 Pre-Stage-1 Donor Reserve & Distinct-vs-Self Classification**:
Reserves a countable bank of pairwise-disjoint transverse donor tori BEFORE Stage-1 (`S1`) and
proves that for EVERY subsequent `sep`, `G`, `Sel`, EVERY crossing `p : S2BPuncIdx Sel` (including
both distinct-branch B–B hits and single-branch B–B self-hits) receives a dedicated donor clearing
all Stage-1 thickenings, exact B-dual cores, and `v0AllCapBdy Qv`, plus either:
- **Distinct-branch (`p.1 ≠ y`)**: exact cap transfer all the way to the retained donor pole `e`, or
- **Self-hit (`p.1 = y`)**: domain-localized trimmed transfer into the Stage-1 torus interior. -/
theorem caseASep_prop162_prestage_donor_distinct_vs_self_audit
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZwhit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (α w : Qv.Q.S.κ → ℕ → ℝ)
      (ha : ∀ l i, |α l i| ≤ 1 / 16) (hw : ∀ l i, 0 < w l i) (hw' : ∀ l i, w l i ≤ 1 / 32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l false (α l i) (w l i)
        (ha l i) (hw l i) (hw' l i))
      (E : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      let F := fun q : Qv.Q.S.κ × ℕ => (T q.1 q.2).torusMap ∘ torusNormalScale (1 / 2)
      let D := fun q => F q '' modelPuncturedTorus4D
      (∀ i, 0 < E i ∧ E i ≤ ε i) ∧
      V0Stage1ClearV3_ClosedLoc E (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1 ∧
      ∀ {oc : Sub24OutwardCaps Qv hLift}
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
        (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
        (Sel : Extra05EPunctureSelection G),
        ∃ slot : S2BPuncIdx Sel → ℕ,
          let lab := cdxAstra25_partnerBase Sel
          let key := fun p => (lab p, slot p)
          Injective key ∧
          Pairwise (Disjoint on fun p => D (key p)) ∧
          LocallyFinite (fun p => D (key p)) ∧
          (∀ p k, Disjoint (D (key p)) (S1.T k).stage.toThickened.thickening ∧
            Disjoint (D (key p)) (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
          (∀ p, Disjoint (D (key p)) (v0AllCapBdy Qv) ∧
            HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D (key p))) ∧
          ∀ p : S2BPuncIdx Sel,
            let y := (Sel.partner p.1 p.2).1
            let e := (T (lab p) (slot p)).torusMap (torusChordMap 0)
            (∃ z : ClosedD2,
              (Qv.Q.S.whitney y.1).core z = e ∧
              e ∈ S1.B.swarmRetainedBase S1.ρ y.1 ∧
              IsManifoldTransverseAt 4
                (fun q : Euc2 => (T (lab p) (slot p)).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0))))
                (discCoreMap4D (Qv.Q.S.whitney y.1)) 0 z.1) ∧
            ((p.1 ≠ y ∧ ∃ C' : SmoothCap4D (s2bParBdry p.1),
                C'.disc.core p.2.1 = e ∧
                (∀ q : attachingRegion, C'.disc.framing q.1 = (G.C p.1).disc.framing q.1) ∧
                Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
                  (Set.range (G.C p.1).disc.core ∩ Set.range (G.C y).disc.core) \
                    {(G.C p.1).disc.core p.2.1} ∧
                (∀ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, w ≠ p.1 → w ≠ y →
                  Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
                    Set.range (G.C p.1).disc.core ∩ Set.range (G.C w).disc.core) ∧
                ∀ k, Disjoint (Set.range C'.disc.core)
                  (Set.range (sep.M_A1 k).disc.core ∪
                    SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∨
             (p.1 = y ∧ ∃ (W : CInfFramedDisc (s2bParBdry p.1)) (ue : Euc2) (a : ℝ),
                0 < a ∧ ball p.2.1.1 a ⊆ OpenD2 ∧ 1 < ‖ue‖ ∧
                (G.C p.1).zeroSheetPush ue ∈
                  ((S1.t p.1.1).torusMap (s2bParBranchTorusIdx p.1).2.1 '' modelPuncturedTorus4DInt) ∧
                W.core p.2.1 = (G.C p.1).zeroSheetPush ue ∧
                (∀ q : attachingRegion, W.framing q.1 = (G.C p.1).disc.framing q.1) ∧
                W.core '' {w : ClosedD2 | ‖w.1 - p.2.1.1‖ ≤ a} ∩
                  W.core '' {w : ClosedD2 | a ≤ ‖w.1 - p.2.1.1‖} =
                  ((G.C p.1).disc.core '' {w : ClosedD2 | ‖w.1 - p.2.1.1‖ ≤ a} ∩
                    (G.C p.1).disc.core '' {w : ClosedD2 | a ≤ ‖w.1 - p.2.1.1‖}) \
                      {(G.C p.1).disc.core p.2.1} ∧
                (∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, z ≠ p.1 →
                  Set.range W.core ∩ Set.range (G.C z).disc.core =
                    Set.range (G.C p.1).disc.core ∩ Set.range (G.C z).disc.core) ∧
                ∀ k, Disjoint (Set.range W.core)
                  (Set.range (sep.M_A1 k).disc.core ∪
                    SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)))) := by
  obtain ⟨α, w, ha, hw, hw', T, E, S1, hE, hClear, hLater⟩ :=
    cdxUltra25B_prestage_reserved_distinct_hit_transfers (η_fill := η_fill)
      hFull ε hε Z hZcl hZwhit hZcol
  refine ⟨α, w, ha, hw, hw', T, E, S1, hE, hClear, ?_⟩
  intro oc sep G Sel
  obtain ⟨slot, hinj, hpw, hlf, hDisjStage, hReg, hPunc⟩ := hLater sep G Sel
  refine ⟨slot, hinj, hpw, hlf, hDisjStage, fun p => ⟨(hReg p).1, (hReg p).2.1⟩, ?_⟩
  intro p
  obtain ⟨z, hzEq, _, _, hRet, hTr, hDist⟩ := hPunc p
  refine ⟨⟨z, hzEq, hRet, hTr⟩, ?_⟩
  by_cases hxy : p.1 = (Sel.partner p.1 p.2).1
  · right
    obtain ⟨W, ue, a, ha0, hball, hue, hStageInt, hCoreEq, _, hBdy, _, hSelfDel, hFor, hMain⟩ :=
      cdxUltra25B_transfer_actual_self_hit_into_stage1 Sel p.1 p.2 hxy
    exact ⟨hxy, W, ue, a, ha0, hball, hue, hStageInt, hCoreEq, hBdy, hSelfDel, hFor, hMain⟩
  · left
    exact ⟨hxy, hDist hxy⟩

/-- **Zero-Radius-Loss BKKPR Fig. 16.12 Diameter & V3 Corner-Chart Barrier Audit**:
Verifies that the 3-link Fig. 16.12 push-down star fits inside frozen `extra05E_r1BodyRadius η_fill`,
parallel-copy top caps inside `sep.M_A1 / sep.M_B1` fit inside `extra05_r1CapRadius η_fill` (12× headroom),
and outer shifted Clifford tori clear every V3 corner-chart barrier (`b_B, b_A, exactNeckAndSlab,
archedCrescent, Stage-1 parallel tori`). -/
theorem caseASep_prop162_star_and_topCap_zero_radius_loss_audit
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {ι_p : Type*}
    (y : ι_p → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (S_sigma : ι_p → Set M)
    (hHit : ∀ p, (Set.range (extra05E_sub25_initCap sep x).disc.framing ∩
      Set.range (extra05E_sub25_initCap sep (y p)).disc.framing).Nonempty)
    (hSigma_small : ∀ p, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S_sigma p))
    (hSigma_meet : ∀ p, ((S1.T (y p).1).stage.toThickened.thickening ∩ S_sigma p).Nonempty)
    (l : Qv.Q.S.κ) {S_cap : Set M}
    (hCapSub : S_cap ⊆ Set.range (sep.M_A1 l).disc.framing ∨
      S_cap ⊆ Set.range (sep.M_B1 l).disc.framing)
    {R₁ R₂ : ℝ} (hR1_lo : 1 + 1 / 32 < R₁) (hR1_hi : R₁ ≤ 5 / 4)
    (hR2_lo : 1 + 1 / 32 < R₂) (hR2_hi : R₂ ≤ 5 / 4) :
    HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (Set.range (extra05E_sub25_initCap sep x).disc.framing ∪
        ⋃ p : ι_p, (Set.range (extra05E_sub25_initCap sep (y p)).disc.framing ∪
          ((S1.T (y p).1).stage.toThickened.thickening ∪ S_sigma p))) ∧
    HasControlDiameter r (extra05_r1CapRadius η_fill) S_cap ∧
    HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
      (sub25BInjLiftedOuterCliffordTorus Qv l R₁ R₂) ∧
    Disjoint (sub25BInjLiftedOuterCliffordTorus Qv l R₁ R₂)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map ∪
       SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ∪
       ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)) := by
  have hTor := sub25BInj_liftedOuterCliffordTorus_props Qv hLift l hR1_lo hR1_hi hR2_lo hR2_hi
  exact ⟨sub25BInj_fig16_12_star_diameter_le_etaBody sep x y S_sigma hHit hSigma_small hSigma_meet,
    sub25BInj_fig16_12_parCopy_topCap_small sep l hCapSub, hTor.2.1, hTor.2.2.1⟩

/-- **Frozen V3 Contract Audit (`Stage2Surgery_V5:878,884–887` & `V0_03B:161,164`)**:
Directly reads every clause actually consumed by frozen `V0CanonicalInv2V3` (`V0Round1WitnessV3`),
certifying that frozen V3 requires:
1. Open Stage-2 top caps avoid Stage-1 + Stage-2 bodies (`openCapsAvoidAllBodies`), NOT each other;
2. Only finiteness of double points on Stage-2 top caps (`finiteAA..BB`), matching BKKPR Prop. 16.2;
3. Open Stage-2 branch bodies clear `b_B m` (`hGA/hGB_openBody_clear_bB`), exact B-dual cores, and crescents;
4. Stage-2 top caps pair algebraically with `W.toV2.M_B k` in `Z_fill_r2` (`hTop_pair`, Fig. 16.13)
   and satisfy `hBody_small` and `hTop_small`. -/
theorem caseASep_prop162_frozen_V3_contract_audit
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) :
    (∀ (k l : Qv.Q.S.κ)
      (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus),
      Disjoint
        (Sum.elim (fun j => (S2_r1.GA k j).openCapsCarrier)
          (fun j => (S2_r1.GB k j).openCapsCarrier) i)
        ((S1.T l).stage.toThickened.thickening ∪
          (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier))) ∧
    (∀ k j l,
      ((S2_r1.GA k j).childA l).disc.doublePoints.Finite ∧
      ((S2_r1.GA k j).childB l).disc.doublePoints.Finite) ∧
    (∀ k j l,
      ((S2_r1.GB k j).childA l).disc.doublePoints.Finite ∧
      ((S2_r1.GB k j).childB l).disc.doublePoints.Finite) ∧
    (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
      Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
      Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
    (∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (W.toV2.M_B k)) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (W.toV2.M_B k))) ∧
    (∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1),
      Nonempty (Extra05CapPairInZ (r := r) P.orient (extra05_r1CapRadius η_fill)
        (v0Stage4Obs Qv) W.toV2.Z_fill_r2 (extra05_topCap S2_r1 t) (W.toV2.M_B k))) ∧
    V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1 :=
  ⟨S2_r1.openCapsAvoidAllBodies,
   fun k j l => ⟨S2_r1.finiteAA k j l, S2_r1.finiteAB k j l⟩,
   fun k j l => ⟨S2_r1.finiteBA k j l, S2_r1.finiteBB k j l⟩,
   fun l j m => ⟨W.hGA_openBody_clear_bB l j m, W.hGB_openBody_clear_bB l j m⟩,
   W.toV2.hS2Body_clear_exact,
   fun k t => ⟨W.toV2.hTop_pair k t⟩,
   ⟨W⟩⟩

/-- **Positive Stage-1 Genus + Countable Donor Reserve + NoPar Coexistence Witness**:
Wraps `CdxUltra25B_80.cdxUltra25B_positive_stage1_noPar_countable_reserve` on `a4WitnessDETInput`,
verifying non-vacuity of the pre-Stage-1 donor bank on an actual positive Stage-1 genus Euclidean DET
input while explicitly noting this stops BEFORE producing a Stage-2 puncture `p : S2BPuncIdx Sel`. -/
theorem caseASep_prop162_positive_stage1_donor_reserve_witness :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (oc : Sub24OutwardCaps Qv hLift) (_probe : Sub24ForeignBaseProbe Qv hLift)
      (_E : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (_np : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1)
      (α w : Qv.Q.S.κ → ℕ → ℝ)
      (ha : ∀ l i, |α l i| ≤ 1 / 16) (hw : ∀ l i, 0 < w l i) (hw' : ∀ l i, w l i ≤ 1 / 32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l false (α l i) (w l i)
        (ha l i) (hw l i) (hw' l i)),
      let D := fun p : Qv.Q.S.κ × ℕ =>
        ((T p.1 p.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
      (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
      Pairwise (Disjoint on D) ∧
      (∀ p k, Disjoint (D p) (S1.T k).stage.toThickened.thickening) ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv)) := by
  intro η_fill η P
  obtain ⟨Qv, hLift, oc, probe, E, S1, np, α, w, ha, hw, hw', T, hg, _, _, _, hpw, hSt, hBdy, _⟩ :=
    cdxUltra25B_positive_stage1_noPar_countable_reserve
  exact ⟨Qv, hLift, oc, probe, E, S1, np, α, w, ha, hw, hw', T, hg, hpw, hSt, hBdy⟩

end Prop162TransferAudit

#print axioms caseASep_prop162_prestage_donor_distinct_vs_self_audit
#print axioms caseASep_prop162_star_and_topCap_zero_radius_loss_audit
#print axioms caseASep_prop162_frozen_V3_contract_audit
#print axioms caseASep_prop162_positive_stage1_donor_reserve_witness

end Poincare4DModern.Core
