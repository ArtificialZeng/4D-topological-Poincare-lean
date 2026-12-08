import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B2_CoveredLiftAndSeparation4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07_V15AndGPTJointAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67C_PositiveJointNoParHandoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointStage1Collision4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D

/-!
# CaseASep Module 08B: Covered Wall-Crossing Refutation & Positive-Genus Upstream / `p`-Origin Audit
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B_CoveredCertAndPositiveAudit4D`)

Directly answers `CLAUDE_LEAD_MSG_32.md` §2 and `CLAUDE_LEAD_MSG_33.md` §2:
1. `caseASep_no_reselectedCaseA_of_coveredWallCrossing` &
   `caseASep_refute_GPT_singleHyp_of_coveredWallCrossing`:
   Proves that a `CaseASepCoveredWallCrossingCert` on Stage-1 parallel B-boundaries refutes
   `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` (even on `λ_M = 0` /
   even-intersection transverse caps where uncovered `Sub25BInjGlobalWallCrossingCert` is excluded
   by `CaseASep_08A`!).
   **Honest Audit Verdict**: Because NO obstruction certificate (covered wall-crossing, self-plumbing,
   or smooth-slice) has yet been instantiated on a literal full `TwoScaleGenuineSmoothCInfDETInput`,
   we explicitly do NOT claim `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`
   is refuted!
2. `caseASep_positiveJoint_upstream_and_p_origin_audit`:
   Audits the positive Stage-1 genus `NoPar` witness on `a4WitnessDETInput` (`CdxUltra25_67C`):
   - Proves the exact parallel-branch dichotomy: if `IsEmpty (SwarmV5.SwarmStage1ParPunctureIdx S1)`,
     then `SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq` and `S2BPuncIdx Sel` are BOTH empty (so
     `Cdx25P1_52` cannot be invoked on any `p`);
   - Conversely, any actual **Whitney-core** collision `(Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v`
     (a DIFFERENT type from `a4WitnessDETInput`'s Stage-0 `F' 0 ∩ F' 1` disc intersection!) forces
     `Nonempty (SwarmV5.SwarmStage1ParPunctureIdx S1)` via `cdxUltra25_positiveJoint_stage1_collision_forces_parallel`;
   - Certifies the downstream `Cdx25P1_52` consumer: once an actual `p : S2BPuncIdx Sel` is supplied
     under `hCaseA`, a SINGLE selected wide body `D` simultaneously carries `0 < (D.B.branch p.1).g`,
     full `ChildA`, and both regular meridian endpoints.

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

section CoveredCertStage4Refutation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- A covered wall-crossing certificate on two distinct Stage-1 parallel B-boundaries eliminates
every reselected Case-A generic cap family on `S1`, even when uncovered `Sub25BInjGlobalWallCrossingCert`
is empty (as separated in `Euc4` by `caseASep_euc4_even_inter_separates_covered_from_uncovered`). -/
theorem caseASep_no_reselectedCaseA_of_coveredWallCrossing
    {kx ky : Qv.Q.S.κ}
    {jx : Fin (S1.T kx).stage.toThickened.genus}
    {jy : Fin (S1.T ky).stage.toThickened.genus}
    (hne : (⟨kx, jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky, jy⟩)
    (H : CaseASepCoveredWallCrossingCert
      ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy)
      (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx)) ∧ S1.isParTorus ky (jy.cast (hG_eq ky))) :
    ¬ ∃ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
        (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
        (Sel : Extra05EPunctureSelection G),
        ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false := by
  rintro ⟨sep, G, Sel, hCaseA⟩
  let x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨kx, ⟨.inr jx, (hpar sep.hG_eq).1⟩⟩
  let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨ky, ⟨.inr jy, (hpar sep.hG_eq).2⟩⟩
  have hxy : x ≠ y := by
    intro hEq
    apply hne
    have hk : kx = ky := congrArg Sigma.fst hEq
    subst hk
    have h2 : (⟨.inr jx, (hpar sep.hG_eq).1⟩ :
        {s : Fin (S1.T kx).stage.toThickened.genus ⊕ Fin (S1.T kx).stage.toThickened.genus // _}) =
        ⟨.inr jy, (hpar sep.hG_eq).2⟩ := eq_of_heq (Sigma.mk.inj hEq).2
    exact congrArg (Sigma.mk kx) (Sum.inr.inj (congrArg Subtype.val h2))
  obtain ⟨u, v, huv⟩ := caseASep_coveredWallCrossing_caps_intersect H (G.C x) (G.C y)
    (G.open_disj x) (G.open_disj y)
  by_cases hu : u ∈ Sel.P x
  · have hpart := Sel.partner_unique x ⟨u, hu⟩ y v ((Sel.partner_hit x ⟨u, hu⟩).symm.trans huv)
    rcases hpart with hEq | hEq
    · exact hxy (congrArg Prod.fst hEq.symm)
    · have hf := hCaseA ⟨x, ⟨u, hu⟩⟩
      change (Sel.partner x ⟨u, hu⟩).1.2.1.isRight = false at hf
      rw [← hEq] at hf
      exact Bool.noConfusion hf
  · by_cases hv : v ∈ Sel.P y
    · have hpart := Sel.partner_unique y ⟨v, hv⟩ x u ((Sel.partner_hit y ⟨v, hv⟩).symm.trans huv.symm)
      rcases hpart with hEq | hEq
      · exact hxy (congrArg Prod.fst hEq)
      · have hf := hCaseA ⟨y, ⟨v, hv⟩⟩
        change (Sel.partner y ⟨v, hv⟩).1.2.1.isRight = false at hf
        rw [← hEq] at hf
        exact Bool.noConfusion hf
    · exact Sel.pair_disj_off_P x y hxy u v hu hv huv

/-- Conditional refutation of GPT's single-hypothesis joint target from a covered wall-crossing cert.
**NOTE**: Not yet instantiated on a full legal `TwoScaleGenuineSmoothCInfDETInput`; hence this does
NOT refute `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`. -/
theorem caseASep_refute_GPT_singleHyp_of_coveredWallCrossing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    {kx ky : Qv.Q.S.κ}
    {jx : Fin (S1.T kx).stage.toThickened.genus}
    {jy : Fin (S1.T ky).stage.toThickened.genus}
    (hne : (⟨kx, jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky, jy⟩)
    (H : CaseASepCoveredWallCrossingCert
      ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy)
      (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx)) ∧ S1.isParTorus ky (jy.cast (hG_eq ky))) :
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred := by
  intro hGPT
  obtain ⟨sep, hReady⟩ := hGPT η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
  exact caseASep_no_reselectedCaseA_of_coveredWallCrossing hne H hpar
    ⟨sep, caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA hReady⟩

end CoveredCertStage4Refutation

section PositiveUpstreamAndPOriginAudit

/-- If a Stage-1 handoff `S1` has no `.parallelTorus` punctures, then BOTH its parallel-branch
index `SwarmOblig2BParBranchIdx S1 hG_eq` and every Stage-2 puncture set `S2BPuncIdx Sel` are empty. -/
theorem caseASep_empty_stage2_punctures_of_empty_parTorus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hNoParTor : IsEmpty (SwarmV5.SwarmStage1ParPunctureIdx S1))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G) :
    IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) ∧ IsEmpty (S2BPuncIdx Sel) := by
  have hB : IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    ⟨fun x => hNoParTor.false (s2bParBranchTorusIdx x)⟩
  exact ⟨hB, ⟨fun p => hB.false p.1⟩⟩

/-- **Positive-Genus Upstream & `p`-Origin Audit (`CLAUDE_LEAD_MSG_32/33` §2)**:
1. `a4WitnessDETInput` unconditionally produces positive Stage-1 genus + `V0Stage1ClearV3_ClosedLoc` +
   `Extra05Round1SeparatedCapsV2_NoPar` (`CdxUltra25_67C`).
2. However, Stage-1 positive genus alone does NOT imply `Nonempty (SwarmStage1ParPunctureIdx S1)`;
   ONLY an actual **Whitney-core** collision `(Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v`
   (distinct from `a4WitnessDETInput`'s `F' 0 ∩ F' 1` disc intersection!) forces a `.parallelTorus`
   puncture via `cdxUltra25_positiveJoint_stage1_collision_forces_parallel`.
3. Conversely, whenever a legal full `sep`, `G`, `Sel`, `hCaseA`, AND an actual `p : S2BPuncIdx Sel`
   are supplied, `Cdx25P1_52` delivers a SINGLE wide body `D` carrying `0 < (D.B.branch p.1).g`,
   full `ChildA`, and both regular meridian endpoints. -/
theorem caseASep_positiveJoint_upstream_and_p_origin_audit :
    (let η_fill : ControlRadius := constControlRadius 1 one_pos
     let η := stage4TwoRoundEta_v4 η_fill
     let P := a4WitnessDETInput (p1aPieceInputRadius η)
     ∃ (Qv : P1APreparedStage3Output_v5 η P)
       (hLift : SwarmCliffordModelLiftEq_v5 Qv)
       (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
       (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
       (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
       Nonempty Qv.Q.S.κ ∧
       (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
       V0Stage1ClearV3_ClosedLoc ε
         (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
       Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1) ∧
       (∀ {k l : Qv.Q.S.κ} {u v : ClosedD2}, (k, u) ≠ (l, v) →
         (Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v →
         Nonempty (SwarmV5.SwarmStage1ParPunctureIdx S1)) ∧
       (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
          (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ p : S2BPuncIdx Sel,
            ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch p.1).genus)
              (CA : Extra05ESub25ChildAData D.Body),
              cdx25p1_selectedPunc D p.1 j = p ∧
              0 < (D.B.branch p.1).g ∧
              Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
              Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
              (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)))) := by
  intro η_fill η P
  obtain ⟨Qv, hLift, oc, probe, ε, S1, hκ, hpos, hFull, hε, hεA, hClear, hNoPar⟩ :=
    cdxUltra25_positiveJoint_actual_noPar_separator
  refine ⟨Qv, hLift, oc, probe, ε, S1, hκ, hpos, hClear, hNoPar, ?_, ?_⟩
  · intro k l u v hne hHit
    obtain ⟨i, j, _, _, hi | hj⟩ := cdxUltra25_positiveJoint_stage1_collision_forces_parallel S1 hne hHit
    · exact ⟨⟨k, ⟨i, hi⟩⟩⟩
    · exact ⟨⟨l, ⟨j, hj⟩⟩⟩
  · intro sep G Sel hCaseA p
    obtain ⟨D, j, CA, hj, hg, hSpec, hCert, hCoreA, _⟩ :=
      cdx25p1_positive_actual_childA_and_meridian_endpoints hFull probe hε hεA hClear hCaseA p
    exact ⟨D, j, CA, hj, hg, hSpec, hCert, hCoreA⟩

end PositiveUpstreamAndPOriginAudit

#print axioms caseASep_no_reselectedCaseA_of_coveredWallCrossing
#print axioms caseASep_refute_GPT_singleHyp_of_coveredWallCrossing
#print axioms caseASep_empty_stage2_punctures_of_empty_parTorus
#print axioms caseASep_positiveJoint_upstream_and_p_origin_audit

end Poincare4DModern.Core
