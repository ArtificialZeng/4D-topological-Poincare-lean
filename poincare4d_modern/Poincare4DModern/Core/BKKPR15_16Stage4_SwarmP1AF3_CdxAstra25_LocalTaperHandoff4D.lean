import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaper4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D

/-! Actual local taper data supplies each longitude cap in the frozen round handoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {Sel : Extra05EPunctureSelection G}


theorem cdxAstra25_literal_childA_of_local_taper_spec
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Body : Extra05ESub25BodyData G) (Spec : CdxAstra25TaperSpec Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  r2b_08c_childA_piece2_uncond (fun _ => le_rfl) Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G Body Spec.toV1
    (fun x j _ _ ht htm hw hwm => cdxAstra25_modelTaper_of_local_spec Spec x j ht htm hw hwm)

theorem cdxAstra25_round1_of_local_taper_and_direct_meridians
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : CdxAstra25TaperSpec D.Body)
    (hB : ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2) := by
  obtain ⟨A⟩ := cdxAstra25_literal_childA_of_local_taper_spec hFull probe hε hεA hClear D.Body Spec
  obtain ⟨caps⟩ := cdxUltra25_directCaps_of_coreEntry D.B (cdxAstra25_wideChildA_of_literal D A) hB
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear D.B caps

def CdxAstra25SelectedLocalTaperMeridians : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep →
          ¬ Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
            (s2bInitCap sep p.1).disc.core p.2) →
          ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G) (D : CdxUltra25SelectedWideBodyData Sel),
            Nonempty (CdxAstra25TaperSpec D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-- Literal handoff from the prescribed inner factory and just one local-taper
certificate and matching meridians on each selected input with a coincidence. -/
theorem cdxAstra25_sub2V3_of_inner_candidate_local_taper_meridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hInner : CdxUltra25BInnerCandidateFactory)
    (hChildren : CdxAstra25SelectedLocalTaperMeridians) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  apply cdxAstra25_sub2V3_of_inner_candidate_taper_meridians h24 hInner
  intro η M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hCase hHit
  obtain ⟨G,Sel,D,⟨Spec⟩,hB⟩ := hChildren η Qv hLift hFull oc probe hε hεA S1 hClear sep hCase hHit
  exact ⟨G,Sel,D,Spec.toV1,fun x j _ _ ht htm hw hwm =>
    cdxAstra25_modelTaper_of_local_spec Spec x j ht htm hw hwm,hB⟩

#print axioms cdxAstra25_literal_childA_of_local_taper_spec
#print axioms cdxAstra25_round1_of_local_taper_and_direct_meridians
#print axioms CdxAstra25SelectedLocalTaperMeridians
#print axioms cdxAstra25_sub2V3_of_inner_candidate_local_taper_meridians
end Poincare4DModern.Core
