import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_35_PathSpecificCapAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Batteries.Tactic.OpenPrivate

/-! Same-body assembly accepting the master lane's direct meridian
core/entry witness. The ChildB producer need not reconstruct the older
literal ChildB envelope package once its direct cap is ready. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private cdx25p1_cap_cast cdx25p1_cap_cast_facts cdx25p1_cap_cast_good from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- Convert the actual complete longitude cap of the selected literal
body to the carrier-only direct-cap witness on that same wide body. -/
theorem cdx25p1_selected_childA_coreEntry
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j) := by
  let i := (D.f x).symm j
  have hEq : (D.Body.branch x).bA i = (D.B.branch x).bA j := by
    simpa only [i, Equiv.apply_symm_apply] using (D.hSelected x i).1
  let C := cdx25p1_cap_cast hEq (A.CA x i)
  have hf := cdx25p1_cap_cast_facts hEq (A.CA x i)
  have hGood := cdx25p1_cap_cast_good hEq (A.CA x i) (cdx25p1_literal_childA_good A x i)
  have hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (cdxUltra25_directChildCarrierObs D.B x) := by
    rw [hf.2]
    unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (disjoint_iUnion_right.mpr fun y => ?_) (disjoint_iUnion_right.mpr fun l => A.hOpen_disj_stage1 x i l))
      ((A.hOpen_disj_ext x i).mono_right (cdx25p1_localFillGrope_sub_ext x.1)))
      ((A.hOpen_disj_ext x i).mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1))) ?_
    · rw [← D.hEnv y]
      exact A.hOpen_disj_body x i y
    · exact disjoint_iUnion_right.mpr fun l =>
        (A.hOpen_disj_ext x i).mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 l.2.symm)
  refine ⟨C,hf.1.symm ▸ A.hFin x i,hGood,hOpen.mono_left ?_,
    1/2,by norm_num,by norm_num,hOpen.mono_left (Set.image_mono fun _ h => h.2)⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩

/-- Combine the compiled path-specific ChildA constructor and an actual
direct meridian core/entry provider on the one selected body, into the
frozen V3 round-1 assembly. -/
theorem cdx25p1_round1_of_selected_pathSpec_and_meridian_coreEntry
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : Cdx25p1ChildAPathSpec D.Body)
    (hB : ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨A⟩ := cdx25p1_childA_of_pathSpec Qv hLift hFull outCaps probe hε hεA S1 hClear sep G D.Body Spec
  exact cdxUltra25_round1_of_wide_coreEntry probe hClear D.B (cdx25p1_selected_childA_coreEntry D A) hB

#print axioms cdx25p1_selected_childA_coreEntry
#print axioms cdx25p1_round1_of_selected_pathSpec_and_meridian_coreEntry
end Poincare4DModern.Core
