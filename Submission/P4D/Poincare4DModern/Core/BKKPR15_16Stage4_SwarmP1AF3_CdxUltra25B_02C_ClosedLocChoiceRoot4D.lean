import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02A_NoParWitnessAndSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An actual Stage-1 witness with closed local-fill clearance suffices.
Use it to construct the tight selected body and consume only its
matched direct children, retaining the literal frozen invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def CdxUltra25BSub24ClosedLocWithChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClearV3 : V0Stage1ClearV3_ClosedLoc ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
                Ready η_fill Qv hLift outCaps S1 sep

def CdxUltra25BSub25ClosedLocOnChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        Ready η_fill Qv hLift outCaps S1 sep →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

theorem cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    {Ready : CdxUltra25BSepPredicate}
    (h24 : CdxUltra25BSub24ClosedLocWithChoice Ready)
    (h25 : CdxUltra25BSub25ClosedLocOnChoice Ready) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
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
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1, hZextra_cl, hZextra_whit, hZextra_col,
    fun S1 hClearV3 => ?_⟩
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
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
  obtain ⟨sep,hReady⟩ := h24_build hε_bounds hε_capA S1 hClearV3 pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  exact h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
    (v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClearV3) sep hReady



/-- Plug a chosen-sep conditional closed-local-fill Sub2 into the actual
unconditional Stage-1 exporter, and then into the closed Sub3. -/
theorem cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (hSub2 : V0Sub2_Round1BranchHandoffV3_ClosedLoc
      SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3) : Poincare4DModern.Core.hP1A_v3 := by
  refine swarmP1AExtra_hP1A_v3_of_extra swarmP1AExtra_exists_v5_and_extraFull ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨ε,Z,hε,hCl,hW,hC,build⟩ := hSub2 η_fill Qv hLift hFull
  obtain ⟨S1,hClearV3_CL⟩ :=
    v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift ε hε Z hCl hW hC
  obtain ⟨S2_r1,hInv2⟩ := build S1 hClearV3_CL
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3_CL.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hFull ownProbe S1 hS1_own
      hClearV3_CL.1.1.2.1 hClearV3_CL.1.1.2.2.1 hClearV3_CL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

theorem cdxUltra25B_hP1A_v3_of_closedLoc_choice
    {Ready : CdxUltra25BSepPredicate}
    (h24 : CdxUltra25BSub24ClosedLocWithChoice Ready)
    (h25 : CdxUltra25BSub25ClosedLocOnChoice Ready) : Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc (cdxUltra25B_sub2ClosedLoc_of_chosen_sep h24 h25)

def CdxUltra25BRestoreWithChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1 →
      ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
        Ready η_fill Qv hLift oc S1 sep


/-- Upgrade only the actually selected NoPar-separated output. Other
restorations or other exact separated cap witnesses are not required. -/
theorem cdxUltra25B_sub24ClosedLoc_of_restore_choice
    {Ready : CdxUltra25BSepPredicate} (hRestore : CdxUltra25BRestoreWithChoice Ready) :
    CdxUltra25BSub24ClosedLocWithChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ :=
    cdx24_sub24_v3_closedLoc_noPar_uncond η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  obtain ⟨sep⟩ := build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc
  exact hRestore η_fill Qv hLift hFull oc S1 sep

theorem cdxUltra25B_restore_choice_caseA_of_relativeBCores
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BRelativeBCoresPred) :
    CdxUltra25BRestoreWithChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 noPar
  obtain ⟨sep,hB⟩ := hRestore η_fill Qv hLift hFull oc S1 noPar
  obtain ⟨G,Sel,hSel⟩ := (cdxUltra25B_sub25_relative_cores_iff_caseA (sep := sep) hFull).mp hB
  exact ⟨sep,G,Sel,fun p => hSel p.1 p.2⟩

section TightChildren
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The chosen generic family and selection need not be a priori
specified. Require direct children only on one selected matched body. -/
def CdxUltra25BTightSelectedCaps
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G),
    (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
    ∃ (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN) (Body : Extra05ESub25BodyData G),
      CdxUltra25BTightLiteralMatch B Body ∧ Nonempty (CdxUltra25WideDirectCaps B)

end TightChildren

def CdxUltra25BTightSelectedCapsPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BTightSelectedCaps sep

theorem cdxUltra25B_sub25ClosedLoc_on_tight_selectedCaps :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BTightSelectedCapsPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  obtain ⟨G,Sel,hCaseA,ρ,V,W,GN,B,Body,hMatch,⟨D⟩⟩ := hReady
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1.1 B D

/-- A sufficient child provider only for the selected separated family,
and only for some chosen all-Case-A selection on that family. -/
def CdxUltra25BSelectedMatchedChildLeaf : Prop :=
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
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep →
        ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
          CdxUltra25BMatchedChildProvider Sel

theorem cdxUltra25B_sub25ClosedLoc_on_selected_caseA
    (hChild : CdxUltra25BSelectedMatchedChildLeaf) :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hCase
  obtain ⟨G,Sel,hCaseA,hChild'⟩ :=
    hChild η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep hCase
  exact cdxUltra25B_round1_of_tight_selected_children hFull probe hClear.1
    (cdxUltra25_selectedLimitClear_of_closedLoc (Sel := Sel) hClear.2) hCaseA hChild'

/-- Endgame with two concrete outstanding hypotheses: a restored selected
separated family with B-relative injective cores, and matching children
on a selected Case-A body. No arbitrary separated family is required. -/
theorem cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BRelativeBCoresPred)
    (hChild : CdxUltra25BSelectedMatchedChildLeaf) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_closedLoc_choice
    (cdxUltra25B_sub24ClosedLoc_of_restore_choice
      (cdxUltra25B_restore_choice_caseA_of_relativeBCores hRestore))
    (cdxUltra25B_sub25ClosedLoc_on_selected_caseA hChild)

/-- The completely joint witness is even weaker than a provider:
only some one restored, selected, tight body and its actual children. -/
theorem cdxUltra25B_hP1A_v3_of_restore_tight_selectedCaps
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BTightSelectedCapsPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_closedLoc_choice
    (cdxUltra25B_sub24ClosedLoc_of_restore_choice hRestore)
    cdxUltra25B_sub25ClosedLoc_on_tight_selectedCaps

#print axioms cdxUltra25B_sub2ClosedLoc_of_chosen_sep
#print axioms cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
#print axioms cdxUltra25B_hP1A_v3_of_closedLoc_choice
#print axioms cdxUltra25B_sub24ClosedLoc_of_restore_choice
#print axioms cdxUltra25B_restore_choice_caseA_of_relativeBCores
#print axioms cdxUltra25B_sub25ClosedLoc_on_tight_selectedCaps
#print axioms cdxUltra25B_sub25ClosedLoc_on_selected_caseA
#print axioms cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children
#print axioms cdxUltra25B_hP1A_v3_of_restore_tight_selectedCaps
end Poincare4DModern.Core
