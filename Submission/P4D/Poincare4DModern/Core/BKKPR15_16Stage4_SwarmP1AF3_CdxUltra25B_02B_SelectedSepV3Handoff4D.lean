import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_01_RelativeBCoreCriterion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The separated-cap output is existential together with an arbitrary
selection predicate. The Round-1 constructor only handles that chosen
output. The conclusion uses the original frozen V3 invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def CdxUltra25BSepPredicate :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 → Prop

def CdxUltra25BInitialBCoresPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BInitialBCores sep

def CdxUltra25BSelectedCaseAPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BSelectedCaseA sep

def CdxUltra25BSub24V3WithChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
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
            (hClearV3 : V0Stage1ClearV3 ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1 x).2.2.2.1, (hClearV3.1.1 x).2.2.2.2⟩)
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

def CdxUltra25BSub25V3OnChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        Ready η_fill Qv hLift outCaps S1 sep →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

theorem cdxUltra25B_sub2V3_of_chosen_sep
    {Ready : CdxUltra25BSepPredicate}
    (h24 : CdxUltra25BSub24V3WithChoice Ready)
    (h25 : CdxUltra25BSub25V3OnChoice Ready) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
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
    (fun x => ⟨(hClearV3.1.1 x).2.2.2.1, (hClearV3.1.1 x).2.2.2.2⟩)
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
    (v0Stage1ClearV3_mono_Z subset_union_left hClearV3) sep hReady


/-- The master closure need not solve a cap-separation witness other
than the one actually produced by the chosen Sub2.4 driver. -/
theorem cdxUltra25B_hP1A_v3_of_chosen_sep
    {Ready : CdxUltra25BSepPredicate}
    (h24 : CdxUltra25BSub24V3WithChoice Ready)
    (h25 : CdxUltra25BSub25V3OnChoice Ready) : Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3 (cdxUltra25B_sub2V3_of_chosen_sep h24 h25)

/-- Convert a chosen initial-B injectivity certificate to a chosen
generic family and all-Case-A puncture selection inside Sub2.4. -/
theorem cdxUltra25B_sub24V3_choice_caseA_of_Bcores
    (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BInitialBCoresPred) :
    CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  obtain ⟨sep,hB⟩ := build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc
  exact ⟨sep,cdxUltra25B_selectedCaseA_of_initialBCores hFull hB⟩


/-- Relative replacement of B cores is strictly local to the selected
separated family; it need not revise any of the separation witnesses. -/
def CdxUltra25BRelativeBCoresPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ Qv _ _ S1 sep =>
    Nonempty (CdxUltra25BRelativeCores
      (extra05E_sub25_parBdry (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) (extra05E_sub25_Zopen Qv S1)
      (extra05E_sub25_Zcore sep) (fun x => x.2.1.isRight))

theorem cdxUltra25B_sub24V3_choice_caseA_of_relativeBCores
    (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BRelativeBCoresPred) :
    CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  obtain ⟨sep,hB⟩ := build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc
  obtain ⟨G,Sel,hSel⟩ := (cdxUltra25B_sub25_relative_cores_iff_caseA (sep := sep) hFull).mp hB
  exact ⟨sep,G,Sel,fun p => hSel p.1 p.2⟩

section SelectedDirectCaps
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Joint existence permits even the particular generic family,
puncture selection and body to depend on child availability. -/
def CdxUltra25BSelectedDirectCaps
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G),
    (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
    ∃ (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN), Nonempty (CdxUltra25WideDirectCaps B)

end SelectedDirectCaps

def CdxUltra25BSelectedDirectCapsPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BSelectedDirectCaps sep

theorem cdxUltra25B_sub25V3_on_selected_directCaps :
    CdxUltra25BSub25V3OnChoice CdxUltra25BSelectedDirectCapsPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  obtain ⟨G,Sel,hCaseA,ρ,V,W,GN,B,⟨D⟩⟩ := hReady
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1 B D

theorem cdxUltra25B_sub2V3_of_joint_selected_directCaps
    (h : CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedDirectCapsPred) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep h cdxUltra25B_sub25V3_on_selected_directCaps

theorem cdxUltra25B_hP1A_v3_of_joint_selected_directCaps
    (h : CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedDirectCapsPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_chosen_sep h cdxUltra25B_sub25V3_on_selected_directCaps

#print axioms cdxUltra25B_sub2V3_of_chosen_sep
#print axioms cdxUltra25B_hP1A_v3_of_chosen_sep
#print axioms cdxUltra25B_sub24V3_choice_caseA_of_Bcores
#print axioms cdxUltra25B_sub24V3_choice_caseA_of_relativeBCores
#print axioms cdxUltra25B_sub25V3_on_selected_directCaps
#print axioms cdxUltra25B_sub2V3_of_joint_selected_directCaps
#print axioms cdxUltra25B_hP1A_v3_of_joint_selected_directCaps
end Poincare4DModern.Core
