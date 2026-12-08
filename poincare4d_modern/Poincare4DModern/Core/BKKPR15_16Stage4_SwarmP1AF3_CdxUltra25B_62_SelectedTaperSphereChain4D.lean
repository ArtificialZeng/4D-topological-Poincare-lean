import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_38_SelectedCoreEntryAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53D_DirectSphereCap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D

/-! One selected body, two alternative concrete longitude constructions,
and direct meridians (or their actual sphere-and-annulus inputs).
The choice is made before fixing a separated family; the empty
selection route uses neither child. The final invariant is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- A direct ChildB producer can return actual dual-sphere and exact
framed-annular data on this particular selected carrier. -/
def CdxUltra25BSelectedSphereAnnuli (D : CdxUltra25SelectedWideBodyData Sel) : Prop :=
  ∀ x (j : Fin (D.B.branch x).g), ∃ k : Qv.Q.S.κ,
    ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) k,
      Nonempty (Cdx25BAnnulusGeometry Sph.D_sph ((D.B.branch x).bB j)
        (cdxUltra25_directChildCarrierObs D.B x)
        (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
        r (stage4TwoRoundEta_v4 η_fill))

theorem cdxUltra25B_selected_meridian_coreEntry_of_sphereAnnuli
    (D : CdxUltra25SelectedWideBodyData Sel)
    (hSphere : CdxUltra25BSelectedSphereAnnuli D) :
    ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  intro x j
  obtain ⟨k,Sph,⟨A⟩⟩ := hSphere x j
  exact cdxUltra25_direct_childB_coreEntry_of_sphere_annulus D.B x j k Sph A

/-- The actual selected body is chosen jointly with both child inputs.
The explicit all-Case-A predicate is on that very selection. -/
def CdxUltra25BSelectedTaperMeridians
    (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) : Prop :=
  CdxUltra25BSelectedNoPunctures sep' ∨
  ∃ (G' : Cdx25p1CorridorGenericFamily sep') (Sel' : Extra05EPunctureSelection G'),
    (∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false) ∧
    ∃ D : CdxUltra25SelectedWideBodyData Sel',
      (Nonempty (Cdx25p1ChildAPathSpec D.Body) ∨ Nonempty (CdxAstra25TaperSpec D.Body)) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j))

/-- A more geometric sufficient witness: ChildB may stop at
a punctured dual sphere plus a clear framed exact-seam annulus. -/
def CdxUltra25BSelectedTaperSphereAnnuli
    (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) : Prop :=
  CdxUltra25BSelectedNoPunctures sep' ∨
  ∃ (G' : Cdx25p1CorridorGenericFamily sep') (Sel' : Extra05EPunctureSelection G'),
    (∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false) ∧
    ∃ D : CdxUltra25SelectedWideBodyData Sel',
      (Nonempty (Cdx25p1ChildAPathSpec D.Body) ∨ Nonempty (CdxAstra25TaperSpec D.Body)) ∧
      CdxUltra25BSelectedSphereAnnuli D

theorem cdxUltra25B_selected_taperMeridians_of_sphereAnnuli
    (h : CdxUltra25BSelectedTaperSphereAnnuli sep) :
    CdxUltra25BSelectedTaperMeridians sep := by
  rcases h with hEmpty | ⟨G',Sel',hCase,D,hTaper,hSphere⟩
  · exact Or.inl hEmpty
  · exact Or.inr ⟨G',Sel',hCase,D,hTaper,
      cdxUltra25B_selected_meridian_coreEntry_of_sphereAnnuli D hSphere⟩

/-- No child input is required if all puncture sets are empty. Otherwise
either concrete longitude input suffices, with no change of body or
of the framed meridian seam. -/
theorem cdxUltra25B_round1_of_selected_taperMeridians
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (h : CdxUltra25BSelectedTaperMeridians sep) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  rcases h with ⟨G',Sel',hEmpty⟩ | ⟨G',Sel',_,D,hTaper,hB⟩
  · exact cdxUltra25_round1_of_no_punctures hFull probe hClear.1 Sel' hEmpty hClear.2.1
  · rcases hTaper with hSpec | hSpec
    · obtain ⟨Spec⟩ := hSpec
      exact cdx25p1_round1_of_selected_pathSpec_and_meridian_coreEntry hFull probe hε hεA hClear.1 D Spec hB
    · obtain ⟨Spec⟩ := hSpec
      exact cdxAstra25_round1_of_local_taper_and_direct_meridians hFull probe hε hεA hClear.1 D Spec hB

theorem cdxUltra25B_selectedCaseA_of_taperMeridians
    (h : CdxUltra25BSelectedTaperMeridians sep) : CdxUltra25BSelectedCaseA sep := by
  rcases h with ⟨G',Sel',hEmpty⟩ | ⟨G',Sel',hCase,_,_,_⟩
  · refine ⟨G',Sel',fun p => ?_⟩
    exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp (hEmpty p.1)) p.2.1 p.2.2)
  · exact ⟨G',Sel',hCase⟩

end Pointwise

def CdxUltra25BSelectedTaperMeridiansPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BSelectedTaperMeridians sep

def CdxUltra25BSelectedTaperSphereAnnuliPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BSelectedTaperSphereAnnuli sep

/-- The actual stage-aware choice may provide a single selected full
chain, rather than a provider on all admissible separated outputs. -/
def CdxUltra25BClosedLocPostSeparationChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) →
      (∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) →
        ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
          Ready η_fill Qv hLift oc S1 sep

theorem cdxUltra25B_stageAwareCaseA_of_joint_taperMeridians
    (h : CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred) :
    V0D03StageAwareCaseAChoice_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep,hReady⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  exact ⟨sep,cdxUltra25B_selectedCaseA_of_taperMeridians hReady⟩

theorem cdxUltra25B_sub24ClosedLoc_choice_of_joint_postSeparation
    {Ready : CdxUltra25BSepPredicate}
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hChoice : CdxUltra25BClosedLocPostSeparationChoice Ready) :
    CdxUltra25BSub24ClosedLocWithChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  exact hChoice η_fill Qv hLift hFull oc probe hε hεA S1
    (v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear)
    (build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc)

theorem cdxUltra25B_sub25ClosedLoc_on_selected_taperMeridians :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedTaperMeridiansPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  exact cdxUltra25B_round1_of_selected_taperMeridians hFull probe hε hεA hClear.1 hReady

theorem cdxUltra25B_sub25ClosedLoc_on_selected_taperSphereAnnuli :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedTaperSphereAnnuliPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  exact cdxUltra25B_round1_of_selected_taperMeridians hFull probe hε hεA hClear.1
    (cdxUltra25B_selected_taperMeridians_of_sphereAnnuli hReady)

theorem cdxUltra25B_sub2ClosedLoc_of_joint_taperMeridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hChoice : CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    (cdxUltra25B_sub24ClosedLoc_choice_of_joint_postSeparation h24 hChoice)
    cdxUltra25B_sub25ClosedLoc_on_selected_taperMeridians

theorem cdxUltra25B_hP1A_v3_of_joint_taperMeridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hChoice : CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_joint_taperMeridians h24 hChoice)

/-- The unconditional NoPar step can also be used: choose a restored
separation, all-Case-A body and both children together at its actual seam. -/
theorem cdxUltra25B_sub2ClosedLoc_of_joint_restore_taperSphereAnnuli
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    (cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore hChoice)
    cdxUltra25B_sub25ClosedLoc_on_selected_taperSphereAnnuli

theorem cdxUltra25B_hP1A_v3_of_joint_restore_taperSphereAnnuli
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_joint_restore_taperSphereAnnuli hChoice)

-- The original V3 interface is also available when the post-separation
-- choice can work with just the original Stage-1 clearance.
theorem cdxUltra25B_sub25V3_on_selected_taperMeridians :
    CdxUltra25BSub25V3OnChoice CdxUltra25BSelectedTaperMeridiansPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  exact cdxUltra25B_round1_of_selected_taperMeridians hFull probe hε hεA hClear hReady

theorem cdxUltra25B_sub2V3_of_joint_taperMeridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep
    (cdxUltra25B_sub24_choice_of_stageAware_postSeparation h24 hChoice)
    cdxUltra25B_sub25V3_on_selected_taperMeridians

#print axioms CdxUltra25BSelectedSphereAnnuli
#print axioms cdxUltra25B_selected_meridian_coreEntry_of_sphereAnnuli
#print axioms CdxUltra25BSelectedTaperMeridians
#print axioms CdxUltra25BSelectedTaperSphereAnnuli
#print axioms cdxUltra25B_selected_taperMeridians_of_sphereAnnuli
#print axioms cdxUltra25B_round1_of_selected_taperMeridians
#print axioms cdxUltra25B_selectedCaseA_of_taperMeridians
#print axioms CdxUltra25BSelectedTaperMeridiansPred
#print axioms CdxUltra25BSelectedTaperSphereAnnuliPred
#print axioms CdxUltra25BClosedLocPostSeparationChoice
#print axioms cdxUltra25B_stageAwareCaseA_of_joint_taperMeridians
#print axioms cdxUltra25B_sub24ClosedLoc_choice_of_joint_postSeparation
#print axioms cdxUltra25B_sub25ClosedLoc_on_selected_taperMeridians
#print axioms cdxUltra25B_sub25ClosedLoc_on_selected_taperSphereAnnuli
#print axioms cdxUltra25B_sub2ClosedLoc_of_joint_taperMeridians
#print axioms cdxUltra25B_hP1A_v3_of_joint_taperMeridians
#print axioms cdxUltra25B_sub2ClosedLoc_of_joint_restore_taperSphereAnnuli
#print axioms cdxUltra25B_hP1A_v3_of_joint_restore_taperSphereAnnuli
#print axioms cdxUltra25B_sub25V3_on_selected_taperMeridians
#print axioms cdxUltra25B_sub2V3_of_joint_taperMeridians
end Poincare4DModern.Core
