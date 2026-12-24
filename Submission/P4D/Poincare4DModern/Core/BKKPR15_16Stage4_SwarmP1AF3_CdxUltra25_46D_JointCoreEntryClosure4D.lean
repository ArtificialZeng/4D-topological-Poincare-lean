import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The literal V3 child obligations on an actual wide body reduce to
independent pointwise core-and-entry cap choices. On each original input
only one jointly chosen generic family, puncture selection, wide body
and children are needed. No universal factory on other bodies, and no
closed local-fill puncture-ball volume clearance. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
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
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Exactly the carrier obstacles appearing in the direct-cap assembly. -/
def cdxUltra25_directChildCarrierObs (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
  (⋃ y, (B.branch y).bodyEnv) ∪
  (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
  s2bLocalFillGropeUnion S1 ∪
  (Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
  ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap

theorem cdxUltra25_directChildCarrierObs_isClosed
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    IsClosed (cdxUltra25_directChildCarrierObs B x) := by
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact (((B.hBody_union_cl.union ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
    (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union
    (s2bLocalFillGropeUnion_isClosed S1)).union
    (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed).union
    ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)

def CdxUltra25WideCoreEntryCap (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')) : Prop :=
  ∃ C : SmoothCap4D b, C.disc.doublePoints.Finite ∧ CdxUltra25TopCapGood (sep := sep) C ∧
    Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (cdxUltra25_directChildCarrierObs B x) ∧
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle |
        a ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) (cdxUltra25_directChildCarrierObs B x)

/-- Once the core and compatible framed entry are constructed, all the
remaining open framing clearances are discharged at once by thinning. -/
theorem cdxUltra25_directChildCap_of_coreEntry
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : CdxUltra25WideCoreEntryCap B x b) :
    ∃ C : SmoothCap4D b, C.disc.doublePoints.Finite ∧ CdxUltra25TopCapGood (sep := sep) C ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (cdxUltra25_directChildCarrierObs B x) := by
  obtain ⟨C,hfin,hGood,hCore,a,ha0,ha1,hEntry⟩ := h
  exact cdxUltra25_good_child_of_core_and_framed_entry C hfin hGood
    (cdxUltra25_directChildCarrierObs_isClosed B x) ha0 ha1 hCore hEntry

/-- Independent local cap providers on one actual B are sufficient for
the entire direct family. Other children do not occur in these
clearances. -/
theorem cdxUltra25_directCaps_of_coreEntry
    (B : CdxUltra25WideBodyData GN)
    (hA : ∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j))
    (hB : ∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)) :
    Nonempty (CdxUltra25WideDirectCaps B) := by
  choose CA hFA hGA hCA using fun x j => cdxUltra25_directChildCap_of_coreEntry B x (hA x j)
  choose CB hFB hGB hCB using fun x j => cdxUltra25_directChildCap_of_coreEntry B x (hB x j)
  have hBody (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (B.branch y).bodyEnv ⊆ cdxUltra25_directChildCarrierObs B x :=
    (Set.subset_iUnion (fun q => (B.branch q).bodyEnv) y).trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hStage (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (l : Qv.Q.S.κ) :
      (S1.T l).stage.toThickened.thickening ⊆ cdxUltra25_directChildCarrierObs B x :=
    (Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hLoc (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      s2bLocalFillGropeUnion S1 ⊆ cdxUltra25_directChildCarrierObs B x :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hOwn (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ⊆ cdxUltra25_directChildCarrierObs B x :=
    subset_union_right.trans subset_union_left
  have hFor (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (l : Qv.Q.S.κ) (hl : l ≠ x.1) :
      Set.range (Qv.Q.S.outerCollar l).collarMap ⊆ cdxUltra25_directChildCarrierObs B x :=
    (Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // k ≠ x.1} =>
      Set.range (Qv.Q.S.outerCollar k.1).collarMap) ⟨l,hl⟩).trans subset_union_right
  exact ⟨{
    CA := CA, CB := CB, hFinA := hFA, hFinB := hFB, hGoodA := hGA, hGoodB := hGB
    hOpenA_body := fun x j y => (hCA x j).mono_right (hBody x y)
    hOpenB_body := fun x j y => (hCB x j).mono_right (hBody x y)
    hOpenA_stage1 := fun x j l => (hCA x j).mono_right (hStage x l)
    hOpenB_stage1 := fun x j l => (hCB x j).mono_right (hStage x l)
    hOpenA_loc := fun x j => (hCA x j).mono_right (hLoc x)
    hOpenB_loc := fun x j => (hCB x j).mono_right (hLoc x)
    hOpenA_ownCol := fun x j => (hCA x j).mono_right (hOwn x)
    hOpenB_ownCol := fun x j => (hCB x j).mono_right (hOwn x)
    hOpenA_forCol := fun x j l hl => (hCA x j).mono_right (hFor x l hl)
    hOpenB_forCol := fun x j l hl => (hCB x j).mono_right (hFor x l hl) }⟩

theorem cdxUltra25_round1_of_wide_coreEntry
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (B : CdxUltra25WideBodyData GN)
    (hA : ∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j))
    (hB : ∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨D⟩ := cdxUltra25_directCaps_of_coreEntry B hA hB
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear B D

end Pointwise

section Global
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

/-- This is an existential joint certificate on a single input, never a
factory on every generic family or arbitrary literal body. -/
def CdxUltra25JointWideCoreEntry (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (ρ : Qv.Q.S.κ → ℝ)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (W : CdxUltra25WideGlobalPlan Sel V ρ)
    (GN : CdxUltra25WideGluedNeckAndOuterData W)
    (B : CdxUltra25WideBodyData GN),
    (∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j)) ∧
    (∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j))

end Global

/-- Global bridge onto literal frozen V3: only actual selected
wide body and pointwise core-and-entry choices are needed if the initial
family has intersections. No separate all-Case-A obligation is asserted
once the actual wide data are given. -/
theorem cdxUltra25_sub25V3_of_initial_or_joint_coreEntry
    (hBranch : ∀ (η_fill : ControlRadius)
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
        (∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
          V0Stage1ClearV3 ε
            (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
          ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
            Function.Injective (fun p :
              SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
              (extra05E_sub25_initCap sep p.1).disc.core p.2) ∨
            CdxUltra25JointWideCoreEntry sep) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  rcases hBranch η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep with hInj | hJoint
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hInj
  · obtain ⟨G,Sel,ρ,V,W,GN,B,hA,hB⟩ := hJoint
    exact cdxUltra25_round1_of_wide_coreEntry probe hClear.1 B hA hB

#print axioms cdxUltra25_directChildCarrierObs_isClosed
#print axioms cdxUltra25_directChildCap_of_coreEntry
#print axioms cdxUltra25_directCaps_of_coreEntry
#print axioms cdxUltra25_round1_of_wide_coreEntry
#print axioms cdxUltra25_sub25V3_of_initial_or_joint_coreEntry
end Poincare4DModern.Core
