import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03G_MixedDirectControlledAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03D_EmptySelectionControlledSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The closed obstacle for the mixed-selection constructor can be chosen
canonically, rather than supplied as extra geometric data. A positive
branch's body plus open caps already contains the entire closed caps.
The family's guide-radius control and its original attaching rims imply
local finiteness even when the index of all positive branches is infinite.
The resulting closed obstacle avoids every empty branch's attaching rim
automatically, and avoids its original core precisely when the positive
branches avoid that core pointwise.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private cdxUltra25B_parallelBdy_sub_stage cdxUltra25B_parallelBdy_disjoint from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D

section CompactCarriers
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {L : Set M} {b : FramedDiskBoundary M L}

/-- Closing the caps adds only points already in the height-one body. -/
theorem cdxSolUltra_heightOne_body_openCaps_eq_full
    (H : SmoothModelGrope4D b 1) :
    H.bodyCarrier ∪ H.openCapsCarrier = H.bodyCarrier ∪ H.capsCarrier := by
  apply subset_antisymm
  · apply union_subset_union_right
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨i,p,_,rfl⟩
      exact Or.inl (mem_iUnion.mpr ⟨i,p,rfl⟩)
    · rcases mem_iUnion.mp hB with ⟨i,p,_,rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,p,rfl⟩)
  · rintro y (hy | hy)
    · exact Or.inl hy
    · rcases hy with hA | hB
      · rcases mem_iUnion.mp hA with ⟨i,p,rfl⟩
        by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i,p,hp,rfl⟩))
        · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm
            (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt (fun h => hp (mem_ball_zero_iff.mpr h)))
          let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr h1⟩
          exact Or.inl (Or.inl (Or.inl (H.stage.toThickened.basisA_subset i
            ⟨q,((H.childA i).disc.agrees_boundary q).symm⟩)))
      · rcases mem_iUnion.mp hB with ⟨i,p,rfl⟩
        by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i,p,hp,rfl⟩))
        · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm
            (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt (fun h => hp (mem_ball_zero_iff.mpr h)))
          let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr h1⟩
          exact Or.inl (Or.inl (Or.inl (H.stage.toThickened.basisB_subset i
            ⟨q,((H.childB i).disc.agrees_boundary q).symm⟩)))

/-- The actual height-one body plus open-cap carrier, not an auxiliary
thickening or closure, is compact. -/
theorem cdxSolUltra_heightOne_body_openCaps_compact
    (H : SmoothModelGrope4D b 1) : IsCompact (H.bodyCarrier ∪ H.openCapsCarrier) := by
  rw [cdxSolUltra_heightOne_body_openCaps_eq_full]
  exact H.isCompact_bodyCarrier.union H.isCompact_capsCarrier
end CompactCarriers

section PositiveFamily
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
local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The positive branches' own guide-radius bound and original attaching
rims force local finiteness; no hypothesis about finitely many branches
or about an extra closed obstacle is needed. -/
theorem cdxSolUltra_positiveBranchCarrier_locallyFinite_closed
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1) :
    let F (x : {x : I // Sel.P x ≠ ∅}) := (Bpos x).1.bodyCarrier ∪ (Bpos x).1.openCapsCarrier
    LocallyFinite F ∧ IsClosed (⋃ x, F x) := by
  intro F
  have hLF : LocallyFinite F := by
    refine swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r
      (G.lf.comp_injective (Subtype.val_injective (p := fun x : I => Sel.P x ≠ ∅))) ?_
      (fun x => (Bpos x).2.2.2.2.2.2.2.2.1)
    intro x
    obtain ⟨y, hy⟩ := SwarmV5.swarmGuide_boundary_range_nonempty (extra05E_sub25_parBdry x.1)
    have hyB : y ∈ (Bpos x).1.bodyCarrier := by
      have hmem : y ∈ (Bpos x).1.bodyCarrier ∩ (S1.T x.1.1).stage.toThickened.thickening :=
        (Bpos x).2.1.symm ▸ hy
      exact hmem.1
    obtain ⟨q,hq⟩ := hy
    exact ⟨y,Or.inl hyB,⟨q.1,((G.C x.1).disc.agrees_boundary q).trans hq⟩⟩
  exact ⟨hLF,hLF.isClosed_iUnion (fun x => (cdxSolUltra_heightOne_body_openCaps_compact (Bpos x).1).isClosed)⟩

/-- Every fixed parallel rim not belonging to this positive branch is
automatically disjoint from its whole closed carrier. -/
theorem cdxSolUltra_halfBranch_avoids_other_rim
    (x y : I) (hxy : x ≠ y) (B : CdxSolUltraHalfBranch (sep := sep) y) :
    Disjoint (Set.range (extra05E_sub25_parBdry x).map) (B.1.bodyCarrier ∪ B.1.openCapsCarrier) := by
  have hx := cdxUltra25B_parallelBdy_sub_stage (sep := sep) x
  have hBody : Disjoint (Set.range (extra05E_sub25_parBdry x).map) B.1.bodyCarrier := by
    rw [disjoint_left]
    intro m hm hB
    by_cases h : x.1 = y.1
    · have he : m ∈ B.1.bodyCarrier ∩ (S1.T y.1).stage.toThickened.thickening := ⟨hB,h ▸ hx hm⟩
      rw [B.2.1] at he
      exact disjoint_left.mp (cdxUltra25B_parallelBdy_disjoint (sep := sep) x y hxy) hm he
    · exact disjoint_left.mp (B.2.2.2.2.2.2.2.2.2.1 x.1 (fun e => h e.symm)) hB (hx hm)
  exact hBody.union_right (((B.2.2.2.2.2.2.2.2.2.2.2.1 x.1).symm).mono_left hx)

/-- At a fixed positive family, this is an exact equivalence. The
closed mixed obstacle exists if and only if each original empty core
avoids the positive carriers pointwise. -/
theorem cdxSolUltra_positiveEnvelope_exists_iff_coreAvoid
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1) :
    (∃ Z : Set M, IsClosed Z ∧
      (∀ y, (Bpos y).1.bodyCarrier ∪ (Bpos y).1.openCapsCarrier ⊆ Z) ∧
      (∀ x : I, Sel.P x = ∅ → Disjoint (Set.range (G.C x).disc.core) Z) ∧
      (∀ x : I, Sel.P x = ∅ → Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z)) ↔
    (∀ x : I, Sel.P x = ∅ → ∀ y : {y : I // Sel.P y ≠ ∅},
      Disjoint (Set.range (G.C x).disc.core) ((Bpos y).1.bodyCarrier ∪ (Bpos y).1.openCapsCarrier)) := by
  constructor
  · rintro ⟨Z,_,hSub,hC,_⟩ x hx y
    exact (hC x hx).mono_right (hSub y)
  · intro hCore
    let F (x : {x : I // Sel.P x ≠ ∅}) := (Bpos x).1.bodyCarrier ∪ (Bpos x).1.openCapsCarrier
    refine ⟨⋃ y, F y, (cdxSolUltra_positiveBranchCarrier_locallyFinite_closed Sel Bpos).2,
      (fun y => subset_iUnion F y), (fun x hx => disjoint_iUnion_right.mpr (hCore x hx)), ?_⟩
    intro x hx
    refine disjoint_iUnion_right.mpr fun y => cdxSolUltra_halfBranch_avoids_other_rim x y.1 ?_ (Bpos y)
    intro hxy
    exact y.2 (hxy ▸ hx)

/-- With the untouched rims already excluded, the genuine mixed-branch
clearance only concerns original open core points. -/
theorem cdxSolUltra_positiveBranch_coreAvoid_iff_openCoreAvoid
    (x y : I) (hxy : x ≠ y) (B : CdxSolUltraHalfBranch (sep := sep) y) :
    Disjoint (Set.range (G.C x).disc.core) (B.1.bodyCarrier ∪ B.1.openCapsCarrier) ↔
      Disjoint ((G.C x).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
        (B.1.bodyCarrier ∪ B.1.openCapsCarrier) := by
  constructor
  · intro h
    exact h.mono_left (image_subset_range _ _)
  · intro h
    rw [disjoint_left]
    rintro m ⟨u,rfl⟩ hm
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact disjoint_left.mp h ⟨u,hu,rfl⟩ hm
    · have hn : ‖(u : Euc2)‖ = 1 := le_antisymm
        (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt (fun hlt => hu (mem_ball_zero_iff.mpr hlt)))
      let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hn⟩
      exact disjoint_left.mp (cdxSolUltra_halfBranch_avoids_other_rim x y hxy B)
        ⟨q,((G.C x).disc.agrees_boundary q).symm⟩ hm

/-- Strengthened mixed assembly. No separate closed-set witness, no
positive-branch localization certificate, and no extra rim clearance
are supplied. The one remaining mixed-family clearance hypothesis is
pointwise avoidance of each zero-selection branch's original core. -/
theorem cdxSolUltra_controlledInvariant_of_positiveBranches_coreAvoid
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : I // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hPosOpen : ∀ x y, x ≠ y → Disjoint (Bpos x).1.openCapsCarrier (Bpos y).1.bodyCarrier)
    (hCoreAvoid : ∀ x : I, Sel.P x = ∅ → ∀ y : {x : I // Sel.P x ≠ ∅},
      Disjoint (Set.range (G.C x).disc.core) ((Bpos y).1.bodyCarrier ∪ (Bpos y).1.openCapsCarrier)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 := by
  obtain ⟨Z,hZ,hSub,hC,hB⟩ := (cdxSolUltra_positiveEnvelope_exists_iff_coreAvoid Sel Bpos).mpr hCoreAvoid
  exact cdxSolUltra_controlledInvariant_of_positiveBranches hFull probe hClear Sel Bpos
    hPosPW hPosOpen Z hZ hSub hC hB

end PositiveFamily

/-- Sufficient residual producer: only the inhabited-puncture branches
are constructed, with their inter-branch disjointness and avoidance of
the original zero-puncture cores. -/
def CdxSolUltraPositiveCoreAvoidSupply : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        ∀ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          Nonempty (S2BPuncIdx Sel) →
          let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
          let Ipos := {x : I // Sel.P x ≠ ∅}
          ∃ Bpos : ∀ x : Ipos, CdxSolUltraHalfBranch (sep := sep) x.1,
            Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier) ∧
            (∀ x y, x ≠ y → Disjoint (Bpos x).1.openCapsCarrier (Bpos y).1.bodyCarrier) ∧
            (∀ x : I, Sel.P x = ∅ → ∀ y : Ipos,
              Disjoint (Set.range (G.C x).disc.core) ((Bpos y).1.bodyCarrier ∪ (Bpos y).1.openCapsCarrier))

theorem cdxSolUltra_enriched_supply_of_positiveCoreAvoidSupply
    (h : CdxSolUltraPositiveCoreAvoidSupply) : SwRootWireEnrichedV3BControlledSupply := by
  apply cdxSolUltra_enriched_supply_iff_nonemptySelection.mpr
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra G Sel hNE
  obtain ⟨Bpos,hPw,hOpen,hCore⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra G Sel hNE
  exact cdxSolUltra_controlledInvariant_of_positiveBranches_coreAvoid hFull probe hClear Sel Bpos hPw hOpen hCore

theorem cdxSolUltra_hP1A_v3_of_positiveCoreAvoidSupply
    (h : CdxSolUltraPositiveCoreAvoidSupply) : Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply (cdxSolUltra_enriched_supply_of_positiveCoreAvoidSupply h)

#print axioms cdxSolUltra_heightOne_body_openCaps_eq_full
#print axioms cdxSolUltra_heightOne_body_openCaps_compact
#print axioms cdxSolUltra_positiveBranchCarrier_locallyFinite_closed
#print axioms cdxSolUltra_halfBranch_avoids_other_rim
#print axioms cdxSolUltra_positiveEnvelope_exists_iff_coreAvoid
#print axioms cdxSolUltra_positiveBranch_coreAvoid_iff_openCoreAvoid
#print axioms cdxSolUltra_controlledInvariant_of_positiveBranches_coreAvoid
#print axioms cdxSolUltra_enriched_supply_of_positiveCoreAvoidSupply
#print axioms cdxSolUltra_hP1A_v3_of_positiveCoreAvoidSupply
end Poincare4DModern.Core
