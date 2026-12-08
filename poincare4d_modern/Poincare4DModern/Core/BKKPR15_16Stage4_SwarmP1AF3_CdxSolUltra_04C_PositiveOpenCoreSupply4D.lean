import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04B_SimultaneousPositiveCapCoreClearance4D

/-!
An exact supply-level characterization of the narrowed geometric problem.
Foreign-body and original zero-selection-core avoidance by top caps
may be required merely on the open child cores: the full normal
directions can be thinned automatically, simultaneously over the
entire originally supplied selection.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The existing positive-branch supply with its external top-cap
clearance conditions restricted to open child cores. Individual
half-branch geometric witnesses and pairwise body separation are
still required. -/
def CdxSolUltraPositiveOpenCapCoreSupply : Prop :=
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
            (∀ x : {x : I // Sel.P x = ∅}, ∀ y : Ipos,
              Disjoint (Set.range (G.C x.1).disc.core) (Bpos y).1.bodyCarrier) ∧
            (∀ x j, Disjoint (((Bpos x).1.childA j).disc.core ''
              {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) ∧
            (∀ x j, Disjoint (((Bpos x).1.childB j).disc.core ''
              {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x))

/-- Exact equivalence, not just a sufficient stronger input:
the complete old carrier-avoidance proposition and the new
open-core-only top-cap proposition imply one another. -/
theorem cdxSolUltra_positiveCoreAvoidSupply_iff_openCapCoreSupply :
    CdxSolUltraPositiveCoreAvoidSupply ↔ CdxSolUltraPositiveOpenCapCoreSupply := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra G Sel hNE
    let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
    let Ipos := {x : I // Sel.P x ≠ ∅}
    obtain ⟨Bpos, hPW, hOpen, hCore⟩ :=
      h η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra G Sel hNE
    have hAll (x : Ipos) : Disjoint (Bpos x).1.openCapsCarrier
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) :=
      Disjoint.union_right
        (disjoint_iUnion_right.mpr (fun y => hOpen x y.1 (fun hxy => y.2 hxy.symm)))
        (disjoint_iUnion_right.mpr (fun y => ((hCore y.1 y.2 x).symm).mono_left subset_union_right))
    refine ⟨Bpos, hPW, fun x y => (hCore x.1 x.2 y).mono_right subset_union_left, ?_, ?_⟩
    · intro x j
      apply (hAll x).mono_left
      rintro m ⟨u,hu,rfl⟩
      exact Or.inl (mem_iUnion.mpr ⟨j, (u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩)
    · intro x j
      apply (hAll x).mono_left
      rintro m ⟨u,hu,rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, (u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩)
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra G Sel hNE
    obtain ⟨Bpos, hPW, hEmp, hA, hB⟩ :=
      h η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra G Sel hNE
    obtain ⟨Dpos, _, _, _, hDPW, hDOpen, hDCore⟩ :=
      cdxSolUltra_positiveBranches_topCapCoreClear_upgrade Sel Bpos hPW hEmp hA hB
    exact ⟨Dpos,hDPW,hDOpen,hDCore⟩

theorem cdxSolUltra_enriched_supply_of_positiveOpenCapCoreSupply
    (h : CdxSolUltraPositiveOpenCapCoreSupply) : SwRootWireEnrichedV3BControlledSupply :=
  cdxSolUltra_enriched_supply_of_positiveCoreAvoidSupply
    (cdxSolUltra_positiveCoreAvoidSupply_iff_openCapCoreSupply.mpr h)

theorem cdxSolUltra_hP1A_v3_of_positiveOpenCapCoreSupply
    (h : CdxSolUltraPositiveOpenCapCoreSupply) : Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply (cdxSolUltra_enriched_supply_of_positiveOpenCapCoreSupply h)

#print axioms cdxSolUltra_positiveCoreAvoidSupply_iff_openCapCoreSupply
#print axioms cdxSolUltra_enriched_supply_of_positiveOpenCapCoreSupply
#print axioms cdxSolUltra_hP1A_v3_of_positiveOpenCapCoreSupply

end Poincare4DModern.Core
