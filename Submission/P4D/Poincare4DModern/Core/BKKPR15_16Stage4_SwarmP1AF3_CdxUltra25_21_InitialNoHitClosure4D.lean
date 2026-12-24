import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_10_EmbeddedCaseClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The empty-puncture construction can be applied directly to the actual
initial parallel caps if their collective core map is injective. This removes
any generic-perturbation or puncture-choice hypothesis in this subcase. -/

set_option autoImplicit false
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

set_option maxHeartbeats 3000000 in
/-- Initial parallel caps with no collective core collisions themselves
satisfy the full generic-family interface. No perturbation is necessary. -/
theorem cdxUltra25_initial_generic_of_joint_inj
    (hInj : Function.Injective (fun p :
      SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (extra05E_sub25_initCap sep p.1).disc.core p.2)) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      G.C = extra05E_sub25_initCap sep := by
  classical
  have hStage1_lf := extra05E_stage1_thickening_lf S1
  have hInit_lf : LocallyFinite fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Set.range (extra05E_sub25_initCap sep x).disc.framing := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine extra05E_lf_of_finite_fiber_and_control (η := extra05_r1WhitRadius η_fill) P.continuous_r P.proper_r
      (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => x.1) (fun k => ?_)
      hStage1_lf (fun x => ?_) (fun x => ?_)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
          SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'
      change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisA j).map a₀,
          ⟨a₀.1, (sep.C_parA k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisB j).map a₀,
          ⟨a₀.1, (sep.C_parB k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
  have hInit_open : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (u : Euc 2) ∈ OpenD2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ extra05E_sub25_Zopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩ u hu hmem
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).1 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u, hu, rfl⟩ hm
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu, rfl⟩ hm
  have hInit_core : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Set.range (extra05E_sub25_initCap sep x).disc.core) (extra05E_sub25_Zcore sep x) := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).1
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).1)
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).2
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).2)

  have hIdx_cnt : Countable (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    swarmW09B_countable_of_locallyFinite_nonempty hInit_lf fun x =>
      ⟨(extra05E_sub25_initCap sep x).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩⟩
  obtain ⟨enum, henum⟩ := @Countable.exists_injective_nat _ hIdx_cnt
  have hSelf (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2)
      (hne : u ≠ v) (hEq : (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep x).disc.core v) : False :=
    hne (congrArg Prod.snd (hInj (a₁ := (x,u)) (a₂ := (x,v)) hEq))
  have hPair (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hne : x ≠ y) (u v : ClosedD2)
      (hEq : (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v) : False :=
    hne (congrArg Prod.fst (hInj (a₁ := (x,u)) (a₂ := (y,v)) hEq))
  refine ⟨{
    C := extra05E_sub25_initCap sep
    r_col := fun _ => 1/2
    hr_col := fun _ => ⟨le_rfl, by norm_num⟩
    sub := fun _ => Subset.rfl
    collar := fun _ _ _ => rfl
    open_disj := hInit_open
    core_disj := hInit_core
    self_tr := fun x u v hne heq => (hSelf x u v hne heq).elim
    pair_tr := fun x y hne u v heq => (hPair x y hne u v heq).elim
    no_triple := fun x₁ x₂ _ u₁ u₂ _ hne _ _ hEq => (hne (hInj (a₁ := (x₁,u₁)) (a₂ := (x₂,u₂)) hEq)).elim
    self_fin := fun x => Set.finite_empty.subset (fun p hp => (hSelf x p.1 p.2 hp.1 hp.2).elim)
    pair_fin := fun x y hne => Set.finite_empty.subset (fun p hp => (hPair x y hne p.1 p.2 hp).elim)
    hit_lt_rcol_self := fun x u v hne hEq => (hSelf x u v hne hEq).elim
    hit_lt_rcol_pair := fun x y hne u v hEq => (hPair x y hne u v hEq).elim
    lf := hInit_lf
    enum := enum
    enum_inj := henum }, rfl⟩

/-- Actual frozen witness under collective injectivity of the initial
parallel-cap cores. This includes the empty parallel-index case. -/
theorem cdxUltra25_round1_of_initial_joint_inj
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hInj : Function.Injective (fun p :
      SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (extra05E_sub25_initCap sep p.1).disc.core p.2)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨G, hG⟩ := cdxUltra25_initial_generic_of_joint_inj hInj
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic G
  have hEmpty (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Sel.P x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hEq := Sel.partner_hit x ⟨u, hu⟩
    rw [hG] at hEq
    exact Sel.partner_ne x ⟨u, hu⟩ (hInj (a₁ := (x,u)) (a₂ := Sel.partner x ⟨u, hu⟩) hEq)
  exact cdxUltra25_round1_of_no_punctures hFull probe hClear.1 Sel hEmpty hClear.2.1

#print axioms cdxUltra25_initial_generic_of_joint_inj
#print axioms cdxUltra25_round1_of_initial_joint_inj

end Poincare4DModern.Core
