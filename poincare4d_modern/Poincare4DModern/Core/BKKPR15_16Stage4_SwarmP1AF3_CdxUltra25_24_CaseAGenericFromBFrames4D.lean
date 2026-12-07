import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreserveEmbeddedGeneric4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreferredSelection4D

/-! Concrete Sub2.5 specialization of the embedded-core preserving relative
generic sweep. If the initial B cap *framings* are embedded and pairwise
disjoint, all Case-B targets can be avoided after generic perturbation.
No restrictions on A self hits or A/B cross hits are imposed. -/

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
theorem cdxUltra25_exists_generic_caseA_of_initial_B_framings
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hB_inj : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      x.2.1.isRight = true → Function.Injective (extra05E_sub25_initCap sep x).disc.framing)
    (hB_pw : ∀ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      x ≠ y → x.2.1.isRight = true → y.2.1.isRight = true →
      Disjoint (Set.range (extra05E_sub25_initCap sep x).disc.framing)
        (Set.range (extra05E_sub25_initCap sep y).disc.framing)) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      ∃ Sel : Extra05EPunctureSelection G,
        ∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false := by
  classical
  have hStage1_lf := extra05E_stage1_thickening_lf S1
  have hZopen_cl : IsClosed (extra05E_sub25_Zopen Qv S1) :=
    ((hStage1_lf.isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      IsClosed (extra05E_sub25_Zcore sep x) := fun x =>
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (extra05E_isClosed_iUnion_MA1_exactDualCore sep)
  have hBdy_sub_Zopen : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Set.range (extra05E_sub25_parBdry x).map ⊆ extra05E_sub25_Zopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact ((S1.T k).stage.toThickened.basisA_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
    · exact ((S1.T k).stage.toThickened.basisB_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
  have hBdy_pw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Disjoint (Set.range (extra05E_sub25_parBdry x).map)
        (Set.range (extra05E_sub25_parBdry y).map) := by
    rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have hdisj := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi
      cases i₁ <;> cases i₂ <;> exact hdisj
    · have hS1_pw := S1.stage1_pw hk
      have hSub1 : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₁, ⟨i₁, h₁⟩⟩).map ⊆
          (S1.T k₁).stage.toThickened.thickening := by
        cases i₁ with
        | inl j₁ => exact (S1.T k₁).stage.toThickened.basisA_subset j₁
        | inr j₁ => exact (S1.T k₁).stage.toThickened.basisB_subset j₁
      have hSub2 : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₂, ⟨i₂, h₂⟩⟩).map ⊆
          (S1.T k₂).stage.toThickened.thickening := by
        cases i₂ with
        | inl j₂ => exact (S1.T k₂).stage.toThickened.basisA_subset j₂
        | inr j₂ => exact (S1.T k₂).stage.toThickened.basisB_subset j₂
      exact hS1_pw.mono hSub1 hSub2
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
  obtain ⟨G,hG_inj⟩ := cdxUltra25_exists_generic_capFamily_preserve_embedded
    (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)
    hZopen_cl hZcore_cl hBdy_sub_Zopen hBdy_pw hInit_lf hInit_open hInit_core
  refine ⟨G,(cdxUltra25_sub25_caseA_targets_iff G).mpr ?_⟩
  intro x y u v hx hy hEq
  by_cases hxy : x = y
  · subst y; exact Prod.ext rfl (hG_inj x (hB_inj x hx) hEq)
  · exfalso
    exact Set.disjoint_left.mp (hB_pw x y hxy hx hy)
      (G.sub x ((G.C x).disc.range_core_subset ⟨u,rfl⟩))
      (G.sub y ((G.C y).disc.range_core_subset ⟨v,hEq.symm⟩))

#print axioms cdxUltra25_exists_generic_caseA_of_initial_B_framings
end Poincare4DModern.Core
