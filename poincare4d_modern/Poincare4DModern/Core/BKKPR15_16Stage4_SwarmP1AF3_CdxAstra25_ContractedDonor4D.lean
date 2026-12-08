import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D1_ObstaclePack4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_63_ExactDualNoBBHit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D

/-! A contracted sphere dual to the Stage-3 Whitney disk can be chosen
simultaneously clear of the separated input cores and the selected generic
cores at the parallel branches. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

local notation "Idx" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

private theorem initial_cores_closed :
    IsClosed (⋃ x : Idx, Set.range (extra05E_sub25_initCap sep x).disc.core) := by
  have hLF : LocallyFinite fun x : Idx => Set.range (extra05E_sub25_initCap sep x).disc.framing := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine extra05E_lf_of_finite_fiber_and_control (η := extra05_r1WhitRadius η_fill) P.continuous_r P.proper_r
      (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => x.1) (fun k => ?_)
      (extra05E_stage1_thickening_lf S1) (fun x => ?_) (fun x => ?_)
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
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact (hLF.subset fun x => (extra05E_sub25_initCap sep x).disc.range_core_subset).isClosed_iUnion
    fun x => (isCompact_range (extra05E_sub25_initCap sep x).disc.core.continuous).isClosed

/-- The exact-neck contraction has a uniform positive normal thickness
at which the donor misses both versions of every parallel A and B sheet. -/
theorem cdxAstra25_contracted_donor_clear_initial_and_generic
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (G : Extra05EGenericCapFamily
      (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq)) (extra05E_sub25_initCap sep)
      P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (k : Qv.Q.S.κ) :
    ∃ D : SwarmV5.SwarmGuideContractionSphere Qv k (extra05_r2WhitRadius η_fill),
      ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ (y : SphereS2) (w : ClosedD2), ‖w.1‖ ≤ d →
        ∀ x : Idx, D.sphere.framing (y,w) ∉ Set.range (extra05E_sub25_initCap sep x).disc.core ∧
          D.sphere.framing (y,w) ∉ Set.range (G.C x).disc.core := by
  let Z := (⋃ x : Idx, Set.range (extra05E_sub25_initCap sep x).disc.core) ∪
    cdxUltra25B_genericCoreUnion G
  have hZcl : IsClosed Z := (initial_cores_closed sep).union (cdxUltra25B_genericCoreUnion_closed G)
  have hZ (m : Qv.Q.S.κ) : Disjoint Z (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    refine Disjoint.union_left (disjoint_iUnion_left.mpr ?_) (cdxUltra25B_exactDual_clear_genericCoreUnion G m).symm
    rintro ⟨l,⟨i|i,h⟩⟩
    · exact ((sep.hCpar_disj_M1 m l i h).1).mono_right subset_union_right
    · exact ((sep.hCpar_disj_M1 m l i h).2).mono_right subset_union_right
  have hRet : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.1.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  obtain ⟨ownProbe,hOwn⟩ := hClear.2.2.2
  obtain ⟨Obs⟩ := s31s_build_obstaclePack Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    ownProbe S1 hOwn (extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRet) sep Z hZcl hZ k
  obtain ⟨B,hCol,_,hSheet,hSub,_,_⟩ := (sep.M_B1 k).exists_thinHalfCollar_slab_avoids_closed_v5
    Obs.hZextS_cl Obs.hSlab_disj_ZextS Obs.hMBk_core_disj_ZextS
  have hRad : ∀ t : HalfLine, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((extra05_r1PreSlab_le_r1SlabClear η_fill t).trans
            ((extra05_r1SlabClear_le_r1Whit η_fill t).trans (extra05_r1Whit_le_r1Cap η_fill t)))))
  obtain ⟨D,_,_,hRng⟩ := SwarmV5.exists_swarmRound2_exact_contraction_of_capB Qv hLift k B
    (fun p hp => (hCol p hp).trans (sep.validMB1.hCollar k p hp))
    (fun s l => (hSheet s).mono_right fun _ hy => Obs.hZextS_eq ▸ Or.inl (Or.inl (Obs.hCol_sub l hy)))
    (fun s l => (hSheet s).mono_right fun _ hy => by
      rw [Obs.hZextS_eq]
      by_cases hl : l = k
      · subst l
        exact Or.inl (Or.inr hy)
      · exact Or.inl (Or.inl (Obs.hWfor_sub l hl hy)))
    (hasControlDiameter_mono_radius (extra05_r1Whit_le_r1Cap η_fill) ((sep.validMB1.hSmall k).mono hSub)) hRad
  have hDisj : Disjoint (Set.range D.sphere.core) Obs.Z_ext := by
    rw [hRng,Set.disjoint_left]
    intro z h hz
    rcases h with (⟨u, hu, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩
    · exact disjoint_left.mp Obs.hNS_disj_Zext (Or.inl ⟨u,hu,rfl⟩) hz
    · exact disjoint_left.mp (hSheet true) ⟨u,rfl⟩ (Obs.hZextS_eq ▸ Or.inl (Or.inl hz))
    · exact disjoint_left.mp (hSheet false) ⟨u,rfl⟩ (Obs.hZextS_eq ▸ Or.inl (Or.inl hz))
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨d,hd,hd1,hAvoid⟩ := swarmW10_sphere_exists_thin_avoid D.sphere
    (C := Set.univ) isCompact_univ hZcl (fun y _ => disjoint_left.mp (hDisj.mono_right Obs.hBody_sub) ⟨y,rfl⟩)
  refine ⟨D,d,hd,hd1,fun y w hw x => ?_⟩
  have hh := hAvoid y trivial w hw
  exact ⟨fun h => hh (Or.inl (mem_iUnion.mpr ⟨x,h⟩)),fun h => hh (Or.inr (mem_iUnion.mpr ⟨x,h⟩))⟩

#print axioms cdxAstra25_contracted_donor_clear_initial_and_generic
end Poincare4DModern.Core
