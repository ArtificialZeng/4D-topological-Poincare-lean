import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact-dual clearance is not geometric duality to the B cap sheets.
In a legal post-separation generic family the entire exact dual carrier
is disjoint from all cap cores, not just from the B sheets. Local
finiteness gives a positive uniform room around each compact part of
that carrier, even when the branch index is infinite. Consequently
small parallel copies supported in that room cannot provide the
unique B-sheet intersection needed for tubing away a B-B hit.
This does not exclude a different dual sphere or a different stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
variable (G : Extra05EGenericCapFamily
    (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))

/-- All actual post-separation core sheets, including both types. -/
def cdxUltra25B_genericCoreUnion : Set M :=
  ⋃ x : I, Set.range (G.C x).disc.core

theorem cdxUltra25B_genericCoreUnion_closed :
    IsClosed (cdxUltra25B_genericCoreUnion G) := by
  have hLF : LocallyFinite fun x : I => Set.range (G.C x).disc.core :=
    G.lf.subset fun x => (G.C x).disc.range_core_subset
  have : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact hLF.isClosed_iUnion fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed

/-- The exact carrier of any separated main B cap is disjoint from
every sheet of the actual generic parallel-family cores. -/
theorem cdxUltra25B_exactDual_clear_genericCoreUnion (k : Qv.Q.S.κ) :
    Disjoint (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))
      (cdxUltra25B_genericCoreUnion G) := by
  refine disjoint_iUnion_right.mpr fun x => (G.core_disj x).symm.mono_left ?_
  exact (subset_union_right.trans (Set.subset_iUnion
    (fun m => Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) k)).trans subset_union_right

/-- A compact piece of the exact dual carrier has a single positive
ambient clearance radius against the entire generic family. No finite
index assumption is needed. -/
theorem cdxUltra25B_exactDual_compact_room (k : Qv.Q.S.κ)
    {L : Set M} (hL : IsCompact L)
    (hSub : L ⊆ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ L) (cdxUltra25B_genericCoreUnion G) := by
  have hDisj := (cdxUltra25B_exactDual_clear_genericCoreUnion G k).mono_left hSub
  obtain ⟨δ,hδ,hRoom⟩ := hL.exists_thickening_subset_open
    (cdxUltra25B_genericCoreUnion_closed G).isOpen_compl
    (Set.disjoint_left.mp hDisj)
  exact ⟨δ,hδ,Set.disjoint_left.mpr fun _ hm hb => hRoom hm hb⟩

/-- The separated main B cap itself has a uniform full normal tube
which meets no current parallel core. In particular choosing an
arbitrarily small nonzero constant normal displacement does not
create a geometric dual to any of these parallel B sheets. -/
theorem cdxUltra25B_mainB_normalTube_clear_genericCoreUnion (k : Qv.Q.S.κ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧
      Disjoint ((sep.M_B1 k).disc.framing '' {p : StandardHandle |
        ‖(p.2 : Euc 2)‖ ≤ d}) (cdxUltra25B_genericCoreUnion G) := by
  have : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hDisj : Disjoint (Set.range (sep.M_B1 k).disc.core)
      (cdxUltra25B_genericCoreUnion G) :=
    (cdxUltra25B_exactDual_clear_genericCoreUnion G k).mono_left subset_union_right
  obtain ⟨d,hd,hdle,hTube⟩ := r2b_smoothCap_tube_disj_closed (sep.M_B1 k)
    (K_u := Set.univ) isCompact_univ (cdxUltra25B_genericCoreUnion_closed G)
    (by simpa only [Set.image_univ] using hDisj)
  refine ⟨d,hd,hdle,hTube.mono_left ?_⟩
  exact Set.image_mono fun p hp => ⟨Set.mem_univ _,hp⟩

/-- A single threshold works for every lower-degree parallel sheet
and each normal slice of the selected main disk. -/
theorem cdxUltra25B_mainB_smallSlices_no_parallel_hit (k : Qv.Q.S.κ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧
      ∀ (w : ClosedD2), ‖(w : Euc 2)‖ ≤ d →
        ∀ (x : I) (u v : ClosedD2),
          (sep.M_B1 k).disc.framing (u,w) ≠ (G.C x).disc.core v := by
  obtain ⟨d,hd,hdle,hTube⟩ := cdxUltra25B_mainB_normalTube_clear_genericCoreUnion G k
  refine ⟨d,hd,hdle,?_⟩
  intro w hw x u v he
  exact Set.disjoint_left.mp hTube ⟨(u,w),hw,rfl⟩
    (mem_iUnion.mpr ⟨x,v,he.symm⟩)

/-- Any proposed sphere confined to that exact compact room is also
unusable as a geometric dual to one of the present sheets. -/
theorem cdxUltra25B_no_generic_hit_of_exactDual_room (k : Qv.Q.S.κ)
    {L : Set M} (hL : IsCompact L)
    (hSub : L ⊆ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {A : Type} (f : A → M), Set.range f ⊆ Metric.thickening δ L →
        ∀ (a : A) (x : I) (u : ClosedD2), f a ≠ (G.C x).disc.core u := by
  obtain ⟨δ,hδ,hRoom⟩ := cdxUltra25B_exactDual_compact_room G k hL hSub
  refine ⟨δ,hδ,?_⟩
  intro A f hf a x u he
  exact Set.disjoint_left.mp hRoom (hf (mem_range_self a))
    (mem_iUnion.mpr ⟨x,u,he.symm⟩)

#print axioms cdxUltra25B_genericCoreUnion
#print axioms cdxUltra25B_genericCoreUnion_closed
#print axioms cdxUltra25B_exactDual_clear_genericCoreUnion
#print axioms cdxUltra25B_exactDual_compact_room
#print axioms cdxUltra25B_mainB_normalTube_clear_genericCoreUnion
#print axioms cdxUltra25B_mainB_smallSlices_no_parallel_hit
#print axioms cdxUltra25B_no_generic_hit_of_exactDual_room
end Poincare4DModern.Core
