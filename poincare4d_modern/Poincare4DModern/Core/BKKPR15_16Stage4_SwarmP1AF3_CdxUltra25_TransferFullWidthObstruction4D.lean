import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D

/-!
The fresh Stage-0 parallel transverse copies in Fig. 16.12 cannot carry
their original full-width B attaching regions unchanged into a Stage-2
branch of frozen V3.  This test includes A-branches and local-fill
branches, and the actual glued Stage-1 necks, not just model tori.
Normal thinning or a genuinely moved donor attachment is necessary.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
  {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {ha : |α| ≤ 1/16}
  {hw : 0 < ρ} {hw' : ρ ≤ 1/32}

private theorem donor_wall
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ ha hw hw') (p : attachingRegion) :
    T.torusMap (torusBasisBMap p) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map := by
  have hB8 : |-(8 * α)| ≤ 1/2 := extra05E_abs_neg_eight_le_half ha
  rw [T.basisB_eq p, ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hw hw').disc.agrees_boundary p]
  exact ⟨swarmParAttachingCoord sgn hB8 hw hw' p,rfl⟩

/-- Exact exclusion from every actual Stage-1 thickening, including attached necks,
for the B attaching region of a fresh full-width copy. -/
theorem cdxUltra25_transfer_BSeam_clear_all_stage1
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ ha hw hw')
    (hFresh : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
        let b := S1.parTorus_bounds x.1 x.2.1 x.2.2
        Disjoint (T.torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
            (S1.parTorusSgn x.1 x.2.1 x.2.2) b.1 b.2.1 b.2.2).torusMap '' swarmFullThickTorus4D))
    (k : Qv.Q.S.κ) :
    Disjoint (T.torusMap '' Set.range torusBasisBMap) (S1.T k).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq, Set.disjoint_left]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ hp
  have hwall := donor_wall T p
  have hcap : T.torusMap (torusBasisBMap p) ∈ Set.range (Qv.capSmooth l (extra05_capBIdx Qv l)).disc.framing := by
    obtain ⟨q,hq⟩ := hwall
    exact ⟨q.1, ((Qv.capSmooth l (extra05_capBIdx Qv l)).disc.agrees_boundary q).trans hq⟩
  have hobs : T.torusMap (torusBasisBMap p) ∈
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
          Set.range (Qv.capSmooth m c).disc.framing :=
    Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨extra05_capBIdx Qv l,hcap⟩⟩)
  rcases hp with hret | htor
  · exact Set.disjoint_left.mp (hClear.2.2.2.2.2 k l (extra05_capBIdx Qv l)) hret hcap
  · obtain ⟨j,hj⟩ := mem_iUnion.mp htor
    have hk := hClear.2.2.1 k j
    cases he : S1.kind k j with
    | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
      rw [he] at hk
      exact Set.disjoint_left.mp hk.2 hj hobs
    | parallelTorus m s a w ha' hw0 hw1 hA hB =>
      rw [he] at hk
      obtain ⟨N,_,hSub,hN⟩ := hk.2.2.2.1
      rcases hSub hj with hn | hmodel
      · exact Set.disjoint_left.mp hN hn hobs
      · have hi : S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]
        let x : SwarmV5.SwarmStage1ParPunctureIdx S1 := ⟨k,⟨j,hi⟩⟩
        have h := hFresh x
        dsimp only [x] at h
        obtain ⟨hl,hs,hα,hρ⟩ := S1.parTorus_eq_of_kind k j he hi
        have hmaps : (SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel k j hi)
            (S1.parTorusSgn k j hi) (S1.parTorus_bounds k j hi).1
            (S1.parTorus_bounds k j hi).2.1 (S1.parTorus_bounds k j hi).2.2).torusMap =
            (SwarmV5.swarmLiftParTorus Qv hLift m s ha' hw0 hw1).torusMap := by
          funext z
          rw [SwarmV5.SwarmLiftedParallelTorus.torusMap_eq,
            SwarmV5.SwarmLiftedParallelTorus.torusMap_eq,hl,hs,hα,hρ]
        rw [hmaps] at h
        exact Set.disjoint_left.mp h
          ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D (s2bCollarOutPt_mem_model true p),rfl⟩ hmodel

/-- For a fresh full-width Stage-0 donor, *every* original B attaching-wall
point is outside *every* Stage-2 body in any frozen V3 witness. -/
theorem cdxUltra25_transfer_BSeam_clear_all_V3_bodies
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ ha hw hw')
    (hFresh : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
        let b := S1.parTorus_bounds x.1 x.2.1 x.2.2
        Disjoint (T.torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
            (S1.parTorusSgn x.1 x.2.1 x.2.2) b.1 b.2.1 b.2.2).torusMap '' swarmFullThickTorus4D))
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
    Disjoint (T.torusMap '' Set.range torusBasisBMap)
      ((S2.GA k j).bodyCarrier ∪ (S2.GB k j).bodyCarrier) := by
  have hS1 := cdxUltra25_transfer_BSeam_clear_all_stage1 hClear T hFresh k
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩ hBody
  have hmem : T.torusMap (torusBasisBMap p) ∈ T.torusMap '' Set.range torusBasisBMap :=
    ⟨_,⟨p,rfl⟩,rfl⟩
  rcases hBody with hGA | hGB
  · exact Set.disjoint_left.mp (W3.hGA_openBody_clear_bB k j l)
      ⟨hGA, fun hs => Set.disjoint_left.mp hS1 hmem ((S1.T k).stage.toThickened.basisA_subset j hs)⟩
      (donor_wall T p)
  · exact Set.disjoint_left.mp (W3.hGB_openBody_clear_bB k j l)
      ⟨hGB, fun hs => Set.disjoint_left.mp hS1 hmem ((S1.T k).stage.toThickened.basisB_subset j hs)⟩
      (donor_wall T p)

/-- The actual positive-width Fig.16.12 bank, allocated at selected partner bases,
has a persistent obstruction to retaining the literal full framing. The bank
exists independently of any eventual frozen V3 witness. -/
theorem cdxUltra25_exists_transferCopyBank_excluding_fullBSeams
    {η_cap η_pre2 η_sep : ControlRadius}
    {oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift oc S1}
    {G : Extra05EGenericCapFamily
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep)
        P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (a w : S2BPuncIdx Sel → ℝ)
      (ha : ∀ p, |a p| ≤ 1/16) (hw : ∀ p, 0 < w p) (hw' : ∀ p, w p ≤ 1/32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv
        (cdxAstra25_partnerBase Sel p) false (a p) (w p) (ha p) (hw p) (hw' p)),
      (∀ p, 0 < a p ∧ a p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧
        a p ≤ 1/200 ∧ w p ≤ a p / 8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p, (T p).torusMap (torusChordMap 0) ∈
        S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p k, Disjoint ((T p).torusMap '' Set.range torusBasisBMap)
        (S1.T k).stage.toThickened.thickening) ∧
      ∀ {η_b η_c η_t : ControlRadius}
        {S : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_b}
        (_W : V0Round1WitnessV3Gen η_c η_t Qv hLift S1 S)
        (p : S2BPuncIdx Sel) k (j : Fin (S1.T k).stage.toThickened.genus),
        Disjoint ((T p).torusMap '' Set.range torusBasisBMap)
          ((S.GA k j).bodyCarrier ∪ (S.GB k j).bodyCarrier) ∧
        ¬ ((T p).torusMap '' modelPuncturedTorus4D ⊆
          (S.GA k j).bodyCarrier ∪ (S.GB k j).bodyCarrier) := by
  obtain ⟨a,w,ha,hw,hw',T,hnum,hpw,hlf,hHit,_,_,hFresh⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨a,w,ha,hw,hw',T,hnum,hpw,hlf,fun p => ?_,?_,?_⟩
  · obtain ⟨_,_,_,_,hr,_⟩ := hHit p
    exact hr
  · exact fun p k => cdxUltra25_transfer_BSeam_clear_all_stage1 hClear (T p) (hFresh p) k
  · intro _ _ _ S W p k j
    have hDisj := cdxUltra25_transfer_BSeam_clear_all_V3_bodies hClear (T p) (hFresh p) W k j
    refine ⟨hDisj,?_⟩
    intro hsub
    let q : attachingRegion := ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    exact Set.disjoint_left.mp hDisj ⟨_,⟨q,rfl⟩,rfl⟩
      (hsub ⟨_,s2bCollarOutPt_mem_model true q,rfl⟩)

#print axioms cdxUltra25_exists_transferCopyBank_excluding_fullBSeams
#print axioms cdxUltra25_transfer_BSeam_clear_all_stage1
#print axioms cdxUltra25_transfer_BSeam_clear_all_V3_bodies
end Poincare4DModern.Core
