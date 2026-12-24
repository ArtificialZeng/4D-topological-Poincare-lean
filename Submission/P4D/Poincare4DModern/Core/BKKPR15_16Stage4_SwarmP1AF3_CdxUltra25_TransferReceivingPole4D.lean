import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferThinLiteral4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05A_Stage2AnchorCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The receiving Stage-1 pole of each actual reserved transverse copy is not
merely a core intersection: it has a whole 4D interior neighborhood in
the frozen receiving thickened base. Thus a push-down guide may reach it,
but no final Stage-2 body or open cap may keep the guide endpoint, or a
small angular annulus approaching it, even after arbitrarily small
normal thinning. The quantitative cutoff is local and does not rule out
the original radius-1/4 puncture or a different displaced donor.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private theorem retained_avoids_final_branch
    {η_branch : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k m : Qv.Q.S.κ) (j : Fin (S1.T m).stage.toThickened.genus) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ k)
      (((S2.GA m j).bodyCarrier ∪ (S2.GA m j).openCapsCarrier) ∪
       ((S2.GB m j).bodyCarrier ∪ (S2.GB m j).openCapsCarrier)) := by
  have hbody := (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2 k).mono_right
    ((subset_iUnion (fun j' => (S2.GA m j').bodyCarrier ∪ (S2.GB m j').bodyCarrier) j).trans
      (subset_iUnion (fun m' => ⋃ j', (S2.GA m' j').bodyCarrier ∪ (S2.GB m' j').bodyCarrier) m))
  have hr : S1.B.swarmRetainedBase S1.ρ k ⊆
      (S1.T k).stage.toThickened.thickening ∪
        (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier) := by
    have h := S1.stage1_thickening_eq k
    rw [h]
    exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  have ha := ((S2.openCapsAvoidAllBodies m k (Sum.inl j)).mono_right hr).symm
  have hb := ((S2.openCapsAvoidAllBodies m k (Sum.inr j)).mono_right hr).symm
  exact ((hbody.mono_right subset_union_left).union_right ha).union_right
    ((hbody.mono_right subset_union_right).union_right hb)

section Donor

variable {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ}
  {ha : |α| ≤ 1/16} {hw : 0 < w} {hw' : w ≤ 1/32}

/-- The strict receiving hit of the actual donor occupies a whole ambient
ball, and the pulled-back chord chart has a positive forbidden neighborhood.
This holds before any Stage-2 branches or separator restoration are chosen. -/
theorem cdxUltra25_transfer_receiving_pole_forbidden_neighborhood
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    (z : ClosedD2) (hz : ‖(z : Euc2)‖ < 1)
    (hStrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖z.1 - (S1.C l).u j‖)
    (hHit : (Qv.Q.S.whitney l).core z = T.torusMap (torusChordMap 0)) :
    ∃ e > (0 : ℝ), ∃ d > (0 : ℝ), d ≤ 1 / 8 ∧
      ball (T.torusMap (torusChordMap 0)) e ⊆ interior (S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ x ∈ ball (0 : Euc4) d,
        T.torusMap (torusChordMap x) ∈ ball (T.torusMap (torusChordMap 0)) e) ∧
      ∀ {η_b : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_b)
        m (j : Fin (S1.T m).stage.toThickened.genus),
        Disjoint (ball (T.torusMap (torusChordMap 0)) e)
          (((S2.GA m j).bodyCarrier ∪ (S2.GA m j).openCapsCarrier) ∪
            ((S2.GB m j).bodyCarrier ∪ (S2.GB m j).openCapsCarrier)) := by
  let p : StandardHandle := (z,⟨0,mem_closedBall_self zero_le_one⟩)
  have hInterior := cdx24_strictRetained_mem_interior S1 l p hz
    (mem_ball_self zero_lt_one) hStrict
  have heq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = T.torusMap (torusChordMap 0) :=
    (S1.B.swarmF_core_eq S1.ρ l z).trans hHit
  rw [heq] at hInterior
  obtain ⟨e,he,hE⟩ := Metric.isOpen_iff.mp isOpen_interior _ hInterior
  have h0_full : torusChordMap (0 : Euc4) ∈ swarmFullThickTorus4D := by
    rw [show (0 : Euc4) = euc2ProdToEuc4 (0,0) from by ext i; fin_cases i <;> rfl]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have h0_b : (0 : Euc4) ∈ {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 2} := by
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2
    rw [show (euc4ToEuc2Prod (0 : Euc4)).1 = 0 from by ext i; fin_cases i <;> rfl,norm_zero]
    norm_num
  have hChord : ContinuousAt torusChordMap (0 : Euc4) :=
    (SwarmV5.contDiffOn_torusChordMap_ball.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h0_b)).continuousAt
  have hCont : ContinuousAt (T.torusMap ∘ torusChordMap) (0 : Euc4) :=
    (T.htor_cd.continuousOn.continuousAt
      (T.htor_open.mem_nhds (T.htor_dom_full h0_full))).comp hChord
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hCont (Metric.ball_mem_nhds _ he))
  refine ⟨e,he,min d (1/8),lt_min hd (by norm_num),min_le_right _ _,hE,
    fun x hx => hD (Metric.ball_subset_ball (min_le_left _ _) hx),?_⟩
  intro _ S2 m j
  exact (retained_avoids_final_branch S2 l m j).mono_left (hE.trans interior_subset)

/-- In particular, a final body cannot contain an arbitrary positive normal
thinning of a radial collar whose angular radius approaches the receiving
pole. The explicit points are on the fixed zero-section. -/
theorem cdxUltra25_transfer_receiving_pole_no_small_unchanged_rim
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    (z : ClosedD2) (hz : ‖(z : Euc2)‖ < 1)
    (hStrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖z.1 - (S1.C l).u j‖)
    (hHit : (Qv.Q.S.whitney l).core z = T.torusMap (torusChordMap 0)) :
    ∃ d > (0 : ℝ), d ≤ 1 / 8 ∧
      ∀ (a lam : ℝ), 0 < a → a < d →
        ∀ {η_b : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_b)
          m (j : Fin (S1.T m).stage.toThickened.genus),
          T.torusMap (torusNormalScale lam (torusChordMap (WithLp.toLp 2 ![a,0,0,0]))) ∉
            (((S2.GA m j).bodyCarrier ∪ (S2.GA m j).openCapsCarrier) ∪
              ((S2.GB m j).bodyCarrier ∪ (S2.GB m j).openCapsCarrier)) := by
  obtain ⟨e,he,d,hd,hd8,_,hD,hNever⟩ :=
    cdxUltra25_transfer_receiving_pole_forbidden_neighborhood T z hz hStrict hHit
  refine ⟨d,hd,hd8,?_⟩
  intro a lam hapos ha_lt _ S2 m j
  let x : Euc4 := WithLp.toLp 2 ![a,0,0,0]
  have hnorm : ‖x‖ = a := by
    have hs : ‖x‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
      simp [x,Real.norm_eq_abs,sq_abs]
    nlinarith [norm_nonneg x]
  have hx : x ∈ ball (0 : Euc4) d := mem_ball_zero_iff.mpr (hnorm ▸ ha_lt)
  have hb : T.torusMap (torusChordMap x) ∈ ball (T.torusMap (torusChordMap 0)) e := hD x hx
  have heq : torusNormalScale lam (torusChordMap x) = torusChordMap x := by
    have hfst : (euc4ToEuc2Prod x).1 = WithLp.toLp 2 ![a,0] := by ext i; fin_cases i <;> rfl
    have hsnd : (euc4ToEuc2Prod x).2 = 0 := by ext i; fin_cases i <;> rfl
    unfold torusChordMap
    rw [hfst,hsnd]
    have hs : |a| ≤ 2 := by rw [abs_of_pos hapos]; linarith
    change torusNormalScale lam (torusThickMap (chordS1 a) (chordS1 0) 0) =
      torusThickMap (chordS1 a) (chordS1 0) 0
    rw [torusNormalScale_torusThickMap (norm_chordS1 hs) (norm_chordS1 (by norm_num)) (by simp),smul_zero]
  change T.torusMap (torusNormalScale lam (torusChordMap x)) ∉ _
  rw [heq]
  exact (Set.disjoint_left.mp (hNever S2 m j) hb)

end Donor

/-- The above mandatory excision applies to an actual independently reserved
copy for each selected physical hit, with positive local cutoffs. -/
theorem cdxUltra25_exists_selected_transfer_pole_rooms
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
      ∀ p, ∃ e > (0 : ℝ), ∃ d > (0 : ℝ), d ≤ 1 / 8 ∧
        ball ((T p).torusMap (torusChordMap 0)) e ⊆
          interior (S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel p)) ∧
        (∀ x ∈ ball (0 : Euc4) d, (T p).torusMap (torusChordMap x) ∈
          ball ((T p).torusMap (torusChordMap 0)) e) ∧
        ∀ {η_b : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_b)
          m (j : Fin (S1.T m).stage.toThickened.genus),
          Disjoint (ball ((T p).torusMap (torusChordMap 0)) e)
            (((S2.GA m j).bodyCarrier ∪ (S2.GA m j).openCapsCarrier) ∪
              ((S2.GB m j).bodyCarrier ∪ (S2.GB m j).openCapsCarrier)) := by
  obtain ⟨a,w,ha,hw,hw',T,hnum,hpw,hlf,hHits,_,_,_⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨a,w,ha,hw,hw',T,hnum,hpw,hlf,?_⟩
  intro p
  obtain ⟨z,hBand,hHit,hStrict,_,_⟩ := hHits p
  exact cdxUltra25_transfer_receiving_pole_forbidden_neighborhood (T p) z
    (hBand.trans ((Qv.Q.bandStart_lt_half _).trans (by norm_num))) hStrict hHit

#print axioms cdxUltra25_transfer_receiving_pole_forbidden_neighborhood
#print axioms cdxUltra25_transfer_receiving_pole_no_small_unchanged_rim
#print axioms cdxUltra25_exists_selected_transfer_pole_rooms

end Poincare4DModern.Core
