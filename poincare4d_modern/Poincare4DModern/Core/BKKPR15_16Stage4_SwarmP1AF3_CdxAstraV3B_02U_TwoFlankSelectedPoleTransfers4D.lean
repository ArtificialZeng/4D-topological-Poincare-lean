import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02R_SimultaneousGuidedTransfers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S_ActualDonorPolePaths4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02A_ActualTwoFlankSourceCollars4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A1_DisjointBallsAndBands4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

/-! Two displaced source parameters per crossing on a common cap for each branch. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private openCorePathIn from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S_ActualDonorPolePaths4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private def flankParameter (u v : Euc2) (s : ℝ) (b : Bool) : Euc2 :=
  if b then u + s • v else u - s • v

/-- Both prescribed banks are reached on one modified cap per source branch. The
two moved parameters can be placed arbitrarily close to each selected crossing.
The construction controls the whole family of frames and fixes the full normal
fibers at retained partners. -/
theorem cdxAstraV3B_two_flank_selected_pole_transfers
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (dir : S2BPuncIdx Sel → Euc2) (hdir : ∀ p, ‖dir p‖ = 1)
    (cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p) :
    ∃ (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < cut p) ∧
      (∀ p, (w p true).1 = p.2.1.1 + s p • dir p ∧
        (w p false).1 = p.2.1.1 - s p • dir p) ∧
      (∀ p b, (C p.1).disc.core (w p b) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ x (q : StandardHandle),
        (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have move (x : I) : ∃ (C : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : Sel.P x → ℝ) (w : Sel.P x → Bool → ClosedD2),
      (∀ u, 0 < s u ∧ s u < cut ⟨x,u⟩) ∧
      (∀ u b, (w u b).1 = flankParameter u.1.1 (dir ⟨x,u⟩) (s u) b) ∧
      (∀ u b, C.disc.core (w u b) = ((R b).torus ⟨x,u⟩).torusMap (torusChordMap 0)) ∧
      (∀ q : StandardHandle, (∀ u b, s u / 4 ≤ ‖q.1.1 - (w u b).1‖) →
        C.disc.framing q = (G.C x).disc.framing q) ∧
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1 = x → ∀ v : ClosedD2,
        C.disc.framing ((Sel.partner p.1 p.2).2,v) = (G.C x).disc.framing ((Sel.partner p.1 p.2).2,v)) ∧
      (∀ q : StandardHandle, G.r_col x ≤ ‖q.1.1‖ → C.disc.framing q = (G.C x).disc.framing q) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range C.disc.framing) := by
    let bd := s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
    let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
    have hClosed := Qv.Q.S.isClosed_obstacleW.union (isCompact_range bd.isEmbedding.continuous).isClosed
    obtain ⟨n,e,a,ha,hsub,hdis,hret⟩ := swMultiGlue_actual_branch_crossing_balls Sel x
      (lam := 1) (R_lim := G.r_col x) zero_lt_one (by simp) (fun u => cut ⟨x,u⟩) (fun u => hcut _)
    simp only [one_smul] at hsub hdis hret
    let idx (i : Fin n) : S2BPuncIdx Sel := ⟨x,e i⟩
    have flanks (i : Fin n) : ∃ s : ℝ, 0 < s ∧ s < a i ∧
        let c := flankParameter (e i).1.1 (dir (idx i)) s
        Disjoint (closedBall (c true) (s/4)) (closedBall (c false) (s/4)) ∧
        ∀ b, closedBall (c b) (s/4) ⊆ ball (e i).1.1 (a i) ∩ OpenD2 := by
      obtain ⟨s,hs,hcut',hsep,hroom,_⟩ :=
        cdxSolUltra_actual_selected_twoFlank_sourceCollars hFull (idx i) _ (hdir _) (a i) (ha i).1
      have hle : s/4 ≤ (3/2)*(s/4) := by linarith
      refine ⟨s,hs,hcut',hsep.mono (closedBall_subset_closedBall hle) (closedBall_subset_closedBall hle),?_⟩
      intro b
      cases b
      · exact (closedBall_subset_closedBall hle).trans (subset_union_right.trans hroom)
      · exact (closedBall_subset_closedBall hle).trans (subset_union_left.trans hroom)
    choose s hs hslt hsep hroom using flanks
    let c (i : Fin n) := flankParameter (e i).1.1 (dir (idx i)) (s i)
    have inner (i b) : c i b ∈ OpenD2 :=
      (hroom i b (mem_closedBall_self (div_nonneg (hs i).le (by norm_num)))).2
    let w (i b) : ClosedD2 := ⟨c i b,ball_subset_closedBall (inner i b)⟩
    let f := (Fintype.equivFin (Fin n × Bool)).symm
    let key j := (f j).1
    let side j := (f j).2
    let w' j := w (key j) (side j)
    let rad j := s (key j)/8
    have disk (j) : ball (w' j).1 (2*rad j) ⊆ closedBall (c (key j) (side j)) (s (key j)/4) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [rad]; linarith))
    have parentBall (j) : ball (w' j).1 (2*rad j) ⊆ closedBall (e (key j)).1.1 (2*a (key j)) :=
      (disk j).trans ((hroom _ _).trans (inter_subset_left.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [(ha (key j)).1])))))
    have sepDisks : Pairwise fun j l => Disjoint (ball (w' j).1 (2*rad j)) (ball (w' l).1 (2*rad l)) := by
      intro j l hne
      by_cases h : key j = key l
      · have hsides : side j ≠ side l := fun h' => hne (f.injective (Prod.ext h h'))
        apply Disjoint.mono (disk j) (disk l)
        rw [h]
        cases h₁ : side j <;> cases h₂ : side l
        · exact (hsides (h₁.trans h₂.symm)).elim
        · exact (hsep _).symm
        · exact hsep _
        · exact (hsides (h₁.trans h₂.symm)).elim
      · exact (hdis h).mono (parentBall j) (parentBall l)
    let pole j := ((R (side j)).torus (idx (key j))).torusMap (torusChordMap 0)
    obtain ⟨N,hN,hRoom,hDiam⟩ := cdxSolUltra_actualDonors_multiPartner_bodyRoom x
      (fun i => e i) key (fun j => R (side j))
    let U := N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range bd.map)
    have hPath (j) : JoinedIn U ((G.C x).disc.core (w' j)) (pole j) := by
      have h1 := openCorePathIn (G.C x) (inner (key j) (side j))
        (w := (e (key j)).1)
        (mem_ball_zero_iff.mpr ((Sel.P_lt_rcol x _ (e (key j)).2).trans (G.hr_col x).2))
        ((G.C x).disc.range_core_subset.trans (fun _ h => hRoom (Or.inl (Or.inl h))))
        (a := w' j)
      exact h1.trans (cdxAstraV3B_path_to_assigned_pole_in (R (side j)) (idx (key j)) hN
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨key j,Or.inl hw⟩))))
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨key j,Or.inr hw⟩)))))
    obtain ⟨C,hMove,_,hFrame,hRange⟩ := cdxAstraV3B_guided_transfers_in_source_disks (G.C x) w' rad
      (fun j => div_pos (hs (key j)) (by norm_num))
      (fun j => (disk j).trans ((hroom _ _).trans inter_subset_right)) sepDisks
      (fun _ => U) pole (fun _ => hN.sdiff hClosed)
      (fun _ => disjoint_left.mpr fun _ hv => hv.2) hPath
    refine ⟨C,fun u => s (e.symm u),fun u => w (e.symm u),fun u =>
      ⟨hs _,(hslt _).trans_le (by simpa only [Equiv.apply_symm_apply] using (ha (e.symm u)).2)⟩,?_,?_,?_,?_,?_,?_⟩
    · intro u b
      simp only [w,c,idx,Equiv.apply_symm_apply]
    · intro u b
      let j := f.symm (e.symm u,b)
      have hkey : key j = e.symm u := congrArg Prod.fst (f.apply_symm_apply (e.symm u,b))
      have hside : side j = b := congrArg Prod.snd (f.apply_symm_apply (e.symm u,b))
      have hi : idx (key j) = ⟨x,u⟩ := by rw [hkey]; simp only [idx,Equiv.apply_symm_apply]
      have hh := hMove j
      change C.disc.core (w (key j) (side j)) =
        ((R (side j)).torus (idx (key j))).torusMap (torusChordMap 0) at hh
      rwa [hi,hkey,hside] at hh
    · intro q hq
      apply hFrame
      intro j
      have h := hq (e (key j)) (side j)
      simpa only [Equiv.symm_apply_apply,rad,w',show ∀ a : ℝ, 2*(a/8) = a/4 by intro a; ring] using h
    · intro p hp v
      apply hFrame
      intro j
      exact le_of_not_gt (fun h => hret _ p.1 p.2 hp (parentBall j (mem_ball_iff_norm.mpr h)))
    · intro q hq
      apply hFrame
      intro j
      exact le_of_not_gt (fun h => (not_lt_of_ge hq) (mem_ball_zero_iff.mp
        (hsub _ (parentBall j (mem_ball_iff_norm.mpr h)))))
    · refine HasControlDiameter.mono ?_ hDiam
      intro m hm
      rcases hRange hm with hOld | hMoved
      · exact hRoom (Or.inl (Or.inl hOld))
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hMoved
        exact hj.1
  choose C s w hs hparam hMove hFix hRet hCollar hDiam using move
  have hlf : LocallyFinite (fun x => range (C x).disc.framing) := by
    refine swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r G.lf ?_ hDiam
    intro x
    let q : StandardHandle := (⟨torusBaseE0,mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩)
    have he := hCollar x q (show G.r_col x ≤ ‖torusBaseE0‖ from (G.hr_col x).2.le.trans_eq norm_torusBaseE0.symm)
    exact ⟨_,⟨q,rfl⟩,⟨q,he.symm⟩⟩
  exact ⟨C,fun p => s p.1 p.2,fun p => w p.1 p.2,fun p => hs p.1 p.2,
    fun p => ⟨hparam p.1 p.2 true,hparam p.1 p.2 false⟩,fun p => hMove p.1 p.2,
    hFix,fun p => hRet _ p rfl,hCollar,hDiam,hlf⟩

#print axioms cdxAstraV3B_two_flank_selected_pole_transfers
end Poincare4DModern.Core
