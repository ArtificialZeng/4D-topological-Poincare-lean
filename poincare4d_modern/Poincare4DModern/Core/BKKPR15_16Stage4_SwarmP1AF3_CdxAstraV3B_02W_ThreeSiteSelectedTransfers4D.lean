import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02W0_ClearCenterTarget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01A_ActualSelectionWallGuard4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02R_SimultaneousGuidedTransfers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S_ActualDonorPolePaths4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_02_TwoFlankMultiBranchV3B4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A1_DisjointBallsAndBands4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

/-! Move each selected center and two flanks on the same cap. -/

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

private def site (u : Euc2) (s : ℝ) : Option Bool → Euc2
  | none => u
  | some true => u + s • (WithLp.toLp 2 ![0,1] : Euc2)
  | some false => u - s • (WithLp.toLp 2 ![0,1] : Euc2)

/-- Each selected center leaves all original cap cores and all Stage-1 bodies,
while its two adjacent flank parameters reach their prescribed donor poles.
The normal fibers at the retained partners are fixed. -/
theorem cdxAstraV3B_three_site_selected_pole_transfers
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p) :
    ∃ (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2),
      (∀ p, 0 < s p ∧ s p < cut p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ∉ ⋃ i, range (G.C i).disc.core) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ∉
        (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ v6StepDKbB Qv) ∧
      Injective (fun p : S2BPuncIdx Sel => (C p.1).disc.core p.2.1) ∧
      (∀ p b, (C p.1).disc.core (w p (some b)) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ x (q : StandardHandle),
        (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 ≠
        (C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2 := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let fixedWalls := (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ v6StepDKbB Qv
  have wallsClosed : IsClosed fixedWalls :=
    ((extra05E_stage1_thickening_lf S1).isClosed_iUnion (fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union (bdyV2_v6StepDKbB_isClosed Qv)
  obtain ⟨guard,hGuard,hHitGuard,_,hGuardDisj,_⟩ :=
    cdxAstraV3B_disjoint_selected_crossing_rooms Sel cut cut hcut hcut
      (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  have move (x : I) : ∃ (C : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : Sel.P x → ℝ) (w : Sel.P x → Option Bool → ClosedD2),
      (∀ u, 0 < s u ∧ s u < cut ⟨x,u⟩) ∧
      (∀ u b, (w u b).1 = site u.1.1 (s u) b) ∧
      (∀ u, C.disc.core (w u none) ∉ ⋃ i, range (G.C i).disc.core) ∧
      (∀ u, C.disc.core (w u none) ∉ fixedWalls) ∧
      (∀ u, C.disc.core (w u none) ∈ guard ⟨x,u⟩) ∧
      (∀ u b, C.disc.core (w u (some b)) = ((R b).torus ⟨x,u⟩).torusMap (torusChordMap 0)) ∧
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
    let s (i : Fin n) := a i / 2
    have hs i : 0 < s i := half_pos (ha i).1
    have hslt i : s i < a i := half_lt_self (ha i).1
    let c (i : Fin n) := site (e i).1.1 (s i)
    let small (i : Fin n) (b : Option Bool) := closedBall (c i b) (s i/4)
    have layout (i) := swMultiGlue02_canonical_twoFlank_sublayout (e i).1.1 (ha i).1
    have centerSmall i : small i none ⊆ closedBall (e i).1.1 (a i/4) :=
      closedBall_subset_closedBall (by dsimp [s]; linarith [(ha i).1])
    have rad_eq i : s i/4 = a i/8 := by dsimp [s]; ring
    have hroom (i b) : small i b ⊆ ball (e i).1.1 (a i) := by
      obtain ⟨h₀,hp,hm,_⟩ := layout i
      cases b with
      | none => exact (centerSmall i).trans h₀
      | some b =>
        cases b
        · simpa only [small,c,site,s,show ∀ t : ℝ, t/2/4 = t/8 by intro t; ring] using hm
        · simpa only [small,c,site,s,show ∀ t : ℝ, t/2/4 = t/8 by intro t; ring] using hp
    have localSep (i) : Pairwise fun b d => Disjoint (small i b) (small i d) := by
      intro b d h
      obtain ⟨_,_,_,h₀p,h₀m,hpm⟩ := layout i
      cases b with
      | none =>
        cases d with
        | none => exact (h rfl).elim
        | some d =>
          apply Disjoint.mono_left (centerSmall i)
          cases d
          · simpa only [small,rad_eq,c,site,s] using h₀m
          · simpa only [small,rad_eq,c,site,s] using h₀p
      | some b =>
        cases d with
        | none =>
          apply Disjoint.symm
          apply Disjoint.mono_left (centerSmall i)
          cases b
          · simpa only [small,rad_eq,c,site,s] using h₀m
          · simpa only [small,rad_eq,c,site,s] using h₀p
        | some d =>
          cases b <;> cases d
          · exact (h rfl).elim
          · simpa only [small,rad_eq,c,site,s] using hpm.symm
          · simpa only [small,rad_eq,c,site,s] using hpm
          · exact (h rfl).elim
    have innerRoom (i b) : small i b ⊆ OpenD2 :=
      (hroom i b).trans (ball_subset_closedBall.trans ((closedBall_subset_closedBall
        (show a i ≤ 2*a i by linarith [(ha i).1])).trans
        ((hsub i).trans (ball_subset_ball (G.hr_col x).2.le))))
    have inner (i b) : c i b ∈ OpenD2 :=
      innerRoom i b (mem_closedBall_self (div_nonneg (hs i).le (by norm_num)))
    let w (i b) : ClosedD2 := ⟨c i b,ball_subset_closedBall (inner i b)⟩
    let f := (Fintype.equivFin (Fin n × Option Bool)).symm
    let key j := (f j).1
    let side j := (f j).2
    let w' j := w (key j) (side j)
    let rad j := s (key j)/8
    have disk (j) : ball (w' j).1 (2*rad j) ⊆ closedBall (c (key j) (side j)) (s (key j)/4) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [rad]; linarith))
    have parentBall (j) : ball (w' j).1 (2*rad j) ⊆ closedBall (e (key j)).1.1 (2*a (key j)) :=
      (disk j).trans ((hroom _ _).trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [(ha (key j)).1]))))
    have sepDisks : Pairwise fun j l => Disjoint (ball (w' j).1 (2*rad j)) (ball (w' l).1 (2*rad l)) := by
      intro j l hne
      by_cases h : key j = key l
      · have hsides : side j ≠ side l := fun h' => hne (f.injective (Prod.ext h h'))
        apply Disjoint.mono (disk j) (disk l)
        rw [h]
        exact localSep _ hsides
      · exact (hdis h).mono (parentBall j) (parentBall l)
    obtain ⟨N,hN,hRoom,hDiam⟩ := cdxSolUltra_actualDonors_multiPartner_bodyRoom x
      (fun i => e i) key (fun j => R ((side j).getD false))
    let U := N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range bd.map)
    have partnerPath (i b) : JoinedIn U ((G.C x).disc.core (e i).1)
        (((R b).torus (idx i)).torusMap (torusChordMap 0)) :=
      cdxAstraV3B_path_to_assigned_pole_in (R b) (idx i) hN
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,Or.inl hw⟩))))
        (fun _ hw => hRoom (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,Or.inr hw⟩))))
    have oldClear (i) : (G.C x).disc.core (e i).1 ∉ fixedWalls := by
      have hOpen := (Sel.P_lt_rcol x _ (e i).2).trans (G.hr_col x).2
      rintro (hBody | hWall)
      · exact G.open_disj x _ (mem_ball_zero_iff.mpr hOpen) (Or.inl (Or.inl hBody))
      · exact cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) x _ hOpen hWall
    choose m hm hmCore hmPath using fun i => cdxAstraV3B_clear_center_target Sel x (e i)
      P.continuous_r (extra05E_r1BodyRadius η_fill) (((hN.sdiff hClosed).sdiff wallsClosed).inter (hGuard (idx i)))
      ⟨⟨(partnerPath i false).source_mem, oldClear i⟩,hHitGuard (idx i)⟩
    let target (i : Fin n) : Option Bool → M
      | none => m i
      | some b => ((R b).torus (idx i)).torusMap (torusChordMap 0)
    let room (i : Fin n) : Option Bool → Set M
      | none => (U \ fixedWalls) ∩ guard (idx i)
      | some _ => U
    have roomOpen (i b) : IsOpen (room i b) := by
      cases b
      · exact ((hN.sdiff hClosed).sdiff wallsClosed).inter (hGuard (idx i))
      · exact hN.sdiff hClosed
    have roomSub (i b) : room i b ⊆ U := by
      cases b
      · exact inter_subset_left.trans sdiff_subset
      · exact Subset.rfl
    have paths (i b) : JoinedIn (room i b) ((G.C x).disc.core (w i b)) (target i b) := by
      cases b with
      | none => exact hmPath i
      | some b =>
        exact (openCorePathIn (G.C x) (a := w i (some b)) (inner i (some b)) (w := (e i).1)
          (mem_ball_zero_iff.mpr ((Sel.P_lt_rcol x _ (e i).2).trans (G.hr_col x).2))
          ((G.C x).disc.range_core_subset.trans (fun _ h => hRoom (Or.inl (Or.inl h))))).trans
          (partnerPath i b)
    obtain ⟨C,hMove,_,hFrame,hRange⟩ := cdxAstraV3B_guided_transfers_in_source_disks (G.C x) w' rad
      (fun j => div_pos (hs (key j)) (by norm_num))
      (fun j => (disk j).trans (innerRoom _ _)) sepDisks
      (fun j => room (key j) (side j)) (fun j => target (key j) (side j)) (fun j => roomOpen (key j) (side j))
      (fun j => disjoint_left.mpr fun _ hv => (roomSub (key j) (side j) hv).2)
      (fun j => paths (key j) (side j))
    have index_eq (u : Sel.P x) : idx (e.symm u) = ⟨x,u⟩ := by
      simp only [idx,Equiv.apply_symm_apply]
    have moved (i b) : C.disc.core (w i b) = target i b := by
      let j := f.symm (i,b)
      have hkey : key j = i := congrArg Prod.fst (f.apply_symm_apply (i,b))
      have hside : side j = b := congrArg Prod.snd (f.apply_symm_apply (i,b))
      have hh := hMove j
      change C.disc.core (w (key j) (side j)) = target (key j) (side j) at hh
      rwa [hkey,hside] at hh
    refine ⟨C,fun u => s (e.symm u),fun u => w (e.symm u),fun u =>
      ⟨hs _,(hslt _).trans_le (by simpa only [Equiv.apply_symm_apply] using (ha (e.symm u)).2)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro u b
      simp only [w,c,Equiv.apply_symm_apply]
    · intro u
      rw [moved]
      exact hmCore _
    · intro u
      rw [moved]
      exact (hm _).1.2
    · intro u
      rw [moved]
      exact index_eq u ▸ (hm (e.symm u)).2
    · intro u b
      rw [moved]
      change ((R b).torus (idx (e.symm u))).torusMap _ = _
      rw [index_eq]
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
        exact (roomSub (key j) (side j) hj).1
  choose C s w hs hparam hCore hWalls hGuardMem hMove hFix hRet hCollar hDiam using move
  have hlf : LocallyFinite (fun x => range (C x).disc.framing) := by
    refine swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r G.lf ?_ hDiam
    intro x
    let q : StandardHandle := (⟨torusBaseE0,mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩)
    have he := hCollar x q (show G.r_col x ≤ ‖torusBaseE0‖ from (G.hr_col x).2.le.trans_eq norm_torusBaseE0.symm)
    exact ⟨_,⟨q,rfl⟩,⟨q,he.symm⟩⟩
  have center (p : S2BPuncIdx Sel) : w p.1 p.2 none = p.2.1 := Subtype.ext (hparam p.1 p.2 none)
  refine ⟨C,fun p => s p.1 p.2,fun p => w p.1 p.2,fun p => hs p.1 p.2,
    fun p => ⟨center p,hparam p.1 p.2 (some true),hparam p.1 p.2 (some false)⟩,
    fun p => center p ▸ hCore p.1 p.2,fun p => center p ▸ hWalls p.1 p.2,
    ?_,fun p => hMove p.1 p.2,hFix,fun p => hRet _ p rfl,hCollar,hDiam,hlf,?_⟩
  · intro p q he
    by_contra hpq
    have hp : (C p.1).disc.core p.2.1 ∈ guard p := center p ▸ hGuardMem p.1 p.2
    have hq : (C q.1).disc.core q.2.1 ∈ guard q := center q ▸ hGuardMem q.1 q.2
    change (C p.1).disc.core p.2.1 = (C q.1).disc.core q.2.1 at he
    exact disjoint_left.mp (hGuardDisj hpq) hp (he.symm ▸ hq)
  intro p he
  let y := Sel.partner p.1 p.2
  have hk : (C y.1).disc.core y.2 = (G.C y.1).disc.core y.2 :=
    hRet y.1 p rfl ⟨0,mem_closedBall_self zero_le_one⟩
  apply hCore p.1 p.2
  rw [center p, he, hk]
  exact mem_iUnion.mpr ⟨y.1, y.2, rfl⟩

#print axioms cdxAstraV3B_three_site_selected_pole_transfers
end Poincare4DModern.Core
