import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18RelativeCapArcPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual distinct-sheet push-down on the selected parallel family,
rather than a cap perturbation inside the former framing range. The
moving cap is pushed past the target's attaching circle, retaining the
original moving boundary, all other parallel core intersections, and
the exact main-cap clearance. The result is intentionally an
intermediate cap, not a legal Stage-2 resolved branch. -/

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
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  (Sel : Extra05EPunctureSelection G)

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

private theorem cdxUltra25B_parallelBdy_sub_stage
    (y : I) :
    Set.range (s2bParBdry y).map ⊆ (S1.T y.1).stage.toThickened.thickening := by
  rcases y with ⟨k,⟨j|j,h⟩⟩
  · exact (S1.T k).stage.toThickened.basisA_subset j
  · exact (S1.T k).stage.toThickened.basisB_subset j

private theorem cdxUltra25B_parallelBdy_disjoint (x y : I) (hxy : x ≠ y) :
    Disjoint (Set.range (s2bParBdry x).map) (Set.range (s2bParBdry y).map) := by
  rcases x with ⟨k,i,hi⟩
  rcases y with ⟨l,j,hj⟩
  by_cases hkl : k = l
  · subst l
    have hn : i ≠ j := fun h => hxy (by subst j; rfl)
    have hd := (S1.T k).stage.toThickened.basis_pairwiseDisjoint hn
    cases i <;> cases j <;> exact hd
  · exact (S1.stage1_pw hkl).mono
      (cdxUltra25B_parallelBdy_sub_stage (sep := sep) ⟨k,i,hi⟩)
      (cdxUltra25B_parallelBdy_sub_stage (sep := sep) ⟨l,j,hj⟩)

/-- Generic cap cores avoid every distinct cap's whole attaching
region, including the core boundary of the first cap. -/
theorem cdxUltra25B_genericCore_clear_other_attaching
    (x y : I) (hxy : x ≠ y) :
    Disjoint (Set.range (G.C y).disc.core) (Set.range (s2bParBdry x).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v,rfl⟩ h
  by_cases hv : ‖(v : Euc2)‖ < 1
  · exact G.open_disj y v (mem_ball_zero_iff.mpr hv)
      (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,cdxUltra25B_parallelBdy_sub_stage (sep := sep) x h⟩)))
  · have hv1 : ‖(v : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp v.2) (le_of_not_gt hv)
    let p : attachingRegion := ⟨(v,⟨0,mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr hv1⟩
    exact disjoint_left.mp (cdxUltra25B_parallelBdy_disjoint (sep := sep) x y hxy)
      h ⟨p,((G.C y).disc.agrees_boundary p).symm⟩

/-- For each fixed target there are only finitely many parameters
which meet any distinct generic cap. This uses local finiteness, so
the whole parallel family need not be finite. -/
theorem cdxUltra25B_otherCoreParameters_finite (y : I) :
    {u : ClosedD2 | ∃ z : I, z ≠ y ∧
      (G.C y).disc.core u ∈ Set.range (G.C z).disc.core}.Finite := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let Near := {z : I | (Set.range (G.C z).disc.framing ∩ Set.range (G.C y).disc.framing).Nonempty}
  have hNear := extra05E_lf_finite_inter_compact G.lf (isCompact_range (G.C y).disc.framing.continuous)
  let F (z : I) : Set ClosedD2 := if h : z = y then ∅ else
    Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C y).disc.core p.1 = (G.C z).disc.core p.2}
  have hFin (z : I) : (F z).Finite := by
    unfold F
    split_ifs with h
    · exact Set.finite_empty
    · exact (G.pair_fin y z (Ne.symm h)).image Prod.fst
  refine (hNear.biUnion fun z _ => hFin z).subset ?_
  rintro u ⟨z,hzy,w,he⟩
  have hNearZ : z ∈ Near := ⟨(G.C y).disc.core u,
    (G.C z).disc.range_core_subset ⟨w,he⟩,
    (G.C y).disc.range_core_subset ⟨u,rfl⟩⟩
  apply mem_iUnion₂.mpr
  refine ⟨z,hNearZ,?_⟩
  dsimp [F]
  simp only [hzy, ↓reduceIte]
  exact ⟨(u,w),he.symm,rfl⟩

/-- Actual push-down of one distinct-sheet selected hit (either
A or B). The ambient diffeomorphism fixes the main exact carriers and
every third generic core. The moving cap retains its entire original
framed attaching region. At the marked hit the new image is beyond
the fixed target's unit-disk boundary.

The operation is not constrained to stay in the old framing image.
No assertion is made at this intermediate step about control size,
own Stage-1 body clearance, self-hits, or the transferred body's caps. -/
theorem cdxUltra25B_pushDown_actual_distinct_hit
    (x : I) (u : Sel.P x) (hxy : x ≠ (Sel.partner x u).1) :
    let y := (Sel.partner x u).1
    ∃ (C' : SmoothCap4D (s2bParBdry x)) (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧
      (G.C y).zeroSheetPush u_exit ∉ Set.range (G.C y).disc.core ∧
      Φ ((G.C x).disc.core u.1) = (G.C y).zeroSheetPush u_exit ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C'.disc.framing = Φ '' Set.range (G.C x).disc.framing ∧
      Set.range C'.disc.core = Φ '' Set.range (G.C x).disc.core ∧
      Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ z : I, z ≠ x → z ≠ y →
        Set.range C'.disc.core ∩ Set.range (G.C z).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C z).disc.core) ∧
      ∀ m, Disjoint (Set.range C'.disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  intro y
  let v := (Sel.partner x u).2
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let C := G.C x
  let D := G.C y
  let Other := ⋃ z : {z : I // z ≠ x ∧ z ≠ y}, Set.range (G.C z.1).disc.core
  let Z := ((Kobs ∪ s2bZcore sep y) ∪ Set.range (s2bParBdry x).map) ∪ Other
  let V := Zᶜ
  let N := Kobsᶜ
  have hOtherCl : IsClosed Other := by
    have hLF := G.lf.subset (fun i => (G.C i).disc.range_core_subset)
    exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun z =>
      (isCompact_range (G.C z.1).disc.core.continuous).isClosed
  have hZcoreCl : IsClosed (s2bZcore sep y) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 y.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hZcl : IsClosed Z :=
    (((Qv.Q.S.isClosed_obstacleW.union hZcoreCl).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union hOtherCl)
  have hVK : V ⊆ N := fun m hm hK => hm (Or.inl (Or.inl (Or.inl hK)))
  have hDbase : Disjoint (Set.range D.disc.core) ((Kobs ∪ s2bZcore sep y) ∪
      Set.range (s2bParBdry x).map) :=
    ((D.disc.disjoint_K.mono_left D.disc.range_core_subset).union_right
      (G.core_disj y)).union_right (cdxUltra25B_genericCore_clear_other_attaching (G := G) x y hxy)
  let Bad := {w : Euc2 | w ∈ ClosedD2 ∧ D.zeroSheetPush w ∈ Other}
  have hBadFin : Bad.Finite := by
    apply ((cdxUltra25B_otherCoreParameters_finite (G := G) y).image (fun w : ClosedD2 => w.1)).subset
    rintro w ⟨hw,hm⟩
    let w' : ClosedD2 := ⟨w,hw⟩
    refine ⟨w',?_,rfl⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hm
    exact ⟨z.1,z.2.2,by rwa [← D.zeroSheetPush_eq_core w']⟩
  have hDV (w : Euc2) (hw : w ∈ ClosedD2) (hW : w ∉ Bad) : D.zeroSheetPush w ∈ V := by
    have hCore : D.zeroSheetPush w ∈ Set.range D.disc.core :=
      ⟨⟨w,hw⟩,(D.zeroSheetPush_eq_core ⟨w,hw⟩).symm⟩
    rintro (h | h)
    · exact disjoint_left.mp hDbase hCore h
    · exact hW ⟨hw,h⟩
  have hCN : Set.range C.disc.framing ⊆ N := fun _ hm => disjoint_left.mp C.disc.disjoint_K hm
  have hHit : D.zeroSheetPush v.1 ∈ Set.range C.disc.core := by
    rw [D.zeroSheetPush_eq_core]
    exact ⟨u.1,Sel.partner_hit x u⟩
  have hStartBad : v.1 ∉ Bad := by
    rintro ⟨_,hm⟩
    obtain ⟨z,w,he⟩ := mem_iUnion.mp hm
    rw [D.zeroSheetPush_eq_core] at he
    rcases Sel.partner_unique x u z.1 w he.symm with h | h
    · exact z.2.1 (congrArg Prod.fst h)
    · exact z.2.2 (congrArg Prod.fst h)
  have hSingle (w : Euc2) (hw : w ∈ ClosedD2)
      (he : D.zeroSheetPush v.1 = D.zeroSheetPush w) : w = v.1 := by
    rw [D.zeroSheetPush_eq_core v,D.zeroSheetPush_eq_core (⟨w,hw⟩ : ClosedD2)] at he
    rcases Sel.partner_unique x u y ⟨w,hw⟩ he with h | h
    · exact (hxy (congrArg Prod.fst h).symm).elim
    · exact congrArg (fun p : I × ClosedD2 => p.2.1) h
  have hSelfFin : {w : Euc2 | w ∈ ClosedD2 ∧ ∃ w' ∈ ClosedD2, w' ≠ w ∧
    D.zeroSheetPush w = D.zeroSheetPush w'}.Finite := by
    apply ((G.self_fin y).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset
    rintro w ⟨hw,w',hw',hne,he⟩
    refine ⟨(⟨w,hw⟩,⟨w',hw'⟩),⟨?_,?_⟩,rfl⟩
    · exact fun h => hne (congrArg Subtype.val h).symm
    · rwa [← D.zeroSheetPush_eq_core (⟨w,hw⟩ : ClosedD2),
        ← D.zeroSheetPush_eq_core (⟨w',hw'⟩ : ClosedD2)]
  have hCrossFin : {w : Euc2 | w ∈ ClosedD2 ∧ D.zeroSheetPush w ∈ Set.range C.disc.core}.Finite := by
    apply ((G.pair_fin y x (Ne.symm hxy)).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset
    rintro w ⟨hw,z,he⟩
    exact ⟨(⟨w,hw⟩,z), (D.zeroSheetPush_eq_core ⟨w,hw⟩).symm.trans he.symm,rfl⟩
  let w_end : ClosedD2 := ⟨torusBaseE0,mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩
  have hEndClear (z : I) (hzy : z ≠ y) :
      D.zeroSheetPush w_end.1 ∉ Set.range (G.C z).disc.core := by
    rw [D.zeroSheetPush_eq_core]
    rintro ⟨w,he⟩
    have h := (G.hit_lt_rcol_pair y z (Ne.symm hzy) w_end w he.symm).1
    change ‖torusBaseE0‖ < G.r_col y at h
    rw [norm_torusBaseE0] at h
    exact (not_lt_of_ge (G.hr_col y).2.le) h
  have hEndBad : w_end.1 ∉ Bad := by
    rintro ⟨_,hm⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hm
    exact hEndClear z.1 z.2.2 hz
  obtain ⟨C',Φ,ue,heOut,_,heT,_,hΦZ,_,hColl,hFr,_,hCo,hMove,hInt⟩ :=
    D.exists_pushDown_smoothCap_coreCrossing_avoiding_finite C V Z N hZcl.isOpen_compl
      hVK disjoint_compl_left Bad hBadFin hDV hCN disjoint_compl_left
      (fun _ hm => Or.inl (Or.inr hm))
      v.1 w_end.1
      ((Sel.partner_lt_rcol x u).trans (G.hr_col y).2) norm_torusBaseE0
      hStartBad hEndBad hHit (hEndClear x hxy) hSingle hSelfFin hCrossFin
  have hMove' : Φ (C.disc.core u.1) = D.zeroSheetPush ue := by
    rw [Sel.partner_hit x u,← D.zeroSheetPush_eq_core v]
    exact hMove
  have hInt' : Set.range C'.disc.core ∩ Set.range D.disc.core =
      (Set.range C.disc.core ∩ Set.range D.disc.core) \ {C.disc.core u.1} := by
    rw [hInt,D.zeroSheetPush_eq_core,Sel.partner_hit x u]
  refine ⟨C',Φ,ue,heOut,heT,hMove',hColl,hFr,hCo,hInt',?_,?_⟩
  · intro z hzx hzy
    have hFix (m : M) (hm : m ∈ Set.range (G.C z).disc.core) : Φ m = m :=
      hΦZ m (Or.inr (mem_iUnion.mpr ⟨⟨z,hzx,hzy⟩,hm⟩))
    rw [hCo]
    ext m; constructor
    · rintro ⟨⟨a,ha,he⟩,hm⟩
      have h := Φ.injective (he.trans (hFix m hm).symm)
      exact ⟨h ▸ ha,hm⟩
    · rintro ⟨hm,hz⟩
      exact ⟨⟨m,hm,hFix m hz⟩,hz⟩
  · intro m
    have hFix (z : M) (hz : z ∈ Set.range (sep.M_A1 m).disc.core ∪
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) : Φ z = z :=
      hΦZ z (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m,hz⟩)))))
    rw [hCo,Set.disjoint_left]
    rintro z ⟨a,ha,he⟩ hz
    have h := Φ.injective (he.trans (hFix z hz).symm)
    exact disjoint_left.mp (cdxUltra25B_prop162_mustSeparate_empty (G := G) x m)
      (h ▸ ha) hz

#print axioms cdxUltra25B_genericCore_clear_other_attaching
#print axioms cdxUltra25B_otherCoreParameters_finite
#print axioms cdxUltra25B_pushDown_actual_distinct_hit

end Poincare4DModern.Core
