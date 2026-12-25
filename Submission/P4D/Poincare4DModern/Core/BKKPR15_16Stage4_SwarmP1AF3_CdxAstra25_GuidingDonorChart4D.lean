import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PushdownDonorPath4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ThirdSheetClear4D
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ExactBasePath4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A smooth four-dimensional guiding chart from a physical crossing
to its transverse donor, clear of every third generic sheet. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1} {ρ_B : Qv.Q.S.κ → ℝ}


omit [SecondCountableTopology M] in
private theorem chart_of_guide_path
    {a b : M} (hab : a ≠ b) (γ : Path a b)
    {U O Z : Set M} (hU : IsOpen U) (hUO : Disjoint U O) (hγ : Set.range γ ⊆ U)
    (hZ : IsClosed Z) (htr : IsSmooth2DTrace Z) (ha : a ∉ Z) (hb : b ∉ Z) :
    ∃ (C : SmoothChart4D M O) (w : ℝ), 0 < w ∧
      Metric.thickening w C.imgBall ⊆ U \ Z ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        WithLp.toLp 2 ![t,(0:ℝ),0,0] ∈ Metric.closedBall C.center C.radius) ∧
      C.e.symm (WithLp.toLp 2 ![(0:ℝ),0,0,0]) = a ∧
      C.e.symm (WithLp.toLp 2 ![(1:ℝ),0,0,0]) = b := by
  obtain ⟨f,hf,h0,h1,hsub,hi,him⟩ :=
    exists_smooth_embedded_arc_avoiding_2d_trace_4d hU hZ htr hab ha hb γ (fun t => hγ ⟨t,rfl⟩)
  obtain ⟨C,hC,hax⟩ := exists_smoothChart4D_along_embedded_arc (hU.sdiff hZ)
    (hUO.mono_left Set.sdiff_subset) (a := -(1/32:ℝ)) (b := (33/32:ℝ)) (by norm_num)
    (hf.mono (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩))
    hsub hi (fun t ht => him t ⟨ht.1.le,ht.2.le⟩)
    (a₀ := -(1/64:ℝ)) (b₀ := (65/64:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨w,hw,hw'⟩ := C.isCompact_imgBall.exists_thickening_subset_open (hU.sdiff hZ) hC
  exact ⟨C,w,hw,hw',fun t ht => (hax t ⟨by linarith [ht.1],by linarith [ht.2]⟩).1,
    (hax 0 (by constructor <;> norm_num)).2.trans h0,
    (hax 1 (by constructor <;> norm_num)).2.trans h1⟩

open private partner_stage_clear_room core_join_stage1 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PushdownDonorPath4D

private theorem exact_route (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) (z : ClosedD2)
    (hr : ∀ i, (S1.δ (cdxAstra25_partnerBase Sel p)).1 i ≤ ‖z.1 - (S1.C (cdxAstra25_partnerBase Sel p)).u i‖)
    (hoff : (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel p)).core z ≠ Qv.Q.q (cdxAstra25_partnerBase Sel p)) :
    let y := (Sel.partner p.1 p.2).1
    let W := Set.range (G.C y).disc.core ∪ (S1.T y.1).stage.toThickened.thickening
    ∃ γ : Path ((G.C p.1).disc.core p.2.1) ((Qv.Q.S.whitney y.1).core z), Set.range γ ⊆ W ∧
      ∃ d > (0:ℝ), Disjoint (Metric.thickening d (Set.range γ))
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, Set.range (sep.M_A1 m).disc.core ∪
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  intro y W
  let N := ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  have hns (m) := extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)
  have htor (m) := (sep.hM1_clear_stage1Tor m y.1 (s2bParBranchTorusIdx y).2.1).mono_right
    ((hns m).trans subset_union_right)
  obtain ⟨a,b,ha0,hab,hac,_,hacore,hbs,hbi,hb1⟩ := cdxAstra25_pushdown_path_to_stage1_core Plan p
  have haN (s : unitInterval) : a s ∉ N := by
    intro h
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    exact disjoint_left.mp hacore ⟨s,rfl⟩ (Or.inr (mem_iUnion.mpr ⟨m,Or.inr (hns m hm)⟩))
  have h₁ : JoinedIn (W \ N) ((G.C p.1).disc.core p.2.1) (b 0) :=
    ⟨⟨a,ha0,hab⟩,fun s => ⟨Or.inl (hac ⟨s,rfl⟩),haN s⟩⟩
  have h₂ : JoinedIn (W \ N) (b 0) (b 1) := by
    refine ⟨⟨b,rfl,rfl⟩,fun s => ⟨Or.inr (hbs ⟨s,rfl⟩),?_⟩⟩
    by_cases h : 0 < s.val
    · obtain ⟨_,⟨⟨q,v⟩,⟨hq,_⟩,rfl⟩,hb⟩ := hbi s h
      have hq' : q ∈ torusPunctured2D :=
        (show (1/16:ℝ) < ‖q.1.1 - torusBaseE0‖^2 + ‖q.2.1 - torusBaseE0‖^2 from hq).le
      intro hn
      obtain ⟨m,hm⟩ := mem_iUnion.mp hn
      exact disjoint_left.mp (htor m) ⟨_,⟨(q,v),⟨hq',trivial⟩,rfl⟩,hb⟩ hm
    · have he : s = 0 := Subtype.ext ((le_of_not_gt h).antisymm s.2.1)
      change b s ∉ N
      rw [he,← hab]; exact haN 1
  have hj := cdxAstra25_torus_core_join_exact_clear S1 y.1 (s2bParBranchTorusIdx y).2.1 hb1 z hr hoff htor
  have h₃ : JoinedIn (W \ N) (b 1) ((Qv.Q.S.whitney y.1).core z) := hj.mono (fun _ h =>
    ⟨Or.inr (core_join_stage1 y.1 _ h.1),h.2⟩)
  obtain ⟨γ,hγ⟩ := (h₁.trans h₂).trans h₃
  obtain ⟨d,hd,hroom⟩ := partner_stage_clear_room (G := G) y
  have hOld := hroom.mono_left (Metric.self_subset_thickening hd W)
  let O := stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, Set.range (sep.M_A1 m).disc.core ∪
    SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  have hcl : IsClosed O := Qv.Q.S.isClosed_obstacleW.union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hmiss : Set.range γ ⊆ Oᶜ := by
    rintro _ ⟨t,rfl⟩ h
    have hOld' := disjoint_left.mp hOld (hγ t).1
    rcases h with h | h
    · exact hOld' (Or.inl h)
    obtain ⟨m,hA | hE⟩ := mem_iUnion.mp h
    · exact hOld' (Or.inr (mem_iUnion.mpr ⟨m,Or.inl hA⟩))
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hE
    rcases hE with hN | ⟨u,_,he⟩
    · exact (hγ t).2 (mem_iUnion.mpr ⟨m,hN⟩)
    · exact hOld' (Or.inr (mem_iUnion.mpr ⟨m,Or.inr ⟨u,he⟩⟩))
  obtain ⟨v,hv,hv'⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hcl.isOpen_compl hmiss
  exact ⟨γ,fun _ ⟨s,hs⟩ => hs ▸ (hγ s).1,v,hv,disjoint_left.mpr fun _ h => hv' h⟩

/-- Allocate transverse donors together with smooth guiding charts. Each axis
starts at its actual crossing and ends at a transverse retained-sheet pole.
The entire chart has positive clearance from third cap cores, the protected
Stage-3 sheets, the old meridian cores, and all exact necks and slabs. The chart can be kept
in any prescribed positive metric neighborhood of the cap-and-base path. -/
theorem cdxAstra25_transverse_donor_guiding_charts
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1) (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (α ρ : S2BPuncIdx Sel → ℝ) (ha : ∀ p, |α p| ≤ 1/16)
      (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
        false (α p) (ρ p) (ha p) (hw p) (hw' p)),
      (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p/8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      ∀ p, let y := (Sel.partner p.1 p.2).1
        let e := (T p).torusMap (torusChordMap 0)
        let a := (G.C p.1).disc.core p.2.1
        let O := stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
        ∃ (z : ClosedD2) (γ : Path a e),
          (Qv.Q.S.whitney y.1).core z = e ∧
          (∀ i, (S1.δ y.1).1 i < ‖z.1 - (S1.C y.1).u i‖) ∧
          IsManifoldTransverseAt 4 (fun q : Euc 2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney y.1)) 0 z.1 ∧
          Set.range γ ⊆ Set.range (G.C y).disc.core ∪ (S1.T y.1).stage.toThickened.thickening ∧
          ∀ δ > (0:ℝ), ∃ (C : SmoothChart4D M O) (w : ℝ), 0 < w ∧
            Metric.thickening w C.imgBall ⊆
              Metric.thickening δ (Set.range γ) \ (O ∪ cdxAstra25_thirdCores G Sel p) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              WithLp.toLp 2 ![t,(0:ℝ),0,0] ∈ Metric.closedBall C.center C.radius) ∧
            C.e.symm (WithLp.toLp 2 ![(0:ℝ),0,0,0]) = a ∧
            C.e.symm (WithLp.toLp 2 ![(1:ℝ),0,0,0]) = e := by
  obtain ⟨α,ρ,ha,hw,hw',T,hnum,hpair,hlf,hHits,_,hDual,hfresh⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨α,ρ,ha,hw,hw',T,hnum,hpair,hlf,?_⟩
  intro p y e a O
  obtain ⟨z,_,hz,hr,_,htr⟩ := hHits p
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc 2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney y.1).core z ≠ Qv.Q.q y.1 := by
    intro he
    apply disjoint_left.mp (hDual p y.1) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv y.1 (sep.M_B1 y.1) (sep.validMB1.hCollar y.1)
      (cdxAstra25_private_point_mem_exact Qv y.1)
  have hpath := exact_route Plan p z (fun j => (hr j).le) hoff
  change ∃ γ : Path a ((Qv.Q.S.whitney y.1).core z), _ at hpath
  change (Qv.Q.S.whitney y.1).core z = e at hz
  rw [hz] at hpath
  obtain ⟨γ,hγ,d,hd,hdO⟩ := hpath
  refine ⟨z,γ,hz,hr,htr,hγ,?_⟩
  intro δ hδ
  let U := Metric.thickening (min δ d) (Set.range γ)
  have hUd : U ⊆ Metric.thickening d (Set.range γ) := Metric.thickening_mono (min_le_right ..) _
  have hUδ : U ⊆ Metric.thickening δ (Set.range γ) := Metric.thickening_mono (min_le_left ..) _
  have hUO : Disjoint U O := hdO.mono_left hUd
  let v : StandardHandle := (z,⟨0,mem_closedBall_self zero_le_one⟩)
  have hret : e ∈ S1.B.swarmRetainedBase S1.ρ y.1 :=
    ⟨_,⟨v,fun i => (hr i).le,rfl⟩,(S1.B.swarmF_core_eq S1.ρ y.1 z).trans hz⟩
  have hendpoint := cdxAstra25_retained_donor_avoids_caps G (T p) hret (hfresh p)
  obtain ⟨hcl,htrace,hsource⟩ := cdxAstra25_thirdCores_geometry G Sel p
  have hne : a ≠ e := fun eq => hendpoint p.1 ⟨p.2.1,eq⟩
  have hthird : e ∉ cdxAstra25_thirdCores G Sel p := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hendpoint i.1 hi
  obtain ⟨C,w,hwpos,hball,hline,h0,h1⟩ :=
    chart_of_guide_path hne γ (U := U) Metric.isOpen_thickening hUO
      (Metric.self_subset_thickening (lt_min hδ hd) _) hcl htrace hsource hthird
  refine ⟨C,w,hwpos,?_,hline,h0,h1⟩
  intro q hq
  obtain ⟨hU,hZ⟩ := hball hq
  exact ⟨hUδ hU,fun h => h.elim (disjoint_left.mp hUO hU) hZ⟩

#print axioms cdxAstra25_transverse_donor_guiding_charts
end Poincare4DModern.Core
