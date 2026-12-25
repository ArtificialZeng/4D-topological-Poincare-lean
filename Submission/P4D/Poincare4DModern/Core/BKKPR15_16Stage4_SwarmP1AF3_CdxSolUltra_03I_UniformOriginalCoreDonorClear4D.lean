import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledTransfer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Uniform small-offset protection of a closed core obstacle in all corner
charts. Pointwise positive offset bounds need not be uniform on a compact
set; a gap from the balanced radial locus supplies a sufficient uniform
bound. On the original generic family this yields two complete capped
donor banks avoiding all original cores, not just the chosen crossing
marks, when that radial gap holds. It does not produce the moving finger.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private full_clear basis_sub from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

/-- The full donor envelope has radial imbalance at most the offset.
This uses the full closed normal disc and either sign. -/
theorem cdxSolUltra_fullDonor_imbalance_le
    (s : Bool) {a w : ℝ} (ha : 0 < a) (ha200 : a ≤ 1 / 200)
    (hw : 0 < w) (hw8 : w ≤ a / 8) {z : Euc4}
    (hz : z ∈ swarmFullThickTorus4D) :
    |‖euc4FstCLM (swarmParTorusMap s a w z)‖ -
      ‖euc4SndCLM (swarmParTorusMap s a w z)‖| ≤ a := by
  have h := swarmParTorusMap_norm_bounds s ha ha200 hw hw8 hz
  rw [abs_of_pos (sub_pos.mpr h.2.2.2.1)]
  have hs : Real.sin (a + 2 * w) ≤ a + 2 * w := by
    have h₁ : 0 ≤ a + 2 * w := by positivity
    exact (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg h₁))
  linarith [h.2.1]

/-- A compact model chart gives a single positive donor offset below
which both full normal strips avoid a closed physical obstacle that
misses the balanced locus in that chart. -/
theorem cdxSolUltra_fullDonors_below_closed_balanced_gap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale ≤ C.radius)
    {Z : Set M} (hZ : IsClosed Z)
    (hGap : Disjoint (C.scaledEmbed '' {z : Euc4 |
      z ∈ sub24ModelNarrowClosedShellC (1 / 5120) ∧ ‖euc4FstCLM z‖ = ‖euc4SndCLM z‖}) Z) :
    ∃ b : ℝ, 0 < b ∧
      ∀ (s : Bool) (a w : ℝ) (_ha : 0 < a) (_ha200 : a ≤ 1 / 200)
        (_hw : 0 < w) (_hw8 : w ≤ a / 8), a < b →
        Disjoint (C.scaledEmbed '' (swarmParTorusMap s a w '' swarmFullThickTorus4D)) Z := by
  let Shell := sub24ModelNarrowClosedShellC (1 / 5120)
  have hShell : IsCompact Shell := isCompact_sub24ModelNarrowClosedShellC _
  have hShellBall : Shell ⊆ closedBall (0 : Euc4) 4 := by
    intro z hz
    exact ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1))
  let Bad : Set Euc4 := Shell ∩ C.scaledEmbed ⁻¹' Z
  have hBadCl : IsClosed Bad :=
    ((C.scaledEmbed_continuousOn hR).mono hShellBall).preimage_isClosed_of_isClosed hShell.isClosed hZ
  have hBadCpt : IsCompact Bad :=
    hShell.of_isClosed_subset hBadCl inter_subset_left
  let f : Euc4 → ℝ := fun z => |‖euc4FstCLM z‖ - ‖euc4SndCLM z‖|
  have hf : Continuous f := (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm).abs
  have hPos : ∀ z ∈ Bad, 0 < f z := by
    intro z hz
    apply abs_pos.mpr
    intro he
    exact disjoint_left.mp hGap ⟨z,⟨hz.1,sub_eq_zero.mp he⟩,rfl⟩ hz.2
  have hIn (s : Bool) (a w : ℝ) (ha : 0 < a) (ha200 : a ≤ 1 / 200)
      (hw : 0 < w) (hw8 : w ≤ a / 8) {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
      swarmParTorusMap s a w z ∈ Shell :=
    sub24_parTorus_subset_narrowClosedShellC le_rfl s ha ha200 hw hw8 ⟨z,hz,rfl⟩
  by_cases hne : Bad.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hBadCpt.exists_isMinOn hne hf.continuousOn
    refine ⟨f z,hPos z hz,?_⟩
    intro s a w ha ha200 hw hw8 hab
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ hm
    have hb : swarmParTorusMap s a w v ∈ Bad := ⟨hIn s a w ha ha200 hw hw8 hv,hm⟩
    exact not_lt_of_ge ((hmin hb).trans (cdxSolUltra_fullDonor_imbalance_le s ha ha200 hw hw8 hv)) hab
  · refine ⟨1,zero_lt_one,?_⟩
    intro s a w ha ha200 hw hw8 _
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ hm
    exact hne ⟨_,hIn s a w ha ha200 hw hw8 hv,hm⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

theorem cdxSolUltra_cap_selected_donors_off_original_cores
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1)
    (hGap : ∀ l, Disjoint ((Q.Q.cornerChart l).chart.scaledEmbed '' {z : Euc4 |
      z ∈ sub24ModelNarrowClosedShellC (1 / 5120) ∧ ‖euc4FstCLM z‖ = ‖euc4SndCLM z‖})
      (⋃ x, range (G.C x).disc.core)) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D) (⋃ x, range (G.C x).disc.core)) ∧
      (∀ b p s, Disjoint (range (C b p s).disc.framing) (⋃ x, range (G.C x).disc.core)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ForeignDonorClear R C ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => range (C i.1 i.2 false).disc.framing ∪
        range (C i.1 i.2 true).disc.framing) := by
  classical
  let Core : Set M := ⋃ x, range (G.C x).disc.core
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : Euc2) 1)
  have hCoreCl : IsClosed Core :=
    (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
      (fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed)
  have hMarkSub : cdxAstra25_crossingValues Sel ⊆ Core := by
    rintro _ ⟨p,rfl⟩
    exact mem_iUnion.mpr ⟨p.1,_,rfl⟩
  let box (l : Q.Q.S.κ) := (Q.Q.cornerChart l).chart.imgBall
  let O := cdxAstra25_stageUnion S1 ∪ Core
  have hCl : IsClosed O := ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
    (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union hCoreCl
  have hM (l) : Disjoint (range (sep.M_A1 l).disc.core) O ∧ Disjoint (range (sep.M_B1 l).disc.core) O := by
    have hstage (k) : Disjoint (S1.T k).stage.toThickened.thickening
        (range (sep.M_A1 l).disc.core ∪ range (sep.M_B1 l).disc.core) := by
      rw [S1.stage1_thickening_eq]
      exact (sep.hM1_clear_retBase l k).union_left (disjoint_iUnion_left.mpr fun j =>
        (sep.hM1_clear_stage1Tor l k j).mono_right fun _ h => h.imp_right Or.inr)
    have hmark : Disjoint Core (range (sep.M_A1 l).disc.core ∪ range (sep.M_B1 l).disc.core) := by
      apply disjoint_iUnion_left.mpr
      intro x
      apply (G.core_disj x).mono_right
      intro m hm
      exact Or.inr (mem_iUnion.mpr ⟨l,hm.imp_right Or.inr⟩)
    have h := ((disjoint_iUnion_left.mpr hstage).union_left hmark).symm
    exact ⟨h.mono_left subset_union_left,h.mono_left subset_union_right⟩
  obtain ⟨α,hα,build⟩ := swPosGenus_family_reservedDonor_topCaps_clear_all (sep := sep)
    hFull (c := 1/512) (by norm_num) hExtra.hM1_inner_clear_narrow512_global
    hExtra.hMA1_dp_inner hExtra.hMA1_self_transv hCl hM
  choose b hb hmiss using fun l => cdxSolUltra_fullDonors_below_closed_balanced_gap
    (Q.Q.cornerChart l).chart (Q.Q.cornerChart l).scale_four.le hCoreCl (hGap l)
  let c l := min (α l) (b l) / 2
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull clear c
    (fun l => half_pos (lt_min (hα l).1 (hb l)))
  let R (b : Bool) : CdxAstraV3BDonorFamily Sel := if b then E else D
  let J := Bool × S2BPuncIdx Sel
  let l (i : J) := cdxAstra25_partnerBase Sel i.2
  have below (i : J) : (R i.1).num.offset i.2 < min (α (l i)) (b (l i)) := by
    have hc : (R i.1).num.offset i.2 ≤ c (l i) := by
      rcases i with ⟨b,p⟩; cases b
      · exact hD p
      · exact hE p
    exact hc.trans_lt (half_lt_self (lt_min (hα _).1 (hb _)))
  have hBox (i : J) :
      (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ⊆ box (l i) := by
    let D := R i.1
    rintro _ ⟨z,hz,rfl⟩
    rw [(D.torus i.2).torusMap_eq]
    apply (Q.Q.cornerChart (l i)).chart.scaledEmbed_subset_imgBall (Q.Q.cornerChart (l i)).scale_four.le
    exact ⟨_,ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (D.num.offset_bd i.2) (D.num.width_pos i.2) (D.num.width_bd i.2) hz),rfl⟩
  have donorMiss (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) Core := by
    let D := R i.1
    apply (hmiss (l i) false (D.num.offset i.2) (D.num.width i.2) (D.num.offset_pos i.2)
      (D.num.offset_le i.2) (D.num.width_pos i.2) (D.num.width_le i.2)
      ((below i).trans_le (min_le_right _ _))).mono_left
    rintro _ ⟨z,hz,rfl⟩
    rw [(D.torus i.2).torusMap_eq]
    exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have tClear (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) O :=
    (disjoint_iUnion_right.mpr ((R i.1).properties.2.2.1 i.2)).union_right ((donorMiss i).mono_left
        (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  have pw : Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    rintro ⟨s,p⟩ ⟨t,q⟩ hn
    cases s <;> cases t
    · exact D.properties.1 (fun e => hn (congrArg (Prod.mk false) e))
    · exact hDE p q
    · exact (hDE q p).symm
    · exact E.properties.1 (fun e => hn (congrArg (Prod.mk true) e))
  have hLF : LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    intro x
    obtain ⟨U1, hU1, hF1⟩ := D.properties.2.1 x
    obtain ⟨U2, hU2, hF2⟩ := E.properties.2.1 x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ((hF1.image (Prod.mk false)).union (hF2.image (Prod.mk true))).subset ?_⟩
    rintro ⟨b,p⟩ ⟨y,hyT,hy1,hy2⟩
    cases b
    · exact Or.inl ⟨p,⟨y,hyT,hy1⟩,rfl⟩
    · exact Or.inr ⟨p,⟨y,hyT,hy2⟩,rfl⟩
  have allCaps := build l (fun _ => false) (fun i => (R i.1).num.offset i.2)
    (fun i => (R i.1).num.width i.2) (fun _ => 1/2)
    (fun i => (R i.1).num.offset_pos i.2) (fun i => (below i).trans_le (min_le_left ..))
    (fun i => (R i.1).num.width_pos i.2) (fun i => (R i.1).num.width_le i.2)
    (fun i => (R i.1).num.offset_bd i.2) (fun i => (R i.1).num.width_bd i.2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i => (R i.1).torus i.2)
    pw hLF tClear
  choose C good own exterior foreign fin using allCaps
  have hFib (k : Q.Q.S.κ) : {i : J | l i = k}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel k)).subset
      (fun _ h => ⟨Set.mem_univ _,h⟩)
  have hCapLF (s : Bool) : LocallyFinite (fun i : J => range (C i s).disc.framing) :=
    extra05E_lf_of_finite_fiber_and_control (η := extra05_r1CapRadius η)
      P.continuous_r P.proper_r l hFib Q.swarm_corner_balls_lf
      (fun i => ⟨(cdxAstra25_donorBasis (R i.1) i.2 s).map extra05E_baseAttPt,
        ⟨extra05E_baseAttPt.1,(C i s).disc.agrees_boundary extra05E_baseAttPt⟩,
        hBox i (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (basis_sub (R i.1) i.2 s ⟨extra05E_baseAttPt,rfl⟩))⟩)
      (fun i => (good i s).1)
  refine ⟨R,fun b p s => C (b,p) s,hDE,fun b p => donorMiss (b,p),?_,?_,?_,hLF,?_⟩
  · intro b p s
    exact (full_clear (R b) p s _ (tClear (b,p)) (exterior (b,p) s)).mono_right subset_union_right
  · intro b p s
    exact ⟨good (b,p) s,fin (b,p) s,own (b,p) s,
      (full_clear (R b) p s _ (tClear (b,p)) (exterior (b,p) s)).mono_right
        (union_subset_union_right _ hMarkSub)⟩

  · intro i j s hji
    exact full_clear (R i.1) i.2 s _ ((pw hji.symm).mono_left
      (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)) (foreign i s j hji)

  · intro x
    obtain ⟨U1,hU1,hF1⟩ := hCapLF false x
    obtain ⟨U2,hU2,hF2⟩ := hCapLF true x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2,(hF1.union hF2).subset ?_⟩
    rintro i ⟨y,hy|hy,hy1,hy2⟩
    · exact Or.inl ⟨y,hy,hy1⟩
    · exact Or.inr ⟨y,hy,hy2⟩

#print axioms cdxSolUltra_fullDonor_imbalance_le
#print axioms cdxSolUltra_fullDonors_below_closed_balanced_gap
#print axioms cdxSolUltra_cap_selected_donors_off_original_cores
end Poincare4DModern.Core
