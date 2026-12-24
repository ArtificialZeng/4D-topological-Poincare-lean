import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z2_ActualWallAndDonorFramedDisks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_14_FullDockGermExpansion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Expand a small donor germ beyond the assigned receiving face, within a region
that avoids Stage 3 and both prepared attaching walls. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}



/-- The assigned chord chart is injective and has invertible derivative throughout
the fixed ball of radius 3/4, including the filled puncture. -/
theorem cdxAstraV3B_assigned_donor_chord_regular
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let F := (D.torus p).torusMap ∘ torusChordMap
    let V := ball (0:Euc4) (3/4)
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V ∧
      (∀ z ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧ InjOn F V := by
  intro F V
  let T := D.torus p
  have hcoords (z : Euc4) (hz : z ∈ V) :
      ‖(euc4ToEuc2Prod z).1‖ < 3/4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3/4 :=
    ⟨(norm_fst_euc4ToEuc2Prod_le z).trans_lt (mem_ball_zero_iff.mp hz),
      (norm_snd_euc4ToEuc2Prod_le z).trans_lt (mem_ball_zero_iff.mp hz)⟩
  have hfull (z : Euc4) (hz : z ∈ V) : torusChordMap z ∈ swarmFullThickTorus4D := by
    obtain ⟨hq,hv⟩ := hcoords z hz
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
      (hq.le.trans (by norm_num : (3/4:ℝ) ≤ 1)) (hv.le.trans (by norm_num : (3/4:ℝ) ≤ 1))
  have htc : ContDiffOn ℝ ∞ torusChordMap V :=
    SwarmV5.contDiffOn_torusChordMap.mono fun z hz => (hcoords z hz).1.trans (by norm_num)
  have hCD : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V :=
    T.htor_cd.comp htc.contMDiffOn fun z hz => T.htor_dom_full (hfull z hz)
  have hbij (z : Euc4) (hz : z ∈ V) : Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    let q := torusChordMap z
    have hq := T.htor_open.mem_nhds (T.htor_dom_full (hfull z hz))
    have hc : ContDiffAt ℝ ∞ (chartAt Euc4 (T.torusMap q) ∘ T.torusMap) q :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := 𝓘(ℝ,Euc4)) (x := T.torusMap q)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp q (T.htor_cd.contMDiffAt hq))
    change Bijective (fderiv ℝ ((chartAt Euc4 (T.torusMap q) ∘ T.torusMap) ∘ torusChordMap) z)
    rw [fderiv_comp z (hc.differentiableAt (by simp))
      ((htc.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))]
    exact (T.htor_bij q (T.htor_dom_full (hfull z hz))).comp (swarmNeckGlue_torusChordMap_bijective_fderiv
      ((hcoords z hz).1.trans (by norm_num)) ((hcoords z hz).2.trans (by norm_num)))
  have hinj : InjOn F V := by
    intro z hz w hw h
    have he := T.htor_inj_full (hfull z hz) (hfull w hw) h
    have hdom (t : Euc4) (ht : t ∈ V) : t ∈ chordDomA3 :=
      ⟨(hcoords t ht).1.trans (by norm_num), (hcoords t ht).2.trans (by norm_num)⟩
    exact (chordMap_leftInverse_A3 z (hdom z hz)).symm.trans
      ((congrArg chord4DInvA3 he).trans (chordMap_leftInverse_A3 w (hdom w hw)))
  exact ⟨hCD,hbij,hinj⟩

#print axioms cdxAstraV3B_assigned_donor_chord_regular

/-- The entire coordinate half-ball in an assigned filled donor is clear of both
prepared walls. An ambient diffeomorphism supported there expands its arbitrarily
small central ball exactly onto the fixed ball of radius 3/8. -/
theorem cdxAstraV3B_protected_donor_disk_expansion
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) {ε : ℝ} (hε : 0 < ε) :
    let F := (D.torus p).torusMap ∘ torusChordMap
    let U := F '' ball (0:Euc4) (1/2)
    Disjoint U (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) ∧
      U ⊆ (D.torus p).torusMap '' swarmFullThickTorus4D ∧
      ∃ (a : ℝ) (Φ : SmoothDiffeo4D M), 0 < a ∧ a ≤ 1 ∧ a * (3/8) < ε ∧
        (∀ z ∈ closedBall (0:Euc4) (3/8), Φ (F (a • z)) = F z) ∧
        (∀ y ∉ U, Φ y = y) ∧ MapsTo Φ U U := by
  intro F U
  let T := D.torus p
  let V := ball (0:Euc4) (3/4)
  have hcoords (z : Euc4) (hz : z ∈ V) :
      ‖(euc4ToEuc2Prod z).1‖ < 3/4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3/4 :=
    ⟨(norm_fst_euc4ToEuc2Prod_le z).trans_lt (mem_ball_zero_iff.mp hz),
      (norm_snd_euc4ToEuc2Prod_le z).trans_lt (mem_ball_zero_iff.mp hz)⟩
  have hfull (z : Euc4) (hz : z ∈ V) : torusChordMap z ∈ swarmFullThickTorus4D := by
    obtain ⟨hq,hv⟩ := hcoords z hz
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
      (hq.le.trans (by norm_num : (3/4:ℝ) ≤ 1)) (hv.le.trans (by norm_num : (3/4:ℝ) ≤ 1))
  obtain ⟨hCD,hbij,hinj⟩ := cdxAstraV3B_assigned_donor_chord_regular D p
  have hV : closedBall (0:Euc4) (1/2) ⊆ V := closedBall_subset_ball (by norm_num)
  have hu : U ⊆ T.torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hfull z (hV (ball_subset_closedBall hz)),rfl⟩
  refine ⟨(T.disjoint_obstacle.mono_left hu).union_right ?_,hu,
    cdxSolV3B_expand_regular_dock isOpen_ball hCD hbij hinj (by norm_num) (by norm_num) hε hV⟩
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ hwall
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hq : ‖q‖ < 1/2 := (norm_fst_euc4ToEuc2Prod_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hv : ‖v‖ < 1/2 := (norm_snd_euc4ToEuc2Prod_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have coord (y : Euc2) (i : Fin 2) : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  let θ (i : Fin 2) : BoundaryS1 := ⟨chordS1 (q i),mem_sphere_zero_iff_norm.mpr
    (norm_chordS1 ((coord q i).trans (hq.le.trans (by norm_num))))⟩
  have hv' (i : Fin 2) : |v i| < 5/4 := (coord v i).trans_lt (hv.trans (by norm_num))
  change T.torusMap (torusThickMap (θ 0).1 (θ 1).1 v) ∈ _ at hwall
  rw [T.torusMap_eq] at hwall
  have hs := (s24c_v0AllCapBdy_eq_union Qv).le hwall
  have hw := r2bVWall_lt_neg_705 (v 1)
  have hv0 := abs_lt.mp ((coord v 0).trans_lt hv)
  rcases hs with h | h
  · obtain ⟨_,_,_,he⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner _ false
      (D.num.offset_pos p) (D.num.offset_le p) (D.num.width_pos p) (D.num.width_le p)
      (θ 0) (θ 1) (hv' 0) (hv' 1)).mp h
    linarith
  · obtain ⟨_,_,_,he⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner _ false
      (D.num.offset_pos p) (D.num.offset_le p) (D.num.width_pos p) (D.num.width_le p)
      (θ 0) (θ 1) (hv' 0) (hv' 1)).mp h
    linarith

#print axioms cdxAstraV3B_protected_donor_disk_expansion
end Poincare4DModern.Core
