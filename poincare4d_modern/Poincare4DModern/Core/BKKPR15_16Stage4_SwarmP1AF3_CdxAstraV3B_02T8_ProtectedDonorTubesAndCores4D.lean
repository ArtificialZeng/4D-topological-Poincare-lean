import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T7_ActualSelectedWallStretch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_15_FullWallSegmentStaticRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z3_ProtectedDonorDiskExpansion4D

/-! Closed obstacle protecting both donor patches and every original branch core. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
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


private theorem donor_tube
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let T := D.torus p
    let U := (T.torusMap ∘ torusChordMap) '' closedBall (0:Euc4) (2/3)
    IsCompact U ∧ U ⊆ T.torusMap '' swarmFullThickTorus4D ∧ Disjoint U (v0AllCapBdy Qv) := by
  intro T U
  let F := T.torusMap ∘ torusChordMap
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
  have htc : ContDiffOn ℝ ∞ torusChordMap V :=
    SwarmV5.contDiffOn_torusChordMap.mono fun z hz => (hcoords z hz).1.trans (by norm_num)
  have hCD : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V :=
    T.htor_cd.comp htc.contMDiffOn fun z hz => T.htor_dom_full (hfull z hz)

  have hV : closedBall (0:Euc4) (2/3) ⊆ V := closedBall_subset_ball (by norm_num)
  refine ⟨(isCompact_closedBall (0:Euc4) (2/3)).image_of_continuousOn (hCD.continuousOn.mono hV),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hfull z (hV hz),rfl⟩
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ hwall
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hq : ‖q‖ ≤ 2/3 := (norm_fst_euc4ToEuc2Prod_le z).trans (mem_closedBall_zero_iff.mp hz)
  have hv : ‖v‖ ≤ 2/3 := (norm_snd_euc4ToEuc2Prod_le z).trans (mem_closedBall_zero_iff.mp hz)
  have coord (y : Euc2) (i : Fin 2) : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  let θ (i : Fin 2) : BoundaryS1 := ⟨chordS1 (q i),mem_sphere_zero_iff_norm.mpr
    (norm_chordS1 ((coord q i).trans (hq.trans (by norm_num))))⟩
  have hv' (i : Fin 2) : |v i| < 5/4 := (coord v i).trans_lt (hv.trans_lt (by norm_num))
  change T.torusMap (torusThickMap (θ 0).1 (θ 1).1 v) ∈ _ at hwall
  rw [T.torusMap_eq] at hwall
  have hs := (s24c_v0AllCapBdy_eq_union Qv).le hwall
  have hw := r2bVWall_lt_neg_705 (v 1)
  have hv0 := abs_le.mp ((coord v 0).trans hv)
  rcases hs with h | h
  · obtain ⟨_,_,_,he⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner _ false
      (D.num.offset_pos p) (D.num.offset_le p) (D.num.width_pos p) (D.num.width_le p)
      (θ 0) (θ 1) (hv' 0) (hv' 1)).mp h
    linarith
  · obtain ⟨_,_,_,he⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner _ false
      (D.num.offset_pos p) (D.num.offset_le p) (D.num.width_pos p) (D.num.width_le p)
      (θ 0) (θ 1) (hv' 0) (hv' 1)).mp h
    linarith


/-- The closed union contains every original branch core and the full radius-2/3
coordinate ball in every assigned donor of both banks. It can be passed as
the extra fixed set for the wall stretch. -/
theorem cdxAstraV3B_protected_donor_tubes_and_cores
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (R : Bool → CdxAstraV3BDonorFamily Sel) :
    let U (b : Bool) (p : S2BPuncIdx Sel) := (((R b).torus p).torusMap ∘ torusChordMap) ''
      closedBall (0:Euc4) (2/3)
    let E := (⋃ x, range (G.C x).disc.core) ∪ ⋃ b, ⋃ p, U b p
    IsClosed E ∧ Disjoint E (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1) := by
  intro U E
  have hT b p := donor_tube hCorner (R b) p
  have hU b : IsClosed (⋃ p, U b p) := ((R b).properties.2.1.subset
    (fun p => (hT b p).2.1)).isClosed_iUnion fun p => (hT b p).1.isClosed
  refine ⟨cdxSolV3B_original_generic_coreUnion_closed.union (isClosed_iUnion_of_finite hU),?_⟩
  apply disjoint_left.mpr
  intro y hy hWall
  obtain h | h := hy
  · exact cdxSolV3B_actual_fullWall_off_generic_cores (G := G) hWall.1
      (fun m hm => hWall.2 (Or.inl (mem_iUnion.mpr ⟨m,hm⟩))) h
  · obtain ⟨b,p,hp⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hT b p).2.2 hp (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy hWall.1)

#print axioms cdxAstraV3B_protected_donor_tubes_and_cores
end Poincare4DModern.Core
