import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_63_ExactDualNoBBHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A common closed metric clearance for the exterior annuli after capping all
the donors at the selected crossings. The original cap cores include their rims. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private safeStage safeStage_core from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D
open private donorTubeObstacle_closed from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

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

private abbrev ann (A : Cdx25B2RegularAnnulus M) := A.F '' cdx25B_annulus

def cdxAstra25_cappedExteriorObstacle (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)) : Set M :=
  ((cdxAstraV3B_donorTubeObstacle sep ∪
    (cdxUltra25B_genericCoreUnion G ∪ ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing)) ∪
    ⋃ k, (S1.T k).stage.toThickened.thickening) ∪
    ⋃ b, ⋃ p, (((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D

structure CdxAstra25ExteriorData (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (θ : Bool × S2BPuncIdx Sel → BoundaryS1)
    (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  disjoint : Pairwise (Disjoint on fun i => ann (A i))
  lf : LocallyFinite (fun i => ann (A i))
  clearance : ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.cthickening δ (⋃ i, ann (A i)))
    (cdxAstra25_cappedExteriorObstacle R C)
  faces : ∀ i : Bool × S2BPuncIdx Sel,
    let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let k := idx.1
    ∃ (z : ClosedD2) (t ρ : ℝ),
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,0)) =
        ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
      1/4-1/1024 < t ∧ t < 1/4 ∧ 1 < ρ ∧ ρ < 9/8 ∧
      (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 (u.1,0)) =
        (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4 (t • (θ i).1,ρ • u.1)))) ∧
      (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,ρ • u.1))) ∧
      ann (A i) ⊆ interior (S1.B.N k) ∧
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η)) (ann (A i))

/-- Select tubes after fixing every cap. Finiteness of the crossing set gives
one width against all the obstacles, including the full donor cap framings. -/
theorem cdxAstra25_exterior_annuli_of_capped_donors [Finite (S2BPuncIdx Sel)]
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (H : Sub24ProtStage1HalfwayNeck Q hL S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Q))
    (θ : Bool × S2BPuncIdx Sel → BoundaryS1) :
    ∃ A, CdxAstra25ExteriorData R C θ A := by
  classical
  let tops := ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing
  let O := cdxUltra25B_genericCoreUnion G ∪ tops
  have topClosed : IsClosed tops := (isCompact_iUnion fun b => isCompact_iUnion fun p =>
    isCompact_iUnion fun s => isCompact_range (C b p s).disc.framing.continuous).isClosed
  have hO : IsClosed O := (cdxUltra25B_genericCoreUnion_closed G).union topClosed
  have hRet (k) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) O := by
    apply Disjoint.union_right
    · exact disjoint_iUnion_right.mpr fun x =>
        (safeStage_core (G := G) k x).mono_left subset_union_left
    · have hR : S1.B.swarmRetainedBase S1.ρ k ⊆ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact subset_union_left
      exact disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr fun p =>
        disjoint_iUnion_right.mpr fun s => ((caps b p s).2.2.2).symm.mono_left
          (fun m hm => Or.inl (mem_iUnion.mpr ⟨k,hR hm⟩))
  obtain ⟨A,hpw,hlf,hBodies,hF⟩ :=
    cdxAstraV3B_assigned_disjoint_exterior_tubes R H hw θ hO hRet
  have bodyCompact (b p) : IsCompact
      ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) :=
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R b).torus p).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R b).torus p).htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))
  have hClosed : IsClosed (cdxAstra25_cappedExteriorObstacle R C) :=
    (((donorTubeObstacle_closed (sep := sep)).union hO).union
      ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
        (S1.T k).stage.toThickened.isCompact_thickening.isClosed)).union
      (isCompact_iUnion fun b => isCompact_iUnion (bodyCompact b)).isClosed
  have hAvoid : Disjoint (⋃ i, ann (A i)) (cdxAstra25_cappedExteriorObstacle R C) := by
    refine disjoint_iUnion_left.mpr fun i => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := hF i
    exact h.union_right (disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr (hBodies i b))
  obtain ⟨δ,hδ,hSub⟩ := (isCompact_iUnion fun i => cdx25B_regular_annulus_compact (A i)).exists_cthickening_subset_open
    hClosed.isOpen_compl (subset_compl_iff_disjoint_right.mpr hAvoid)
  refine ⟨A,hpw,hlf,⟨δ,hδ,subset_compl_iff_disjoint_right.mp hSub⟩,fun i => ?_⟩
  obtain ⟨z,t,ρ,hz,h₁,h₂,h₃,h₄,hI,hE,_,hN,hD⟩ := hF i
  exact ⟨z,t,ρ,hz,h₁,h₂,h₃,h₄,hI,hE,hN,hD⟩

#print axioms cdxAstra25_exterior_annuli_of_capped_donors

/-- Choose two capped donor families once. All subsequent assignments of the
incoming directions use these same donor bodies, caps and crossing values. -/
theorem cdxAstra25_capped_donors_with_exterior_annuli
    (Sel : Extra05EPunctureSelection G) [Finite (S2BPuncIdx Sel)]
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1)
    (H : Sub24ProtStage1HalfwayNeck Q hL S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Q)) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
        (cdxAstra25_crossingValues Sel)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧
      CdxAstra25ForeignDonorClear R C ∧
      ∀ θ, ∃ A, CdxAstra25ExteriorData R C θ A := by
  obtain ⟨R,C,hDE,hMarks,hCaps,hForeign⟩ :=
    cdxAstra25_cap_selected_donors_off_crossings Sel hFull hExtra clear
  exact ⟨R,C,hDE,hMarks,hCaps,hForeign,
    cdxAstra25_exterior_annuli_of_capped_donors R C hCaps H hw⟩

#print axioms cdxAstra25_capped_donors_with_exterior_annuli
end Poincare4DModern.Core
