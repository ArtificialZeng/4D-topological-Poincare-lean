import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedExteriorAnnuli4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04D_AssignedFramedDisjointExteriorTubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous full-framed exterior tubes on the torus side of the seam.
The protected core subdiscs include both endpoints of every generic hit. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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


def cdxAstra25_trimmedGenericCores (G : Extra05EGenericCapFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)) : Set M :=
  ⋃ x, (G.C x).disc.core '' {u : ClosedD2 | ‖u.1‖ ≤ G.r_col x}

def cdxAstra25_framedExteriorObstacle (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)) : Set M :=
  (cdxAstra25_stageUnion S1 ∪ cdxAstraV3B_donorTubeObstacle sep ∪
    (cdxAstra25_trimmedGenericCores G ∪ ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing)) ∪
    ⋃ b, ⋃ p, (((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D

structure CdxAstra25FramedExteriorData (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (flipW : Bool × S2BPuncIdx Sel → Bool) (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  disjoint : Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus)
  lf : LocallyFinite (fun i => (A i).F '' cdx25B_annulus)
  clearance : ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.cthickening δ (⋃ i, (A i).F '' cdx25B_annulus))
    (cdxAstra25_framedExteriorObstacle R C)
  missesMarks : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_crossingValues Sel)
  faces : ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η))
            ((A i).F '' cdx25B_annulus)

/-- Prescribe the two end reflections and a positive upper bound for each
donor pole width. Both displayed face maps hold on the entire solid torus. -/
theorem cdxAstra25_framed_annuli_of_capped_donors [Finite (S2BPuncIdx Sel)]
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Q hL S1)
    (flipW : Bool × S2BPuncIdx Sel → Bool) (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) :
    ∃ A, CdxAstra25FramedExteriorData R C flipW ρ_cap A := by
  classical
  let tops := ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing
  let O := cdxAstra25_trimmedGenericCores G ∪ tops
  have hTrimClosed : IsClosed (cdxAstra25_trimmedGenericCores G) := by
    apply (G.lf.subset (fun x => (image_subset_range _ _).trans (G.C x).disc.range_core_subset)).isClosed_iUnion
    intro x
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (G.C x).disc.core.continuous).isClosed
  have topClosed : IsClosed tops := (isCompact_iUnion fun b => isCompact_iUnion fun p =>
    isCompact_iUnion fun s => isCompact_range (C b p s).disc.framing.continuous).isClosed
  have hO : IsClosed O := hTrimClosed.union topClosed
  have hStage : Disjoint (cdxAstra25_stageUnion S1) O := by
    apply Disjoint.union_right
    · refine disjoint_iUnion_right.mpr fun x => disjoint_left.mpr ?_
      rintro _ hm ⟨u,hu,rfl⟩
      exact G.open_disj x u (mem_ball_zero_iff.mpr (lt_of_le_of_lt hu (G.hr_col x).2))
        (Or.inl (Or.inl hm))
    · exact disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr fun p =>
        disjoint_iUnion_right.mpr fun s => ((caps b p s).2.2.2).symm.mono_left subset_union_left
  have stageSub (k) : (S1.T k).stage.toThickened.thickening ⊆ cdxAstra25_stageUnion S1 :=
    subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k
  obtain ⟨A,hpw,hlf,hBodies,hF⟩ := sub24Prot_04D_assigned_framed_disjoint_exterior_tubes R
    hCar hClear H flipW ρ_cap hρcap hO
    (fun k => hStage.mono_left (by apply Subset.trans _ (stageSub k); rw [S1.stage1_thickening_eq]; exact subset_union_left))
    (fun k j _ => hStage.mono_left (by
      apply Subset.trans _ (stageSub k)
      rw [S1.stage1_thickening_eq]
      exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))
  have bodyCompact (b p) : IsCompact
      ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) :=
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R b).torus p).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R b).torus p).htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))
  have hClosed : IsClosed (cdxAstra25_framedExteriorObstacle R C) :=
    ((((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union
      (donorTubeObstacle_closed (sep := sep))).union hO).union
      (isCompact_iUnion fun b => isCompact_iUnion (bodyCompact b)).isClosed
  have hAvoid : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_framedExteriorObstacle R C) := by
    refine disjoint_iUnion_left.mpr fun i => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hF i
    exact h.union_right (disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr (hBodies i b))
  have hMarks : cdxAstra25_crossingValues Sel ⊆ cdxAstra25_framedExteriorObstacle R C := by
    rintro _ ⟨p,rfl⟩
    exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr
      ⟨p.1,⟨p.2.1,(Sel.P_lt_rcol p.1 p.2.1 p.2.2).le,rfl⟩⟩)))
  obtain ⟨δ,hδ,hδsub⟩ := (isCompact_iUnion fun i => cdx25B_regular_annulus_compact (A i)).exists_cthickening_subset_open
    hClosed.isOpen_compl (subset_compl_iff_disjoint_right.mpr hAvoid)
  refine ⟨A,hpw,hlf,⟨δ,hδ,subset_compl_iff_disjoint_right.mp hδsub⟩,hAvoid.mono_right hMarks,fun i => ?_⟩
  obtain ⟨z,b,a,d,ρ,l,h,hz,hd,hρ,hρle,hl,hlh,hh,hball,hin,hout,hN,hD,_,_⟩ := hF i
  exact ⟨z,b,a,d,ρ,l,h,hz,hd,hρ,hρle,hl,hlh,hh,hball,hin,hout,hN,hD⟩

/-- At every rim parameter, the original closed core meets its own parallel
torus. This identifies the precise failed obstacle check when supplying the
entire generic core union to the framed exterior constructor. -/
theorem cdxAstra25_generic_rim_on_parallel_torus
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (v : BoundaryS1) :
    (G.C x).disc.core (boundaryS1ToD2 v) ∈
      ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D) ∩
        cdxUltra25B_genericCoreUnion G := by
  let q : attachingRegion :=
    ⟨(boundaryS1ToD2 v,⟨0,mem_closedBall_self zero_le_one⟩),v.2⟩
  refine ⟨?_,mem_iUnion.mpr ⟨x,⟨_,rfl⟩⟩⟩
  have hq : (G.C x).disc.core (boundaryS1ToD2 v) = (s2bParBdry x).map q :=
    (G.C x).disc.agrees_boundary q
  rw [hq]
  rcases x with ⟨k,⟨j|j,h⟩⟩
  · exact ⟨torusBasisAMap q,(torusBasis_mem_and_not_bdry.1 q).1,rfl⟩
  · exact ⟨torusBasisBMap q,(torusBasis_mem_and_not_bdry.2 q).1,rfl⟩

#print axioms cdxAstra25_generic_rim_on_parallel_torus
#print axioms cdxAstra25_framed_annuli_of_capped_donors
end Poincare4DModern.Core
