import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_03_GeneralizedMixedABDonorPlanAndTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Fixed-selection donor preparation. Unlike the existential prepared-data
constructor, this works for the exact S1, sep, G, and Sel given to the
root-supply problem. The exterior tubes have specified core circles;
the receiving annuli have entire framed rim identities. This is
preparation for, not a construction of, a framed source-to-donor splice.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private donorFamily_assignedExteriorTube donorTubeObstacle_closed from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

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

/-- The two donor banks and their individually assigned exterior tubes
on a prescribed generic family and puncture selection. -/
theorem cdxSolUltra_fixedSelection_two_donors_with_exterior_tubes
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ D E : CdxAstraV3BDonorFamily Sel,
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
        ((E.torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube D p) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube E p) := by
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear cut hcut
  have hw (k) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  exact ⟨D,E,hD,hE,hDE,donorFamily_assignedExteriorTube H hw D,
    donorFamily_assignedExteriorTube H hw E⟩

/-- The receiving annulus and thinned donor attached to a given slot.
The closed union is controlled and misses the full prepared B wall.
The exact inner and outer identities hold on every framed rim point,
not merely on the circle of core points. -/
theorem cdxSolUltra_receivingAnnulus_fullWallClear
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let T := D.torus p
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let B := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    B ⊆ cdxUltra25B_angularReserveUnion Qv ∧
      ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
        0 < c ∧ c < 1/4 ∧
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
          H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
        (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))) ∧
        A.F '' cdx25B_annulus ∩ B = H '' cdxUltra25_literalDonorRimDom ∧
        Disjoint (A.F '' cdx25B_openAnnulus) B ∧
        (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
        Disjoint (B ∪ A.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (B ∪ A.F '' cdx25B_annulus) ∧
        B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
  intro T F B H
  obtain ⟨hReserve,c,A,hc,hc',hIn,hOut,hInter,hOpen,hStage,hWall,hSmall,hFull⟩ :=
    cdxAstraV3B_donor_receiving_annulus D p
  exact ⟨hReserve,c,A,hc,hc',hIn,hOut,hInter,hOpen,hStage,
    hWall.mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy,hSmall,hFull⟩

/-- A prescribed donor pole and incoming ray have an exterior annulus
in the original base neighbourhood. An additional closed obstacle
may be included if that retained base avoids it. This preserves full
wall clearance and the loop-fill diameter control on the entire
annulus, while keeping the actual core circle identities. -/
theorem cdxSolUltra_assignedExteriorTube_controlled
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let tIdx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let k := tIdx.1
    ∃ z : ClosedD2,
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,0)) =
        (D.torus p).torusMap (torusChordMap 0) ∧
      ∀ θ : BoundaryS1, ∃ (t R : ℝ) (A : Cdx25B2RegularAnnulus M),
        1/4-1/1024 < t ∧ t < 1/4 ∧ 1 < R ∧ R < 9/8 ∧
        (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 (u.1,0)) =
          (S1.t k).torusMap tIdx.2.1 (torusChordMap (euc2ProdToEuc4 (t • θ.1,R • u.1)))) ∧
        (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
          (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,R • u.1))) ∧
        Disjoint (A.F '' cdx25B_annulus)
          ((cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∪
            ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
        Disjoint (A.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
        A.F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
        HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (A.F '' cdx25B_annulus) := by
  intro tIdx k
  obtain ⟨z,hz,hpole,hzc,_,_⟩ := D.properties.2.2.2.2.2 p
  refine ⟨z,(S1.B.swarmF_core_eq S1.ρ k z).trans hpole,fun θ => ?_⟩
  have hObs : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (cdxAstraV3B_donorTubeObstacle sep) :=
    (((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.2.1.union_right (hw k)).union_right
      (disjoint_iUnion_right.mpr (fun m => sep.hM1_clear_retBase m k))
  have hN : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (interior (S1.B.N k))ᶜ :=
    disjoint_left.mpr fun _ hm hn => hn (S1.B.base_sub k (S1.ρ k) hm)
  obtain ⟨t,R,A,ht,ht',hR,hR',hI,hO,hD⟩ :=
    cdxAstraV3B_halfway_neck_to_retained_fibre H k tIdx.2.1 tIdx.2.2 θ z.1
      (hz.trans (Qv.Q.bandStart_lt_half _)) hzc
      ((donorTubeObstacle_closed.union hZ).union isOpen_interior.isClosed_compl)
      ((hObs.union_right (hClear k)).union_right hN)
  have hD' : Disjoint (A.F '' cdx25B_annulus)
      ((cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) :=
    hD.mono_right (union_subset_union_left _ subset_union_left)
  have hWall : v6StepDKbB Qv ⊆ cdxAstraV3B_donorTubeObstacle sep :=
    swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans
      (subset_union_right.trans subset_union_left)
  have hSub : A.F '' cdx25B_annulus ⊆ interior (S1.B.N k) := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp hD hx (Or.inl (Or.inr hn))
  exact ⟨t,R,A,ht,ht',hR,hR',hI,hO,hD',
    hD'.mono_right (hWall.trans (subset_union_left.trans subset_union_left)),
    hSub,(S1.B.N_small k).mono (hSub.trans interior_subset)⟩

/-- The full donor envelope, which includes the retained pole, can
serve as the compact meeting set in the controlled multi-partner room
construction. The punctured/thinned donor alone is not a meeting set. -/
theorem cdxSolUltra_fullDonor_controlledEnvelope
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let B := (D.torus p).torusMap '' swarmFullThickTorus4D
    IsCompact B ∧
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) B ∧
    ((S1.T (cdxAstra25_partnerBase Sel p)).stage.toThickened.thickening ∩ B).Nonempty := by
  intro B
  refine ⟨SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
    ((D.torus p).htor_cd.continuousOn.mono (D.torus p).htor_dom_full),
    hasControlDiameter_mono_radius (extra05E_piece_twoRoundEta_le η_fill) (D.torus p).small,?_⟩
  obtain ⟨_,_,_,_,hpole,_⟩ := D.properties.2.2.2.2.2 p
  refine ⟨(D.torus p).torusMap (torusChordMap 0),?_,?_⟩
  · rw [S1.stage1_thickening_eq]
    exact Or.inl hpole
  · refine ⟨torusChordMap 0,?_,rfl⟩
    rw [← (show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)

/-- A single finite source branch and any finite donor requests from
the two banks fit in one body-diameter controlled open room. The
requests may be repeated, so this includes both flanks of every
puncture. No distinct-partner hypothesis is needed. -/
theorem cdxSolUltra_actualDonors_multiPartner_bodyRoom
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {n d : ℕ} (u : Fin n → Sel.P x) (arm : Fin d → Fin n)
    (D : Fin d → CdxAstraV3BDonorFamily Sel) :
    let y := fun i => (Sel.partner x (u i)).1
    let B := fun j => ((D j).torus ⟨x,u (arm j)⟩).torusMap '' swarmFullThickTorus4D
    ∃ N : Set M, IsOpen N ∧
      Set.range (G.C x).disc.framing ∪
        (⋃ i : Fin n, Set.range (G.C (y i)).disc.core ∪
          (S1.T (y i).1).stage.toThickened.thickening) ∪ (⋃ j : Fin d, B j) ⊆ N ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) N := by
  intro y B
  have hMeet (i : Fin n) :
      (Set.range (G.C x).disc.framing ∩ Set.range (G.C (y i)).disc.core).Nonempty := by
    refine ⟨(G.C x).disc.core (u i).1, (G.C x).disc.range_core_subset ⟨_,rfl⟩,?_⟩
    exact ⟨(Sel.partner x (u i)).2, (Sel.partner_hit x (u i)).symm⟩
  exact sub24Seal_multiPartner_bodyRoom_with_donors x y hMeet arm B
    (fun j => (cdxSolUltra_fullDonor_controlledEnvelope (D j) ⟨x,u (arm j)⟩).1)
    (fun j => (cdxSolUltra_fullDonor_controlledEnvelope (D j) ⟨x,u (arm j)⟩).2.1)
    (fun j => (cdxSolUltra_fullDonor_controlledEnvelope (D j) ⟨x,u (arm j)⟩).2.2)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxSolUltra_fixedSelection_two_donors_with_exterior_tubes
#print axioms Poincare4DModern.Core.cdxSolUltra_receivingAnnulus_fullWallClear
#print axioms Poincare4DModern.Core.cdxSolUltra_assignedExteriorTube_controlled
#print axioms Poincare4DModern.Core.cdxSolUltra_fullDonor_controlledEnvelope
#print axioms Poincare4DModern.Core.cdxSolUltra_actualDonors_multiPartner_bodyRoom
