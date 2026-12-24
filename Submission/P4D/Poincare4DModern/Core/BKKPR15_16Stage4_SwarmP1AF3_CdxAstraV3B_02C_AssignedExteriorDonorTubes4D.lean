import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02B_NeckToDonorFibre4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_02_Slot1SealedRootEndpoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exterior neck annuli over the retained poles of both assigned donor families. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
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


variable {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

def cdxAstraV3B_donorTubeObstacle (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) : Set M :=
  (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core)

private theorem donorTubeObstacle_closed :
    IsClosed (cdxAstraV3B_donorTubeObstacle sep) := by
  have hA : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) :=
    ((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed)
  have hB : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
    ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  unfold cdxAstraV3B_donorTubeObstacle
  rw [Set.iUnion_union_distrib]
  exact (Qv.Q.S.isClosed_obstacleW.union (v0AllCapBdy_isClosed Qv)).union (hA.union hB)

def CdxAstraV3BAssignedExteriorTube
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) : Prop :=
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
      Disjoint (A.F '' cdx25B_annulus) ((cdxAstraV3B_donorTubeObstacle sep) ∪
        ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening)

private theorem donorFamily_assignedExteriorTube
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) : CdxAstraV3BAssignedExteriorTube D p := by
  let tIdx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let k := tIdx.1
  obtain ⟨z,hz,hpole,hzc,_,_⟩ := D.properties.2.2.2.2.2 p
  refine ⟨z,(S1.B.swarmF_core_eq S1.ρ k z).trans hpole,fun θ => ?_⟩
  refine cdxAstraV3B_halfway_neck_to_retained_fibre H k tIdx.2.1 tIdx.2.2 θ z.1
    (hz.trans (Qv.Q.bandStart_lt_half _)) hzc donorTubeObstacle_closed ?_
  exact (((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.2.1.union_right (hw k)).union_right
    (disjoint_iUnion_right.mpr (fun m => sep.hM1_clear_retBase m k))

/-- Starting with the prepared Stage-3 data, choose the protected Stage-1
handoff, the actual selected generic caps, and two disjoint donor banks.
The exterior annulus for each pole avoids all Stage-1 bodies, both parked
main core families, the prepared attaching walls, and the Whitney obstacle. -/
theorem cdxAstraV3B_prepared_two_donors_with_exterior_tubes
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (D E : CdxAstraV3BDonorFamily Sel),
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
        ((E.torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube D p) ∧ (∀ p, CdxAstraV3BAssignedExteriorTube E p) := by
  obtain ⟨oc,probe,ε,_,_,S1,hClear,H,⟨sep⟩⟩ :=
    swRootWire_sub24MonotoneAngularSupply_uncond η_fill Qv hLift hEx
  obtain ⟨G,⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hEx.toFull oc S1 sep
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hEx.toFull hClear cut hcut
  have hw (k) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  exact ⟨oc,S1,sep,G,Sel,D,E,hD,hE,hDE,
    donorFamily_assignedExteriorTube H hw D,donorFamily_assignedExteriorTube H hw E⟩

#print axioms cdxAstraV3B_prepared_two_donors_with_exterior_tubes
end Poincare4DModern.Core
