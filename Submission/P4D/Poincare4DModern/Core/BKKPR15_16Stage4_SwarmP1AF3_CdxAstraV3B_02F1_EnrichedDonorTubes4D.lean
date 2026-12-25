import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Preserving narrow-shell and parked-main-cap compatibility in both donor banks. -/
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


open private donorFamily_assignedExteriorTube from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

theorem cdxAstraV3B_enriched_prepared_two_donors_with_exterior_tubes
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (D E : CdxAstraV3BDonorFamily Sel),
      SwM1DonorSepExtra sep ∧
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
        ((E.torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube D p) ∧ (∀ p, CdxAstraV3BAssignedExteriorTube E p) := by
  obtain ⟨oc,probe,ε,_,_,S1,sep,hClear,H,hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨G,⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hEx.toFull oc S1 sep
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hEx.toFull hClear cut hcut
  have hw (k) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  exact ⟨oc,S1,sep,G,Sel,D,E,hExtra,hD,hE,hDE,
    donorFamily_assignedExteriorTube H hw D,donorFamily_assignedExteriorTube H hw E⟩

#print axioms cdxAstraV3B_enriched_prepared_two_donors_with_exterior_tubes
end Poincare4DModern.Core
