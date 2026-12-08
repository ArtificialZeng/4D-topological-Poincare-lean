import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_03_GeneralizedMixedABDonorPlanAndTopCaps4D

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

open private donorFamily_assignedExteriorTube from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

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

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxSolUltra_fixedSelection_two_donors_with_exterior_tubes
#print axioms Poincare4DModern.Core.cdxSolUltra_receivingAnnulus_fullWallClear
