import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D

/-! Receiving-side part of the exterior splice: two banks of simultaneously
assigned donor rims with full-width wall avoidance and both Round-1 scale
bounds. The exterior neck annuli are also available at the same assigned poles.
No identification between their outer rim and the donor receiving rim is
asserted here. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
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

private theorem cdxSolV3B_piece_le_r1Cap (η : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η) t ≤ extra05_r1CapRadius η t := by
  have h1 := stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η) t
  have h2 := extra05E_twoRoundEta_le_thousandth_r1Whit η t
  rw [extra05E_r1WhitRadius_eq_div] at h2
  rw [extra05E_r1CapRadius_eq_div]
  linarith [(stage4GropeTargetRadius_A3 η).pos t]

private theorem cdxSolV3B_piece_le_r1Body (η : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η) t ≤ extra05E_r1BodyRadius η t := by
  have h := cdxSolV3B_piece_le_r1Cap η t
  rw [extra05E_r1CapRadius_eq_div] at h
  rw [extra05E_r1BodyRadius_eq_div]
  linarith [(stage4GropeTargetRadius_A3 η).pos t]

abbrev cdxSolV3B_thinDonor (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) : Set M :=
  ((D.torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D

/-- A receiving annulus and its *same* assigned thinned torus.
The scale and containment assertions apply to their closed union. -/
structure CdxSolV3BDonorRim (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) where
  c : ℝ
  A : Cdx25B2RegularAnnulus M
  hc0 : 0 < c
  hc4 : c < 1/4
  hIn : ∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
    ((D.torus p).torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap)
      (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))
  hOut : ∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
    ((D.torus p).torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap)
      (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))
  hMeet : A.F '' cdx25B_annulus ∩ cdxSolV3B_thinDonor D p =
    ((D.torus p).torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap) ''
      cdxUltra25_literalDonorRimDom
  hOpen : Disjoint (A.F '' cdx25B_openAnnulus) (cdxSolV3B_thinDonor D p)
  hReserve : cdxSolV3B_thinDonor D p ⊆ cdxUltra25B_angularReserveUnion Qv
  hStage : ∀ k, Disjoint (cdxSolV3B_thinDonor D p ∪ A.F '' cdx25B_annulus)
    (S1.T k).stage.toThickened.thickening
  hWall : Disjoint (cdxSolV3B_thinDonor D p ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv)
  hBodySmall : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
    (cdxSolV3B_thinDonor D p ∪ A.F '' cdx25B_annulus)
  hCapSmall : HasControlDiameter r (extra05_r1CapRadius η_fill)
    (cdxSolV3B_thinDonor D p ∪ A.F '' cdx25B_annulus)
  hSub : cdxSolV3B_thinDonor D p ∪ A.F '' cdx25B_annulus ⊆
    (D.torus p).torusMap '' swarmFullThickTorus4D

abbrev CdxSolV3BDonorRim.carrier {D : CdxAstraV3BDonorFamily Sel} {p : S2BPuncIdx Sel}
    (R : CdxSolV3BDonorRim D p) : Set M :=
  cdxSolV3B_thinDonor D p ∪ R.A.F '' cdx25B_annulus

/-- The full receiving annulus, not only the thin donor core, inherits both
Round-1 control-radius budgets. -/
theorem cdxSolV3B_donorRim_nonempty (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    Nonempty (CdxSolV3BDonorRim D p) := by
  obtain ⟨hRes,c,A,hc0,hc4,hIn,hOut,hMeet,hOpen,hStage,hWall,hSmall,hSub⟩ :=
    cdxAstraV3B_donor_receiving_annulus D p
  exact ⟨⟨c,A,hc0,hc4,hIn,hOut,hMeet,hOpen,hRes,hStage,hWall,
    hasControlDiameter_mono_radius (cdxSolV3B_piece_le_r1Body η_fill) hSmall,
    hasControlDiameter_mono_radius (cdxSolV3B_piece_le_r1Cap η_fill) hSmall,hSub⟩⟩

/-- Simultaneous receiving-side data for both donor banks, on an already
selected actual cap family. Distinct and self selections use the same
index type. In particular the carrier includes the whole *closed*
receiving annulus; all such carriers remain pairwise disjoint. -/
theorem cdxSolV3B_twoBank_donorRim_supply
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ (D E : CdxAstraV3BDonorFamily Sel)
      (RD : ∀ p, CdxSolV3BDonorRim D p) (RE : ∀ p, CdxSolV3BDonorRim E p),
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      Pairwise (Disjoint on fun p => (RD p).carrier) ∧
      Pairwise (Disjoint on fun p => (RE p).carrier) ∧
      (∀ p q, Disjoint (RD p).carrier (RE q).carrier) ∧
      LocallyFinite (fun p => (RD p).carrier) ∧
      LocallyFinite (fun p => (RE p).carrier) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube D p) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube E p) := by
  classical
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear cut hcut
  let RD (p : S2BPuncIdx Sel) := Classical.choice (cdxSolV3B_donorRim_nonempty D p)
  let RE (p : S2BPuncIdx Sel) := Classical.choice (cdxSolV3B_donorRim_nonempty E p)
  refine ⟨D,E,RD,RE,hD,hE,?_,?_,?_,?_,?_,
    donorFamily_assignedExteriorTube H hw D, donorFamily_assignedExteriorTube H hw E⟩
  · intro p q hpq
    exact (D.properties.1 hpq).mono (RD p).hSub (RD q).hSub
  · intro p q hpq
    exact (E.properties.1 hpq).mono (RE p).hSub (RE q).hSub
  · intro p q
    exact (hDE p q).mono (RD p).hSub (RE q).hSub
  · exact D.properties.2.1.subset (fun p => (RD p).hSub)
  · exact E.properties.2.1.subset (fun p => (RE p).hSub)

#print axioms cdxSolV3B_donorRim_nonempty
#print axioms cdxSolV3B_twoBank_donorRim_supply

end Poincare4DModern.Core
