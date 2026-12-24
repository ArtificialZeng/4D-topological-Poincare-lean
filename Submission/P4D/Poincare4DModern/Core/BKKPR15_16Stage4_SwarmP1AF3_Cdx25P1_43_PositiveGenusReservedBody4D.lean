import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_41_PathSpecConverseAndPositiveGenus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_32_GlobalInteriorReservation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_27_SelectedBodyOffClosedCorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Concrete positive-genus body construction with interior corridor
reservation and simultaneous full framed meridian exit room. The
given actual puncture is retained through the normal pre-thinning;
the longitude's final entry-to-corridor matching is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_exists_positive_genus_reserved_body_and_meridian_room
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
      (∀ m, 0 < δ m ∧ δ m ≤ 1/8 ∧ max (a m) (3/4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
      ∃ (G' : Cdx25p1CorridorGenericFamily sep)
        (hr : ∀ x, G.r_col x ≤ G'.r_col x)
        (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
        (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
        let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
        ∃ D : CdxUltra25SelectedWideBodyData Sel',
          (∃ j : Fin (D.Body.branch p.1).genus,
            cdx25p1_selectedPunc D p.1 j = (show S2BPuncIdx Sel' from p)) ∧
          Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
          Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
            (⋃ x, (D.Body.branch x).bodyEnv) ∧
          ∀ x (j : Fin (D.Body.branch x).genus),
            let p' := cdx25p1_selectedPunc D x j
            let F := cdxUltra25_widePlanTEnd D.W.old p' (D.GN.glued p').sgnV1
            ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
              ∀ u : unitInterval × attachingRegion, 0 < (u.1 : ℝ) →
                F (cdxUltra25_wideExitRawFramed d u) ∉ (⋃ y, (D.Body.branch y).bodyEnv) := by
  obtain ⟨δ,lo,hi,hBand,hZcl,hZstage,hZcore⟩ :=
    cdx25p1_exists_global_B_interior_reservation (G := G) hFull probe hClear.1.1 lam a hlam ha
  obtain ⟨G',hr,hc,hm,hSub,D,hCert,hSmall,hZbody⟩ :=
    cdx25p1_exists_selectedWide_off_closed_corridor (Sel := Sel) hFull subset_union_right
      hClear.1.1 hClear.1.2.1 (cdxUltra25_selectedLimitClear_of_closedLoc hClear.2)
      hCaseA _ hZcl hZstage hZcore (fun _ _ => 1) (fun _ _ => one_pos)
  exact ⟨δ,lo,hi,hBand,G',hr,hc,hm,D,
    cdx25p1_selectedWide_realizes_puncture D p,hCert,hZbody,cdx25p1_selectedWide_meridian_room D⟩

#print axioms cdx25p1_exists_positive_genus_reserved_body_and_meridian_room
end Poincare4DModern.Core
