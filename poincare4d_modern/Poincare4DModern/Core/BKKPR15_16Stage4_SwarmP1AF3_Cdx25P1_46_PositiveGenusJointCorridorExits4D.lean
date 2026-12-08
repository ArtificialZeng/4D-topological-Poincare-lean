import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_45_SimultaneousRegularMeridianExits4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_32_GlobalInteriorReservation4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_27_SelectedBodyOffClosedCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

/-! Construct one concrete positive-genus body with a full compact
longitude reservation and a regular meridian annulus on every actual
puncture. The whole images of these annuli avoid the reservation, not
just the body, and are locally finite and pairwise disjoint. The
given original puncture is retained through the core-preserving
pre-thinning. The full longitude and meridian caps remain separate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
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

theorem cdx25p1_exists_positive_genus_joint_corridor_exits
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
      let Z := ⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m)
      IsClosed Z ∧
      ∃ (G' : Cdx25p1CorridorGenericFamily sep)
        (hr : ∀ x, G.r_col x ≤ G'.r_col x)
        (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
        (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
        let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
        ∃ D : CdxUltra25SelectedWideBodyData Sel',
          (∃ i : Fin (D.Body.branch p.1).genus,
            cdx25p1_selectedPunc D p.1 i = (show S2BPuncIdx Sel' from p) ∧
            0 < (D.B.branch p.1).g) ∧
          Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
          Disjoint Z (⋃ x, (D.Body.branch x).bodyEnv) ∧
          ∃ (d : Cdx25p1SelectedBodyPuncIdx D → ℝ)
            (A : Cdx25p1SelectedBodyPuncIdx D → Cdx25B2RegularAnnulus M),
            (∀ i, 0 < d i ∧ d i ≤ 1/16 ∧
              (∀ q : attachingRegion, (A i).F (handleToEuc4 q.1) =
                cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D i.1 i.2)
                  (D.GN.glued (cdx25p1_selectedPunc D i.1 i.2)).sgnV1
                    (cdxUltra25_wideExitRawFramed (d i) (1,q))) ∧
              (∀ q : attachingRegion, (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
                ((D.Body.branch i.1).bB i.2).map q) ∧
              Disjoint ((A i).F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B i.1) ∧
              Disjoint ((A i).F '' cdx25B_annulus)
                (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                  ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
              HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) ((A i).F '' cdx25B_annulus) ∧
              Disjoint ((A i).F '' cdx25B_annulus) Z) ∧
            LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
            Pairwise (fun i k => Disjoint ((A i).F '' cdx25B_annulus) ((A k).F '' cdx25B_annulus)) := by
  obtain ⟨δ,lo,hi,hBand,hZcl,hZstage,hZcore⟩ :=
    cdx25p1_exists_global_B_interior_reservation (G := G) hFull probe hClear.1.1 lam a hlam ha
  obtain ⟨G',hr,hc,hm,hSub,D,hCert,hSmall,hZbody⟩ :=
    cdx25p1_exists_selectedWide_off_closed_corridor (Sel := Sel) hFull subset_union_right
      hClear.1.1 hClear.1.2.1 (cdxUltra25_selectedLimitClear_of_closedLoc hClear.2)
      hCaseA _ hZcl hZstage hZcore (fun _ _ => 1) (fun _ _ => one_pos)
  obtain ⟨i,hi_eq⟩ := cdx25p1_selectedWide_realizes_puncture D (show S2BPuncIdx
    (cdx25p1_transport_selection_coreEq Sel hr hc hm) from p)
  refine ⟨δ,lo,hi,hBand,hZcl,G',hr,hc,hm,D,
    ⟨i,hi_eq,Nat.zero_lt_of_lt (D.f p.1 i).2⟩,hCert,hZbody,?_⟩
  exact cdx25p1_simultaneous_regular_meridian_exits D _ hZcl hZbody

#print axioms cdx25p1_exists_positive_genus_joint_corridor_exits
end Poincare4DModern.Core
