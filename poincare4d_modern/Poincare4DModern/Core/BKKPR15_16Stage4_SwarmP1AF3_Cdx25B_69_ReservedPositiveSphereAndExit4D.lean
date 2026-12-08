import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_65_ReservedPositiveRegularExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_68_WideRawDualSphere4D

/-! One literal positive-genus reserved body carries both the actual
raw localized partner sphere and the full regular meridian departure.
No choice of a second body or sphere assumption is needed. The actual
puncture framing and full incoming annulus are still separate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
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

theorem cdx25B_reserved_positive_sphere_and_exit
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
        ∃ (D : CdxUltra25SelectedWideBodyData Sel')
          (i : Fin (D.Body.branch p.1).genus),
          cdx25p1_selectedPunc D p.1 i = (show S2BPuncIdx Sel' from p) ∧
          0 < (D.B.branch p.1).g ∧
          Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
          Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
            (⋃ x, (D.Body.branch x).bodyEnv) ∧
          Nonempty (S31SLocRawSphere (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep
            (⋃ y, (D.B.branch y).bodyEnv)
            (s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv (D.f p.1 i))).1).1) ∧
          ∃ (d : ℝ) (E : Cdx25B2RegularAnnulus M),
            0 < d ∧ d ≤ 1/16 ∧
            (∀ q : attachingRegion,
              E.F (handleToEuc4 q.1) =
                cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 i)
                  (D.GN.glued (cdx25p1_selectedPunc D p.1 i)).sgnV1
                    (cdxUltra25_wideExitRawFramed d (1,q))) ∧
            (∀ q : attachingRegion,
              E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
                ((D.Body.branch p.1).bB i).map q) ∧
            Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
            Disjoint (E.F '' cdx25B_annulus)
              (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
            HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  obtain ⟨δ,lo,hi,hBand,G',hr,hc,hm,D,i,hi_eq,hg,hCert,hCorr,hExit⟩ :=
    cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA p lam a hlam ha
  have hSphere := cdx25B_wide_raw_dual_sphere_at_puncture D.B hFull probe hClear.1 p.1 (D.f p.1 i)
  exact ⟨δ,lo,hi,hBand,G',hr,hc,hm,D,i,hi_eq,hg,hCert,hCorr,hSphere,hExit⟩

#print axioms cdx25B_reserved_positive_sphere_and_exit
end Poincare4DModern.Core
