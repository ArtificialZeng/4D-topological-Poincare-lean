import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_95_AProtectedBudgetedEndpoints4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D
import Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

/-! Given an original actual selected puncture, use the now compiled
full ChildA witness, keep that same D and CA, and supply the stronger
budgeted ChildB endpoints with protected departure. This is distinct
from constructing legal nonempty upstream input or the middle connector. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
  {outCaps : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25B_positive_actual_childA_budgeted_childB_ends
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) {C : ℝ} (hC : 0 < C) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch p.1).genus)
      (CA : Extra05ESub25ChildAData D.Body),
      cdx25p1_selectedPunc D p.1 j = p ∧
      0 < (D.B.branch p.1).g ∧
      Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)) ∧
      let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1,j⟩
      ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
          (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
        (A : Cdx25B2RegularAnnulus M) (d : ℝ) (E : Cdx25B2RegularAnnulus M),
        Cdx25BActualBudgetedSeamReady D.B p.1 (D.f p.1 j) C Sph A ∧
        Cdx25BWideExitReady D.B p.1 (D.f p.1 j) Sph d ∧
        E.F = cdx25p1_nativeExit D i d ∧
        (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
          cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 j)
            (D.GN.glued (cdx25p1_selectedPunc D p.1 j)).sgnV1
              (cdxUltra25_wideExitRawFramed d (1,q))) ∧
        (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          ((D.Body.branch p.1).bB j).map q) ∧
        Disjoint (E.F '' cdx25B_annulus) (cdx25p1_actualChildAFullUnion D CA) ∧
        Disjoint (E.F '' cdx25B_annulus) (A.F '' cdx25B_annulus) := by
  obtain ⟨D,j,CA,hj,hg,hSpec,hCert,hCoreA,_⟩ :=
    cdx25p1_positive_actual_childA_and_meridian_endpoints hFull probe hε hεA hClear hCaseA p
  exact ⟨D,j,CA,hj,hg,hSpec,hCert,hCoreA,
    cdx25B_Aprotected_budgeted_endpoints_at D CA hFull probe hClear.1 ⟨p.1,j⟩ hC⟩

#print axioms cdx25B_positive_actual_childA_budgeted_childB_ends
end Poincare4DModern.Core
