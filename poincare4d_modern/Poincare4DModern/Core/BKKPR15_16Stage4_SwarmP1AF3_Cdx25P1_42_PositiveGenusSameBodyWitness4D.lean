import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_41_PathSpecConverseAndPositiveGenus4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D3_CloseSelectedWideCaseAChildA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

/-! Positive-genus actual witness chain: construct the body over the
original legal nonempty selection, realize its given puncture, and
produce the path-specific longitude certificate, full ChildA cap and
positive framed meridian exit room on that very same body. -/
set_option autoImplicit false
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

/-- An actual original selected puncture survives in the output body.
Neither the input family nor the nonempty selection is replaced.
The simultaneous meridian result is local framed exit room, not a
claim that the remaining dual-sphere continuation has been filled. -/
theorem cdx25p1_exists_positive_genus_pathSpec_childA_meridianRoom
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      (∃ j : Fin (D.Body.branch p.1).genus, cdx25p1_selectedPunc D p.1 j = p) ∧
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)) ∧
      ∀ x (j : Fin (D.Body.branch x).genus),
        let p' := cdx25p1_selectedPunc D x j
        let F := cdxUltra25_widePlanTEnd D.W.old p' (D.GN.glued p').sgnV1
        ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
          ∀ u : unitInterval × attachingRegion, 0 < (u.1 : ℝ) →
            F (cdxUltra25_wideExitRawFramed d u) ∉ (⋃ y, (D.Body.branch y).bodyEnv) := by
  obtain ⟨D,hCert,⟨S⟩,hA,hCoreA⟩ :=
    r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc
      Qv hLift hFull outCaps probe hε hεA S1 hClear.1 hClear.2 sep G Sel hCaseA
  exact ⟨D,cdx25p1_selectedWide_realizes_puncture D p,hCert,
    ⟨cdx25p1_pathSpec_of_specV3 S⟩,hA,hCoreA,
    cdx25p1_selectedWide_meridian_room D⟩

#print axioms cdx25p1_exists_positive_genus_pathSpec_childA_meridianRoom
end Poincare4DModern.Core
