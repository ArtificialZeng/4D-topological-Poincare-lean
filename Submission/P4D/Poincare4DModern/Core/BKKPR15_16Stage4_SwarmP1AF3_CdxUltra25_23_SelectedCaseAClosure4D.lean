import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreferredSelection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A selected-family sufficient condition for the literal frozen V3 target.
The B-side core collision condition is exact for elimination of Case-B
partners from a fixed generic family. No shell or child must be constructed
on unrelated generic families or on the nonpreferred selections.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- A generic family whose B-side collective core is injective needs only
Case-A shells, and may be assembled from any matching joint body/cap
construction on those selections. -/
theorem cdxUltra25_round1_of_selected_caseA
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (hB : ∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      (G.C x).disc.core u = (G.C y).disc.core v → (x,u) = (y,v))
    (hBuild : ∀ Sel : Extra05EPunctureSelection G,
      (∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false) →
      ∃ Body : Extra05ESub25BodyData G,
        Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (Extra05ESub25ChildBData Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨Sel,hSel⟩ := (cdxUltra25_sub25_caseA_targets_iff G).mpr hB
  obtain ⟨Body,⟨chA⟩,⟨chB⟩⟩ := hBuild Sel hSel
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

/-- Sufficient universal factory only on one chosen generic family, and
only on selections having Case-A partners. The no-hit initial case needs
neither shell nor child factories. The conclusion is the original frozen
statement, not a version with an altered invariant. -/
theorem cdxUltra25_sub25V3_of_initial_or_selected_caseA
    (hBranch : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (outCaps : Sub24OutwardCaps Qv hLift)
        (probe : Sub24ForeignBaseProbe Qv hLift)
        {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
        (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
        (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
          V0Stage1ClearV3 ε
            (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
          ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
            Function.Injective (fun p :
              SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
                (extra05E_sub25_initCap sep p.1).disc.core p.2) ∨
            ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
                (extra05E_sub25_initCap sep) P.orient
                (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
              (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
                (G.C x).disc.core u = (G.C y).disc.core v → (x,u) = (y,v)) ∧
              (∀ Sel : Extra05EPunctureSelection G,
                (∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false) →
                ∃ Body : Extra05ESub25BodyData G,
                  Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (Extra05ESub25ChildBData Body))) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  rcases hBranch η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep with hInj | ⟨G,hB,hBuild⟩
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hInj
  · exact cdxUltra25_round1_of_selected_caseA probe hClear G hB hBuild

#print axioms cdxUltra25_round1_of_selected_caseA
#print axioms cdxUltra25_sub25V3_of_initial_or_selected_caseA
end Poincare4DModern.Core
