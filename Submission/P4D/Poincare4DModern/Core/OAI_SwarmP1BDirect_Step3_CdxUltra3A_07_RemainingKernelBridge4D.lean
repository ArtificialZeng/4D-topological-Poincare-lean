import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_25_RichMiddleReduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_34_RichFiniteClearDriver4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The remaining geometric inputs are made explicit. These implications are
conditional and do not themselves close Step 1 or Pillar B.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Local one-handle clearance, uniformly over admissible rich inputs. -/
def CdxUltra3AOneHandleKernel : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0),
    CdxUltra3ARichOneHandleClear P1

theorem cdxUltra3A_richClear_of_localKernel
    (hLocal : CdxUltra3AOneHandleKernel) :
    P1BStep3P181S3_S1_ClearSrawRich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1
  exact cdxUltra3A_richClear_of_oneHandleClear P1
    (hLocal ε P OG D H5 C1 hCol S0 P0 P1)

theorem cdxUltra3A_prop181_step1_of_remaining_kernels
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hLocal : CdxUltra3AOneHandleKernel)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1
    (cdxUltra3A_richClear_of_localKernel hLocal)
    (cdxUltra3A_rich_piece2_of_tubeEmbeddedCaps hTube)

theorem cdxUltra3A_hP1B_3A_of_remaining_kernels
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hLocal : CdxUltra3AOneHandleKernel)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only
    (cdxUltra3A_prop181_step1_of_remaining_kernels hP1 hLocal hTube)

theorem cdxUltra3A_hP1B_v3_of_remaining_kernels
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hLocal : CdxUltra3AOneHandleKernel)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only
    (cdxUltra3A_prop181_step1_of_remaining_kernels hP1 hLocal hTube)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_richClear_of_localKernel
#print axioms Poincare4DModern.Core.cdxUltra3A_prop181_step1_of_remaining_kernels
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_remaining_kernels
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_remaining_kernels
