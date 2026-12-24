import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4GropeNoSphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The remaining smooth tubing and attachment geometry at fixed fine-scale
Proposition 16.1 data. The neighbourhood and height-two output clauses are
derived by the sphere-free assembler, rather than postulated here. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Residual of Prop. 16.2: construct punctured bases and attaching pieces
at the fine scale. The estimates are on actual pieces, not an already
assembled height-two grope neighbourhood. -/
def P1AStage4TubingAttachments : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill),
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) →
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (OG.transverseCapSurf k).carrier) →
    ∃ (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
      (A : ∀ k : OG.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl OG T A)

end Poincare4DModern.Core
