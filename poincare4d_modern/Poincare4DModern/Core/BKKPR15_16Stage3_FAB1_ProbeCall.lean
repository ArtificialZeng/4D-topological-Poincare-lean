import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_WhitneyArcsTransport4D
import Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The weakening hypothesis, NAMED. -/
theorem P1AFAB1_probe_hyp (η : ControlRadius) :
    ∀ t : HalfLine, p1aPreparedBalancedRadius η t ≤ p1aPreparedCassonRadius η t :=
  p1aPreparedBalancedRadius_le_casson η

section Probe
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}

/-- P1: label-indexed pair disc, NAMED hypothesis, concrete radius. -/
theorem p1 (k : D.κ) :
    ((P1AFAB1_transportArcs (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_probe_hyp η) D).pair k).disc = (D.pair k).disc := rfl

/-- P2: the transported pair is the transported cross pair. -/
theorem p2 (k : D.κ) :
    (P1AFAB1_transportArcs (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_probe_hyp η) D).pair k
        = P1AFAB1_transportCrossPair (P1AFAB1_probe_hyp η) (D.pair k) := rfl

/-- P3: label points. -/
theorem p3 (k : D.κ) :
    (P1AFAB1_transportArcs (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_probe_hyp η) D).labelPoints k = D.labelPoints k := rfl

end Probe
end Poincare4DModern.Core
