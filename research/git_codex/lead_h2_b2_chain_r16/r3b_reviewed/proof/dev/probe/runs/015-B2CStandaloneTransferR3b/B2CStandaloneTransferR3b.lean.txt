import B2CStandaloneStatementsR3b
import B2CClearanceR3b
import B2COrderingAmbientR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The standalone statement and the predecessor use the same geometric
data. These conversions retain the actual state, field and strip. -/
def AdmissibleInputR3.toStandalone (A : AdmissibleInputR3 D) : StandaloneR3b.AdmissibleInputR3 D :=
  ⟨A.toAdmissibleInput,A.frontier_in,A.δ,A.δ_pos,A.δ_lt_half,A.low,A.high,A.side,
    A.partition,A.low_height,A.high_height,A.low_fiber,A.high_fiber,A.side_fiber,A.side_unit⟩

def StandaloneR3b.AdmissibleInputR3.toPredecessor (A : StandaloneR3b.AdmissibleInputR3 D) :
    Poincare4D.B2S.AdmissibleInputR3 D :=
  ⟨A.toAdmissibleInput,A.frontier_in,A.δ,A.δ_pos,A.δ_lt_half,A.low,A.high,A.side,
    A.partition,A.low_height,A.high_height,A.low_fiber,A.high_fiber,A.side_fiber,A.side_unit⟩

variable [T2Space P]

theorem StandaloneR3b.b2s7R3b_holds (A : StandaloneR3b.AdmissibleInputR3 D) :
    StandaloneR3b.B2S7R3b A := by
  intro S C H X
  exact Poincare4D.B2S.b2s7R3b_holds A.toPredecessor S C
    ⟨H.a_in,H.b_in,H.fixed,H.defect_in⟩ X

/-- Exact predecessor reduction for the standalone ordering leaf. -/
theorem StandaloneR3b.b2s2R3b_of_reference_regular_ends
    [SecondCountableTopology P] (A : StandaloneR3b.AdmissibleInputR3 D)
    (H : B2CReferenceRegularEndsBand A.toPredecessor) : StandaloneR3b.B2S2R3b A :=
  Poincare4D.B2S.b2s2R3b_of_reference_regular_ends H

theorem StandaloneR3b.product_b2s2R3b_holds :
    StandaloneR3b.B2S2R3b (productCollarBandR3 (1/8) le_rfl (by norm_num)).toStandalone :=
  Poincare4D.B2S.product_b2s2R3b_holds (1/8) le_rfl (by norm_num)

end Poincare4D.B2S
