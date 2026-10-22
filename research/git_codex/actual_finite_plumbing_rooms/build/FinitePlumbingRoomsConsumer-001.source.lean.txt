import FinitePlumbingRooms

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFinitePlumbingRooms
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualDoublePointPlumbing OriginalRawGenericWhitneyFilling

/-- Literal expanded frozen generic raw packet consumer. -/
theorem exact_raw_packet_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (_hS : IsCompact S) (P : IsolatedDoublePointPacket d S),
    Nonempty (FinitePlumbingRooms P) :=
  finitePlumbingRoomsTarget_holds

/-- Explicit empty-family specialization; no positive-cardinality assumption
is hidden in the common-radius construction. -/
theorem empty_representatives_allowed
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (P : IsolatedDoublePointPacket d S) (_hempty : P.representatives = ∅) :
    Nonempty (FinitePlumbingRooms P) :=
  finitePlumbingRooms_of_packet hd P

end Poincare4D.ActualFinitePlumbingRooms
