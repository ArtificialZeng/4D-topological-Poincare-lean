import DifferentialGeometry.Topology.Engulfing.NewmanTheorem
set_option autoImplicit false
namespace NewmanReferenceCheck
open DifferentialGeometry.Topology.Engulfing
theorem four_one_two (M : Type*) [MetricSpace M] :
    relativeNewmanAt M 4 1 2 := relative_newman_at M 4 1 2
theorem complement_four_one_two (M : Type*) [MetricSpace M] (C : Set M) :
    relativeNewmanAt (Cᶜ : Set M) 4 1 2 := relative_newman_at (Cᶜ : Set M) 4 1 2
end NewmanReferenceCheck
