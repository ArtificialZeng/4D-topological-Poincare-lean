import CompactInjectionRoom
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
 theorem rawCompactInjectionRoomConsumer :
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] (f : E → Y)
    (K O : Set E) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hc : ContinuousOn f O)
    (hl : ∀ x ∈ O, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ InjOn f U)
    (hi : InjOn f K),
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ InjOn f U := compactInjectionRoomTarget_holds
end Poincare4D.ActualEmbeddedNormalNeighborhood
#print axioms Poincare4D.ActualEmbeddedNormalNeighborhood.rawCompactInjectionRoomConsumer
