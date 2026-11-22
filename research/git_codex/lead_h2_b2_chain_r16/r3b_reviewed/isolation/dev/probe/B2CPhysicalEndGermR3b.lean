import B2CPhysicalEndRestrictionR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

local notation "Ends" => range (bottom (U : Set P)) ∪ range (top (U : Set P))

/-- Incidence and the physical normal-speed germ on the exterior
side of the active frontier. Neither tangential regularity nor a
globally proper ambient middle band is input. -/
structure B2CPhysicalEndGermSupplyR3b (A : AdmissibleInputR3 D) : Prop where
  marked : Ends ∩ Z.carrier ⊆ D.N
  exterior : ∀ x ∈ Ends ∩ frontier Z.carrier, D.base x ∈ Ioo A.δ (1-A.δ) →
    ∀ᶠ y in 𝓝 x, y ∈ Ends → y ∉ Z.carrier → physicalNormalSpeedR3b D y = 0

private theorem active_end_in_side {A : AdmissibleInputR3 D}
    (H : B2CPhysicalEndGermSupplyR3b A) {x : W U}
    (he : x ∈ Ends) (hZ : x ∈ Z.carrier) (hm : D.base x ∈ Ioo A.δ (1-A.δ)) :
    x ∈ A.side := by
  have hN : x ∈ closure D.N := subset_closure (H.marked ⟨he,hZ⟩)
  have hs : x ∈ A.low ∪ A.high ∪ A.side := A.partition ▸ ⟨hN,hZ⟩
  rcases hs with (hl | hh) | hs
  · exact (not_le_of_gt hm.1 (A.low_height x hl)).elim
  · exact (not_le_of_gt hm.2 (A.high_height x hh)).elim
  · exact hs

def B2CPhysicalEndGermSupplyR3b.toLocalEnds {A : AdmissibleInputR3 D}
    (H : B2CPhysicalEndGermSupplyR3b A) : B2CLocalPhysicalEndsR3b A where
  marked := H.marked
  exterior_germ := H.exterior
  lower_regular := by
    intro x hx hm
    have he : bottom (U : Set P) x ∈ Ends := Or.inl (mem_range_self x)
    have hs := active_end_in_side H he hx hm
    apply lower_reference_regular_of_tangentR3b x
    · exact side_normal_speed_zeroR3b A hs
        ⟨A.δ_pos.trans hm.1,hm.2.trans (by linarith [A.δ_pos])⟩ he
    · exact (A.side_unit _ hs).trans_lt (by norm_num)
  upper_regular := by
    intro x hx hm
    have he : top (U : Set P) x ∈ Ends := Or.inr (mem_range_self x)
    have hs := active_end_in_side H he hx hm
    apply upper_reference_regular_of_tangentR3b x
    · exact side_normal_speed_zeroR3b A hs
        ⟨A.δ_pos.trans hm.1,hm.2.trans (by linarith [A.δ_pos])⟩ he
    · exact (A.side_unit _ hs).trans_lt (by norm_num)

def intrinsicEnds_of_physical_end_germR3b {A : AdmissibleInputR3 D}
    (H : B2CPhysicalEndGermSupplyR3b A) : B2CIntrinsicEndSupplyR3b A :=
  intrinsicEnds_of_local_referenceR3b H.toLocalEnds

end Poincare4D.B2S.StandaloneR3b
