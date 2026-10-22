import BoundaryCleanTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar CollarFillingInsertion ActualCollarImmersionBridge ActualImmersionSelfPairs

/-- Source interior is transported by the ACTUAL source homeomorphism, and
is independent of the target-native interior condition. -/
theorem coordinate_preimage_interior :
    planeCoordinates⁻¹'interior lens=interior (planeCoordinates⁻¹'lens) :=
  planeCoordinates.toHomeomorph.preimage_interior lens

/-- Whole frontier-versus-source injection forces both members of every
actual self-pair into the coordinate preimage of the lens interior. -/
theorem boundary_clean_selfPairs_interior {X : Type} (d : ℂ→X)
    (hb : ∀ z∈planeCoordinates⁻¹'frontier lens, ∀ y∈planeCoordinates⁻¹'lens,
      d z=d y → z=y) :
    selfPairs d (planeCoordinates⁻¹'lens)⊆
      (planeCoordinates⁻¹'interior lens) ×ˢ (planeCoordinates⁻¹'interior lens) := by
  intro p hp
  constructor
  · by_contra hn
    have hf : p.1∈planeCoordinates⁻¹'frontier lens := ⟨subset_closure hp.1,hn⟩
    exact hp.2.2.1 (hb p.1 hf p.2 hp.2.1 hp.2.2.2)
  · by_contra hn
    have hf : p.2∈planeCoordinates⁻¹'frontier lens := ⟨subset_closure hp.2.1,hn⟩
    exact hp.2.2.1 (hb p.2 hf p.1 hp.1 hp.2.2.2.symm).symm

end Poincare4D.OriginalBoundaryCleanWhitneyFilling
