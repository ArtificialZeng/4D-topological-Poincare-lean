import ReembeddingCoreConsistency

/-! Literal conditional consumer. Its premise is the openly UNPROVED target,
not a theorem asserting that this target already holds. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualReembeddingContract
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

theorem rawActualBlockMappingCylinder
    (h : actualBlockMappingCylinderTarget) (n : ℕ) (sign : Fin n → Bool) :
    ∃ (p : C(PositiveBoundary sign, ActualCore sign))
      (H : MappingCylinder p ≃ₜ Block sign),
      (∀ c : ActualCore sign, H (mappingCylinderOriginal p c) = c.val) ∧
      (∀ a : PositiveBoundary sign, H (MappingCylinderHomotopy.freeEnd p a) = a.val) ∧
      positiveBoundary sign ∩ negativeFace sign =
        FiniteCorrectedOuterMark.correctedMark sign '' FiniteCorrectedOuterMark.torusBoundary n ∧
      MapsTo p (edge sign) (coreEdge sign) ∧
      H '' negativeCylinder sign p = negativeFace sign := by
  obtain ⟨P⟩ := h n sign
  exact ⟨P.projection,P.realization,P.on_core,P.on_positive_boundary,
    P.corner_eq,P.projection_edge,P.relative_negative_face⟩

end Poincare4D.ActualReembeddingContract
