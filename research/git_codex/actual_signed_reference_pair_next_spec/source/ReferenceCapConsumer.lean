import ReferenceWholeFace

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSignedReferencePairNextSpec
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ActualSmoothMorseNormalProducts (E2)
open Geometric23Cancellation ActualSignedBeltDisk

/-- The measured sign remains a literal reflection of the entire closed normal disk. -/
def signedClosedParameter (negative : Bool) (w : ClosedCell 2) : ClosedCell 2 :=
  ⟨signedParameter negative (w:E2),by
    rw [ActualSignedBeltDiskProof.norm_signedParameter]
    exact w.property⟩

/-- A precise downstream face consumer. Its cap equalities are intermediate outputs
of the new raw producer, never unproved premises of that raw target. -/
theorem reference_incidence_of_caps
    (D : Opens (CellBoundary 3))
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
    (ell e₂ : ℝ) (K₂ K₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
    (hcap : referenceCapLaws D ξ R ell e₂ K₂ K₃)
    (N w : ClosedCell 2) (y m : CellBoundary 3) :
    (ReferencePair.φ2 (N,cellBoundaryInclusion 3 (K₂ y)) : StandardPair.Pt)=
      (ReferencePair.φ3 (cellBoundaryInclusion 3 (K₃ m),w) : StandardPair.Pt) ↔
      y=ξ.symm (ell • (w:E2)) ∧ m=(R.symm (e₂ • (N:E2))).val := by
  rw [reference_whole_face]
  constructor
  · rintro ⟨hy,hm⟩
    have hy' := congrArg K₂.symm hy
    have hm' := congrArg K₃.symm hm
    rw [K₂.symm_apply_apply,(hcap.1 w).2] at hy'
    rw [K₃.symm_apply_apply,(hcap.2 N).2] at hm'
    exact ⟨hy',hm'⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨(hcap.1 w).1,(hcap.2 N).1⟩

/-- BOTH whole source-handle maps, explicit measured reflection, and all closed
parameters/rims are retained. No relative adjunction or cancellation is inferred. -/
theorem signed_whole_reference_incidence
    (D : Opens (CellBoundary 3))
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
    (ell e₂ : ℝ) (K₂ K₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
    (E₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
    (E₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
    (hcap : referenceCapLaws D ξ R ell e₂ K₂ K₃)
    (hwhole : wholeHandleCapLaws K₂ K₃ E₂ E₃)
    (negative : Bool) (N w : ClosedCell 2) (y m : CellBoundary 3) :
    (ReferencePair.φ2 (E₂ (N,cellBoundaryInclusion 3 y)) : StandardPair.Pt)=
      (ReferencePair.φ3 (E₃ (cellBoundaryInclusion 3 m,signedClosedParameter negative w)) : StandardPair.Pt) ↔
      y=ξ.symm (ell • signedParameter negative (w:E2)) ∧
      m=(R.symm (e₂ • (N:E2))).val := by
  rw [(hwhole.2.2.1 N y).1,(hwhole.2.2.2.1 m (signedClosedParameter negative w)).1]
  exact reference_incidence_of_caps D ξ R ell e₂ K₂ K₃ hcap N (signedClosedParameter negative w) y m

end Poincare4D.ActualSignedReferencePairNextSpec
#print axioms Poincare4D.ActualSignedReferencePairNextSpec.signed_whole_reference_incidence
