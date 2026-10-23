import ModelFiveDCollar
import HandleSquare

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualSameFlowFiveDPullback
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open ActualRegularMiddleLevelBoundary ActualRegularCollarIsotopyExtension
open ActualRelativeFaceFootprint ActualReferenceRelativeAdjunction ActualModelFiveDCollar
open Geometric23Cancellation
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- OUTPUT package, not an assumed original success input. The actual side
uses the supplied SAME `B3` flow and SAME `Nb.equiv` on every parameter.
Both images are open in their five-dimensional ambient spaces. -/
structure SameFlowFootprintPullback
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
    {R3 : RegularBand U g lo hi}
    (B3 : SmoothTransportFamily U g hg lo hi R3) (s : ℝ)
    {a₂ : C(ReferenceOutgoingFace, CappedCylinder (U : Set P))}
    {a₃ : C(ReferenceIncomingFace, CappedCylinder (U : Set P))}
    {Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U : Set P))) ≃ₜ referenceMarkedFaces}
    (Nb : LevelFaceNeighborhood g s a₂ a₃ Q) where
  epsilon : ℝ
  positive : 0 < epsilon
  band_margin : lo < s - epsilon ∧ s + epsilon < hi
  omega : Opens referenceIntermediateFrontier
  omega_subset : (omega : Set referenceIntermediateFrontier) ⊆ (Nb.modelOpen : Set _)
  whole_model_faces : referenceMarkedFaces ⊆
    (Subtype.val : referenceIntermediateFrontier → StandardPair.Pt) '' (omega : Set _)
  actualOpen : Opens (CappedCylinder (U : Set P))
  modelOpen : Opens StandardPair.Pt
  actualCollar : ((Ioo (-epsilon) epsilon : Set ℝ) × omega) ≃ₜ actualOpen
  modelCollar : ((Ioo (-epsilon) epsilon : Set ℝ) × omega) ≃ₜ modelOpen
  equiv : actualOpen ≃ₜ modelOpen
  actual_formula : ∀ p : (Ioo (-epsilon) epsilon : Set ℝ) × omega,
    (actualCollar p).val = B3.dynamics.flow
      (Nb.equiv.symm ⟨p.2.val, omega_subset p.2.property⟩).val.val (-p.1.val)
  actual_zero : ∀ x : omega,
    (actualCollar (⟨0, by constructor <;> linarith [positive]⟩, x)).val =
      (Nb.equiv.symm ⟨x.val, omega_subset x.property⟩).val.val
  model_zero : ∀ x : omega,
    (modelCollar (⟨0, by constructor <;> linarith [positive]⟩, x)).val = x.val.val
  model_side : ∀ p : (Ioo (-epsilon) epsilon : Set ℝ) × omega,
    (modelCollar p).val ∈ modelLowerRegion ↔ p.1.val ≤ 0
  actual_height : ∀ p : (Ioo (-epsilon) epsilon : Set ℝ) × omega,
    g (actualCollar p).val = s + p.1.val
  same_parameter_square : ∀ p : (Ioo (-epsilon) epsilon : Set ℝ) × omega,
    equiv (actualCollar p) = modelCollar p
  whole_original_marks : ∀ x : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U : Set P))),
    ∃ hx : x.val ∈ actualOpen, (equiv ⟨x.val, hx⟩).val = (Q x).val
  lower_iff : ∀ y : actualOpen, g y.val ≤ s ↔ (equiv y).val ∈ modelLowerRegion
  actual_in_band : ∀ y : actualOpen, g y.val ∈ Ioo lo hi

/-- Exact helper to prove from the already produced original footprint.
It is parameterized by the actual original flow, not by an assumed collar. -/
def sameFlowFiveDPullbackTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
    {R3 : RegularBand U g lo hi}
    (B3 : SmoothTransportFamily U g hg lo hi R3) (s : ℝ),
    lo < s → s < hi →
    ∀ (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U : Set P)))
      (a₃ : C(ReferenceIncomingFace, CappedCylinder (U : Set P)))
      (Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U : Set P))) ≃ₜ referenceMarkedFaces)
      (Nb : LevelFaceNeighborhood g s a₂ a₃ Q),
      Nonempty (SameFlowFootprintPullback B3 s Nb)

end Poincare4D.ActualSameFlowFiveDPullback
