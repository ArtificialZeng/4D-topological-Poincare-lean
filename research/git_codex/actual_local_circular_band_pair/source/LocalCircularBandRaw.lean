import LocalCircularBandCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalCircularBandPair
open CleanArcRealization WhitneyBoundaryRealization

/-- Expanded consumer of the unchanged local geometric input, preserving
literal original sheet formulas and both full four-dimensional corner germs. -/
theorem actual_local_circular_band_pair :
  ∀ (δ χ σ : Plane → FourSpace) (Uδ Uχ Uσ : Set Plane),
    IsOpen Uδ → IsOpen Uχ → IsOpen Uσ →
    (∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uδ ∧ UpperArc.circle t ∈ Uδ) →
    (∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uχ) →
    (∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uσ) →
    ContDiffOn ℝ ∞ δ Uδ → ContDiffOn ℝ ∞ χ Uχ → ContDiffOn ℝ ∞ σ Uσ →
    (∀ t ∈ Icc (-1 : ℝ) 1, LinearIndependent ℝ (boundaryColumns δ χ t)) →
    (∀ t ∈ Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) σ t)) →
    0 < volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ σ (-1 : Plane) Complex.I) →
    0 < volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ σ (1 : Plane) Complex.I) →
    ∃ E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞,
      (E : Plane → Plane) = UpperArc.radial ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ E.source) ∧
    ∃ Fm Fs : FourSpace → FourSpace, ContDiff ℝ ∞ Fm ∧ ContDiff ℝ ∞ Fs ∧
    ∃ Om Os : Set FourSpace, IsOpen Om ∧ IsOpen Os ∧ movingZero ⊆ Om ∧ movingZero ⊆ Os ∧
      (∀ z : Plane, (z,0) ∈ Om → Fm (z,0) = δ z) ∧
      (∀ z : Plane, (z,0) ∈ Os → Fs (z,0) = δ (UpperArc.radial z)) ∧
      (∀ p ∈ Om, p.2.im = 0 → Fm p = movingBoundaryMap δ χ p) ∧
      (∀ p ∈ Os, p.2.re = 0 → Fs p = stationaryBoundaryMap δ σ p) ∧
      (Fm =ᶠ[𝓝 (boundaryAxis (-1))] Fs ∘ inverseBoundary E) ∧
      (Fm =ᶠ[𝓝 (boundaryAxis 1)] Fs ∘ inverseBoundary E) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ Fm (boundaryAxis t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ Fs (boundaryAxis t)) :=
  localCircularBandPairTarget_holds

end Poincare4D.ActualLocalCircularBandPair

#print axioms Poincare4D.ActualLocalCircularBandPair.actual_local_circular_band_pair
