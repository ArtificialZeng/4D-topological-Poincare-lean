import NativeWhitneyPipingSourceArcTarget
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingLensHalfPlaneStrip
open WholeWhitneyCollar (upper)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

/-- Normalize the same original source arc and its literal upper edge.
The entire lens side and both reads of the actual restricted chart hold. -/
def nativePipingLensHalfPlaneStripTarget : Prop :=
  ∀ (γ : ℝ → ℂ) (t₀ : ℝ),
    t₀ ∈ Ioo (0 : ℝ) 1 →
    γ 1 = planeCoordinates.symm (upper t₀) →
    InjOn γ (Icc (0 : ℝ) 1) → ContDiff ℝ ∞ γ →
    (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) →
    (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) →
    0 < deriv (pipingUpperHeight ∘ γ) 1 →
    ∃ (c : ℝ)
      (σ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
      (V : Set ℂ)
      (d : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
      c ≠ 0 ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
      IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
      (∀ t : ℝ, σ (t : ℂ) = γ t) ∧
      ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
        fun u => planeCoordinates.symm (upper (t₀ + c * u))) ∧
      (∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1) ∧
      d.source = Subtype.val ⁻¹' (σ '' V) ∧ d.target = Subtype.val ⁻¹' V ∧
      (∀ x ∈ d.source, (d x).val = σ.symm x.val ∧ σ (d x).val = x.val) ∧
      (∀ z ∈ d.target, (d.symm z).val = σ z.val ∧ σ.symm (d.symm z).val = z.val) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ (x : complexLens) (z : {z : ℂ // z.re ≤ 1}),
          x.val = γ t ∧ z.val = (t : ℂ) ∧ x ∈ d.source ∧ z ∈ d.target ∧
          d x = z ∧ d.symm z = x

end Poincare4D.ActualNativePipingLensHalfPlaneStrip
#print axioms Poincare4D.ActualNativePipingLensHalfPlaneStrip.nativePipingLensHalfPlaneStripTarget
