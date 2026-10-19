import ActualStaticSlabField
import RegularSublevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeRegularSlabProducts
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Exact entire-native-slab product, with the same constructed field,
actual local and complete dynamics, and level-preserving full slab product.
All field and flow data are outputs of the original g and its two ends. -/
theorem has_actual_native_regular_slab_product
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (a b : ℝ) (hab : a < b)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    HasNativeRegularSlabProduct U g a b :=
  has_native_regular_slab_product U hg hab
    (has_native_regular_slab_complete_dynamics U
      (exists_actual_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
        a b hreg hBreg hTreg))

/-- The precise remaining supplier of the actual finite all-critical-value
attachment consumer is discharged. In particular this asserts an actual
ENTIRE slab product for every original three-stratum-regular band; it does
not substitute a weaker sublevel homeomorphism predicate. -/
theorem has_all_actual_native_regular_slab_products
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x) :
    HasAllNativeRegularSlabProducts U g f₀ f₁ := by
  intro a b hab hreg hBreg hTreg
  exact has_actual_native_regular_slab_product U g f₀ f₁ hg hsub hbottom htop
    a b hab hreg hBreg hTreg

/-- Actual whole-sublevel regular transport, also preserving both original
ends and fixing a genuine lower depth, produced with no hproducts input. -/
theorem exists_actual_regular_transport
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (a b : ℝ) (hab : a < b)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (RegularTransport U g a b) :=
  exists_regular_transport U g a b hg hab
    (has_actual_native_regular_slab_product U g f₀ f₁ hg hsub hbottom htop
      a b hab hreg hBreg hTreg)

end Poincare4D.ActualNativeRegularSlabProducts
