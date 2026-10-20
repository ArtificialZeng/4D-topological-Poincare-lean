import SublevelIsotopyExtensionData
import ActualNativeRegularCollar
import ActualNativeRegularGap

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment ProperCobordism NativeComparisonTransport
open CountableMorseSupplier ActualIsolatedCriticalValueGap
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ)

/-- The actual same-W relative extension, with BOTH original physical traces.
Only genuine output fields occur: this is not a premise replacing a proof. -/
structure NativeSublevelIsotopyExtension
    (I : CompactLevelIsotopy (level g b)) extends SublevelIsotopyExtension g a b I where
  bottom_iff : ∀z,(homeo z).val∈range (bottom (U:Set P))↔z.val∈range (bottom (U:Set P))
  top_iff : ∀z,(homeo z).val∈range (top (U:Set P))↔z.val∈range (top (U:Set P))

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]

/-- The original smooth proper g and its THREE actual regular strata supply
the ENTIRE slab product and quotient internally. The genuine compact isotopy
is on the literal upper level. No desired extension, flow, product or lower
attachment invariance is an input. The resulting map is TOP, not asserted DIFF. -/
theorem exists_actual_native_sublevel_extension
    (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ,IsCompact {x : CappedCylinder (U:Set P)|g x≤c})
    (hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U,g (top (U:Set P) x)=f₁ x)
    (hlt : a<b)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (I : CompactLevelIsotopy (level g b))
    (hIB : ∀τ x,(I.maps τ x).val∈range (bottom (U:Set P))↔x.val∈range (bottom (U:Set P)))
    (hIT : ∀τ x,(I.maps τ x).val∈range (top (U:Set P))↔x.val∈range (top (U:Set P))) :
    Nonempty (NativeSublevelIsotopyExtension U g a b I) := by
  obtain ⟨D⟩ := exists_actual_regular_collar_attachment U g a b
    f₀ f₁ hg hsub hbottom htop hlt hreg hBreg hTreg
  exact ⟨{
    toSublevelIsotopyExtension := sublevelExtensionData D.realization I hlt
    bottom_iff := sublevelExtension_trace_iff D.realization I _ D.bottom_collar hIB
    top_iff := sublevelExtension_trace_iff D.realization I _ D.top_collar hIT }⟩

/-- OriginalMorseData supplies smoothness, compactness and BOTH true end
identities. No duplicate baseline or smoothing certificate is introduced. -/
theorem exists_original_morse_sublevel_extension
    (f₀ : P→ℝ) (f₁ : U→ℝ) (D : OriginalMorseData U g f₀ f₁)
    (hlt : a<b)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (I : CompactLevelIsotopy (level g b))
    (hIB : ∀τ x,(I.maps τ x).val∈range (bottom (U:Set P))↔x.val∈range (bottom (U:Set P)))
    (hIT : ∀τ x,(I.maps τ x).val∈range (top (U:Set P))↔x.val∈range (top (U:Set P))) :
    Nonempty (NativeSublevelIsotopyExtension U g a b I) :=
  exists_actual_native_sublevel_extension U g a b f₀ f₁ D.smooth D.sublevels
    (congrFun (original_bottom_restriction_eq D)) (congrFun (original_top_restriction_eq D))
    hlt hreg hBreg hTreg I hIB hIT

end Poincare4D.ActualLevelIsotopySlabExtension
