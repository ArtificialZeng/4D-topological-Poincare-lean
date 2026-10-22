import ActualLevelTangentIdentification
import ActualStaticSlabField
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelOrientation
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Manifold

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

/-- O-N: a genuine continuous bundle normal, produced from the singleton slab c=c. -/
theorem exists_actual_level_normal
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ t : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ t})
    (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p) :
    ∃ ν : ∀ w : FullLevel U g c, ℝ →L[ℝ] TangentSpace nativeModel w.val,
      (∀ a : ℝ, Continuous (fun w =>
        (⟨w.val,ν w a⟩ : TangentBundle nativeModel (CappedCylinder (U : Set P))))) ∧
      ∀ (w : FullLevel U g c) (a : ℝ),
        NormedSpace.fromTangentSpace (g w.val)
          (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val (ν w a)) = a := by
  have hreg : ∀ x, g x ∈ Icc c c → ¬IsCriticalPointAt nativeModel g x := by
    intro x hx
    exact ActualRegularLevelTangent.actualFullLevel_native_derivative_ne_zero
      U g hg c hrI hrB hrT ⟨x,le_antisymm hx.2 hx.1⟩
  obtain ⟨V,hV,_,hrate,_,_,_⟩ :=
    ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field U g
      (fun p => g (bottom (U : Set P) p)) (fun p => g (top (U : Set P) p))
      hg hsub (fun _ => rfl) (fun _ => rfl) c c hreg
      (fun p hp => hrB p (le_antisymm hp.2 hp.1))
      (fun p hp => hrT p (le_antisymm hp.2 hp.1))
  let ν : ∀ w : FullLevel U g c, ℝ →L[ℝ] TangentSpace nativeModel w.val :=
    fun w => (-ContinuousLinearMap.id ℝ ℝ).smulRight (V w.val)
  refine ⟨ν,?_,?_⟩
  · intro a
    have hs := mdifferentiable_smul_const_section (a := -a)
      (hV.mdifferentiable (by simp))
    exact hs.continuous.comp continuous_subtype_val
  · intro w a
    change NormedSpace.fromTangentSpace (g w.val)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val ((-a) • V w.val)) = a
    rw [map_smul,map_smul,hrate w.val (by simp [w.property])]
    simp
end Poincare4D.ActualRegularLevelOrientation
