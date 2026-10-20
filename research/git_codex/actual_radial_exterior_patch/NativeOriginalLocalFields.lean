import ActualMorseInputs
import ActualNativeRegularGap
import ActualBoundaryLocalFields
import NativeSpatialFieldAssembly

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialExteriorPatch
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ}

/-- The original end/interior right inverses supply autonomous fields on
actual full-W open neighbourhoods of every point of K. Exact rate and end
tangency hold on the WHOLE neighbourhood, not merely on K. No compactness,
partition, desired field, flow or regular band through a critical point is
assumed. The physical end restrictions are identified from original D. -/
theorem exists_original_native_local_fields (D : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (K : Set (CappedCylinder (U:Set P)))
    (hband : ∀x∈K, g x∈Icc a b)
    (hreg : ∀x∈K, ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∀x∈K, ∃O : Set (CappedCylinder (U:Set P)), x∈O ∧ IsOpen O ∧
      ∃Z : (y:CappedCylinder (U:Set P)) → TangentSpace nativeModel y,
        ContMDiffOn nativeModel nativeModel.tangent ∞
          (fun y => (⟨y,Z y⟩ : TangentBundle nativeModel _)) O ∧
        (∀y∈O, (mfderiv nativeModel 𝓘(ℝ,ℝ) g y (Z y) : ℝ) = -1) ∧
        ∀y∈O, y∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) y (Z y) : ℝ) = 0 := by
  let W := CappedCylinder (U:Set P)
  let H : W×ℝ → ℝ := fun z => g z.1
  let J : Set (W×ℝ) := K ×ˢ ({0} : Set ℝ)
  have hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H :=
    D.smooth.comp contMDiff_fst
  have hbottom : (fun x:P => g (bottom (U:Set P) x)) = f₀ :=
    ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D
  have htop : (fun x:U => g (top (U:Set P) x)) = f₁ :=
    ActualIsolatedCriticalValueGap.original_top_restriction_eq D
  have hlocal : ∀z∈J, LocalSpatialFieldAt U H z := by
    apply local_spatial_fields_of_boundary_inputs U H hH J
    · intro z hz
      exact hreg z.1 hz.1
    · intro s x hx
      change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y:P => g (bottom (U:Set P) y)) x ≠ 0
      rw [hbottom]
      apply hB x
      rw [← congrFun hbottom x]
      exact hband _ hx.1
    · intro s x hx
      change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y:U => g (top (U:Set P) y)) x ≠ 0
      rw [htop]
      apply hT x
      rw [← congrFun htop x]
      exact hband _ hx.1
    · exact bottom_local_spatial_field U H hH
    · exact top_local_spatial_field U H hH
  intro x hx
  obtain ⟨Ω,hxΩ,hΩ,V,hV,hr,ht⟩ := hlocal (x,0) ⟨hx,mem_singleton 0⟩
  let O : Set W := (fun y:W => (y,(0:ℝ))) ⁻¹' Ω
  let Z : (y:W) → TangentSpace nativeModel y := fun y => V (y,0)
  refine ⟨O,hxΩ,hΩ.preimage (continuous_id.prodMk continuous_const),Z,?_,?_,?_⟩
  · exact hV.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hy => hy)
  · intro y hy
    exact hr (y,0) hy
  · intro y hy he
    exact ht (y,0) hy he

#print axioms exists_original_native_local_fields

end Poincare4D.ActualRadialExteriorPatch
