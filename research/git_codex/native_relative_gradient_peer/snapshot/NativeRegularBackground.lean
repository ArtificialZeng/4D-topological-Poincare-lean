import ActualMorseInputs
import ActualNativeRegularGap
import ActualBoundaryLocalFields
import NativeSpatialFieldAssembly

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ}

/-- A genuine native compact background field. This is an output structure,
not a substitute assumption for the desired relative gradient strip. -/
structure NativeRegularBackground (U : Opens P)
    (g : CappedCylinder (U:Set P) → ℝ) (K : Set (CappedCylinder (U:Set P))) where
  V : (x : CappedCylinder (U:Set P)) → TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  rate : ∀x∈K, (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ) = -1
  bounds : ∀x, -1 ≤ NormedSpace.fromTangentSpace (g x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ∧
    NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ≤ 0
  tangent_ends : ∀x, x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (V x) : ℝ) = 0

/-- The existing native end/interior right inverses really produce the
regular background on the original W. Sigma compactness and all local fields
are constructed here; no whole-W boundaryless atlas is used. -/
theorem exists_native_regular_background (D : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (hband : ∀x∈K, g x∈Icc a b)
    (hreg : ∀x∈K, ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (NativeRegularBackground U g K) := by
  let W := CappedCylinder (U:Set P)
  let H : W×ℝ → ℝ := fun z => g z.1
  let J : Set (W×ℝ) := K ×ˢ ({0} : Set ℝ)
  have hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H :=
    D.smooth.comp contMDiff_fst
  have hJ : IsCompact J := hK.prod isCompact_singleton
  let : SigmaCompactSpace W := sigmaCompactSpace_of_compact_sublevels D.sublevels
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
  obtain ⟨F⟩ := spatial_family_field_of_local_inputs U H J hJ hlocal
  let V : (x:W) → TangentSpace nativeModel x := fun x => F.V (x,0)
  have hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel W)) :=
    F.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hsupp : Function.support V ⊆ Prod.fst '' tsupport F.V := by
    intro x hx
    exact ⟨(x,0),subset_tsupport F.V hx,rfl⟩
  have hcompact : IsCompact (tsupport V) :=
    (F.compact_support.image continuous_fst).of_isClosed_subset (isClosed_tsupport V)
      (closure_minimal hsupp (F.compact_support.image continuous_fst).isClosed)
  exact ⟨{ V := V
           smooth := hV
           compact := hcompact
           rate := fun x hx => F.rate (x,0) ⟨hx,mem_singleton 0⟩
           bounds := fun x => F.rate_bounds (x,0)
           tangent_ends := fun x hx => F.tangent_ends (x,0) hx }⟩

end Poincare4D.NativeRelativeCriticalSwap
