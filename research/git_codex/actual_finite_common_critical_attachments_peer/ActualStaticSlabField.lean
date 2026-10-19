import ActualBoundaryLocalFields
import NativeRegularSlabProducts

/-! Actual static native regular-slab fields.  The genuine joint local
boundary producers are applied to H(w,s)=g(w), and their compact constrained
partition is restricted to s=0.  No product collar formula for g is required.
The whole original W retains its native model with boundary throughout. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeRegularSlabProducts
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- All the original static regular-field conditions, from actual smooth
proper-sublevel data and true three-stratum noncriticality. No desired field,
flow, product, or collar-constant expression is an external input. -/
theorem exists_actual_native_regular_slab_field
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (a b : ℝ)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    RegularSlabFields.HasNativeRegularSlabField U g a b := by
  let W := CappedCylinder (U : Set P)
  let H : W × ℝ → ℝ := fun z => g z.1
  have hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H :=
    hg.comp contMDiff_fst
  let K : Set (W × ℝ) := (g ⁻¹' Icc a b) ×ˢ ({0} : Set ℝ)
  have hband : IsCompact (g ⁻¹' Icc a b) :=
    (hsub b).of_isClosed_subset (isClosed_Icc.preimage hg.continuous) (fun _ hx => hx.2)
  have hK : IsCompact K := hband.prod isCompact_singleton
  let : SigmaCompactSpace W := sigmaCompactSpace_of_compact_sublevels hsub
  have hlocal : ∀ z ∈ K, LocalSpatialFieldAt U H z := by
    apply local_spatial_fields_of_boundary_inputs U H hH K
    · intro z hz
      exact hreg z.1 hz.1
    · intro s x hx
      have hxband : f₀ x ∈ Icc a b := by simpa only [mem_preimage, hbottom] using hx.1
      have he : (fun y : P => H (bottom (U : Set P) y,s)) = f₀ := funext hbottom
      rw [he]
      exact hBreg x hxband
    · intro s x hx
      have hxband : f₁ x ∈ Icc a b := by simpa only [mem_preimage, htop] using hx.1
      have he : (fun y : U => H (top (U : Set P) y,s)) = f₁ := funext htop
      rw [he]
      exact hTreg x hxband
    · exact bottom_local_spatial_field U H hH
    · exact top_local_spatial_field U H hH
  obtain ⟨S⟩ := spatial_family_field_of_local_inputs U H K hK hlocal
  let V : (x : W) → TangentSpace nativeModel x := fun x => S.V (x,0)
  have hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel W)) :=
    S.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hcproj : IsCompact (Prod.fst '' tsupport S.V) :=
    S.compact_support.image continuous_fst
  have hsupport : tsupport V ⊆ Prod.fst '' tsupport S.V := by
    apply closure_minimal ?_ hcproj.isClosed
    intro x hx
    exact ⟨(x,0),subset_closure hx,rfl⟩
  refine ⟨V,hV,hcproj.of_isClosed_subset (isClosed_tsupport V) hsupport,?_,?_,?_,?_⟩
  · intro x hx
    exact S.rate (x,0) ⟨hx,mem_singleton 0⟩
  · intro x
    exact S.rate_bounds (x,0)
  · intro x hx
    exact S.tangent_ends (x,0) hx
  · intro x hx
    exact S.nonzero (x,0) ⟨hx,mem_singleton 0⟩

end Poincare4D.ActualNativeRegularSlabProducts
