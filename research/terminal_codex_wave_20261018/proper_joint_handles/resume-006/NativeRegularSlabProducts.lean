import NativeSlabHomeomorph

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeRegularSlabProduct
open ProperCobordism BoundaryCompatibleSeed RegularSlabFields NativeFlow NativeBoundaryFlow
open DifferentialGeometry.Topology.Morse
variable {P:Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U:Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- All original field/dynamics properties are retained for the identical V;
the new final factor records the actual level-preserving entire-slab product. -/
def HasNativeRegularSlabProduct (g:CappedCylinder (U:Set P)→ℝ) (a b:ℝ) : Prop :=
  ∃V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z,
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent ∞ (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)) ∧
    IsCompact (tsupport V) ∧
    (∀z,g z∈Icc a b→NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))=-1) ∧
    (∀z,-1≤NormedSpace.fromTangentSpace (g z) (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z)) ∧
      NormedSpace.fromTangentSpace (g z) (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))≤0) ∧
    TangentToEnds U V ∧ (∀z,g z∈Icc a b→V z≠0) ∧ HasNativeLocalDynamics U V ∧ HasNativeCompleteSolutionFamily U V ∧ NativeSlabProductRealization U g V a b

omit [T2Space P] in
/-- The SAME existing compact whole-slab field and complete family are
consumed to construct the ENTIRE original slab homeomorphism. -/
theorem has_native_regular_slab_product
    {g:CappedCylinder (U:Set P)→ℝ} {a b:ℝ}
    (hg:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hab:a<b) (hcomplete:HasNativeRegularSlabCompleteDynamics U g a b) :
    HasNativeRegularSlabProduct U g a b := by
  obtain ⟨V,hV,hcompact,hrate,hbounds,htan,hnonzero,hlocal,hfamily⟩:=hcomplete
  exact ⟨V,hV,hcompact,hrate,hbounds,htan,hnonzero,hlocal,hfamily,
    native_slab_product_of_complete_family U g hg V hab hcompact hrate hbounds hfamily⟩

def HasAllNativeRegularSlabProducts (g:CappedCylinder (U:Set P)→ℝ) (f₀:P→ℝ) (f₁:U→ℝ) : Prop :=
  ∀a b:ℝ,a<b→
    (∀z,g z∈Icc a b→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z)→
    (∀p,f₀ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)→
    (∀p,f₁ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p)→
    HasNativeRegularSlabProduct U g a b

end Poincare4D.NativeRegularSlabProduct
