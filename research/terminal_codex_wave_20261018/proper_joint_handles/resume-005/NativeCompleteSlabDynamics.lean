import CappedNativeCompleteness

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryFlow
open ProperCobordism BoundaryCompatibleSeed RegularSlabFields NativeFlow
open DifferentialGeometry.Topology.Morse
variable {P:Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U:Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Same original slab, g and normalized field V, retaining EVERY frozen
field condition and native local dynamics, and adding proved completeness. -/
def HasNativeRegularSlabCompleteDynamics (g:CappedCylinder (U:Set P)→ℝ) (a b:ℝ) : Prop :=
  ∃V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z,
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent ∞ (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)) ∧
    IsCompact (tsupport V) ∧
    (∀z,g z∈Icc a b→NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))=-1) ∧
    (∀z,-1≤NormedSpace.fromTangentSpace (g z) (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z)) ∧
      NormedSpace.fromTangentSpace (g z) (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))≤0) ∧
    TangentToEnds U V ∧ (∀z,g z∈Icc a b→V z≠0) ∧ HasNativeLocalDynamics U V ∧ HasNativeCompleteSolutionFamily U V

/-- Concrete immediate consumer of the frozen actual whole-slab field.
No curve, flow, product, or extra smoothing/extension hypothesis is added. -/
theorem has_native_regular_slab_complete_dynamics {g:CappedCylinder (U:Set P)→ℝ} {a b:ℝ}
    (hfield:HasNativeRegularSlabField U g a b) : HasNativeRegularSlabCompleteDynamics U g a b := by
  obtain ⟨V,hV,hcompact,hrate,hbounds,htan,hnonzero⟩:=hfield
  exact ⟨V,hV,hcompact,hrate,hbounds,htan,hnonzero,has_native_local_dynamics U V hV htan,
    exists_capped_complete_solution_family U V hV htan hcompact⟩

/-- The actual producer applies to every original band regular in all
three original strata. No extra chart, flow or smoothing hypothesis. -/
def HasAllNativeRegularSlabCompleteDynamics (g:CappedCylinder (U:Set P)→ℝ) (f₀:P→ℝ) (f₁:U→ℝ) : Prop :=
  ∀a b:ℝ,a<b→
    (∀z,g z∈Icc a b→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z)→
    (∀p,f₀ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)→
    (∀p,f₁ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p)→
    HasNativeRegularSlabCompleteDynamics U g a b

end Poincare4D.NativeBoundaryFlow
