import CappedNativeInvariance
import CappedNativeEndDependence

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeFlow
open ProperCobordism BoundaryCompatibleSeed RegularSlabFields DifferentialGeometry.Topology.Morse
variable {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- The proved native local geometry, with each actual end kept separate.
The joint parameter neighborhoods in the last two clauses lie in P and U;
this predicate makes NO assertion of joint dependence across the boundary. -/
def HasNativeLocalDynamics
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z) : Prop :=
  (∀z,∃γ:ℝ→CappedCylinder (U:Set P),γ 0=z ∧ IsMIntegralCurveAt γ V 0) ∧
  (∀γ δ:ℝ→CappedCylinder (U:Set P),∀t:ℝ,
    IsMIntegralCurveAt γ V t→IsMIntegralCurveAt δ V t→γ t=δ t→γ =ᶠ[𝓝 t] δ) ∧
  (∀γ:ℝ→CappedCylinder (U:Set P),∀a b s t:ℝ,
    IsMIntegralCurveOn γ V (Ioo a b)→s∈Ioo a b→t∈Ioo a b→
    (γ s∈range (bottom (U:Set P)) ↔ γ t∈range (bottom (U:Set P))) ∧
    (γ s∈range (top (U:Set P)) ↔ γ t∈range (top (U:Set P))) ∧
    (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (γ s) ↔ ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (γ t)) ∧
    (γ s∈tsupport V ↔ γ t∈tsupport V)) ∧
  (∀p:P,∃O:Set P,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧ ∃Φ:P→ℝ→CappedCylinder (U:Set P),
    (∀x∈O,Φ x 0=bottom (U:Set P) x) ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euclidean4))) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      (fun q:ℝ×P=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
    (∀x∈O,∀t∈Ioo (-T) T,HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (Φ x) t
      ((1:ℝ→L[ℝ]ℝ).smulRight (V (Φ x t)))) ∧
    ∀x t,Φ x t∈range (bottom (U:Set P))) ∧
  (∀p:U,∃O:Set U,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧ ∃Φ:U→ℝ→CappedCylinder (U:Set P),
    (∀x∈O,Φ x 0=top (U:Set P) x) ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euclidean4))) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      (fun q:ℝ×U=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
    (∀x∈O,∀t∈Ioo (-T) T,HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (Φ x) t
      ((1:ℝ→L[ℝ]ℝ).smulRight (V (Φ x t)))) ∧
    ∀x t,Φ x t∈range (top (U:Set P)))

/-- All local curve and preservation inputs are proved from the original
native smoothness and the single original height-tangency equation. -/
theorem has_native_local_dynamics
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent ∞ (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) : HasNativeLocalDynamics U V := by
  have hv1:=hV.of_le (by simp : (1:WithTop ℕ∞)≤∞)
  refine ⟨exists_capped_integralCurveAt U V hV htan,?_,?_,
    exists_bottom_joint_integralCurves U V hV htan,
    exists_top_joint_integralCurves U V hV htan⟩
  · intro γ δ t hγ hδ he
    exact integralCurveAt_eventuallyEq hv1.contMDiffAt hγ hδ he
  · intro γ a b s t hγ hs ht
    have he:=capped_integralCurveOn_end_iff U V hV htan hγ hs ht
    exact ⟨he.1,he.2,capped_integralCurveOn_interior_iff U V hV htan hγ hs ht,
      integralCurveOn_Ioo_tsupport_iff hv1 hγ hs ht⟩

/-- The SAME entire-slab field, retaining every frozen field condition and
adding proved local dynamics on its literal native W. -/
def HasNativeRegularSlabDynamics (g:CappedCylinder (U:Set P)→ℝ) (a b:ℝ) : Prop :=
  ∃V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z,
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent ∞ (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)) ∧
    IsCompact (tsupport V) ∧
    (∀z,g z∈Icc a b→NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))=-1) ∧
    (∀z,-1≤NormedSpace.fromTangentSpace (g z) (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z)) ∧
      NormedSpace.fromTangentSpace (g z) (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))≤0) ∧
    TangentToEnds U V ∧ (∀z,g z∈Icc a b→V z≠0) ∧ HasNativeLocalDynamics U V

/-- Concrete immediate consumer of the frozen actual whole-slab field.
No curve, flow, product, or extra smoothing/extension hypothesis is added. -/
theorem has_native_regular_slab_dynamics {g:CappedCylinder (U:Set P)→ℝ} {a b:ℝ}
    (hfield:HasNativeRegularSlabField U g a b) : HasNativeRegularSlabDynamics U g a b := by
  obtain ⟨V,hV,hcompact,hrate,hbounds,htan,hnonzero⟩:=hfield
  exact ⟨V,hV,hcompact,hrate,hbounds,htan,hnonzero,has_native_local_dynamics U V hV htan⟩

/-- Every original regular band has its proved native local dynamics. -/
def HasAllNativeRegularSlabDynamics (g:CappedCylinder (U:Set P)→ℝ) (f₀:P→ℝ) (f₁:U→ℝ) : Prop :=
  ∀a b:ℝ,a<b→
    (∀z,g z∈Icc a b→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z)→
    (∀p,f₀ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)→
    (∀p,f₁ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p)→
    HasNativeRegularSlabDynamics U g a b

end Poincare4D.NativeFlow
