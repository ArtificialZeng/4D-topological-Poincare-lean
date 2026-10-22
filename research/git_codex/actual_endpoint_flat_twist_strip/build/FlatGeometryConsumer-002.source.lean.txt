import FlatGeometry
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip
/-- Re-expanded raw CP1 consumer, with no geometry success premise. -/
theorem geometry_raw_consumer :
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    ContDiff ℝ ∞ flatStrip ∧ Injective flatStrip ∧
    (∀ p, Injective (fderiv ℝ flatStrip p)) ∧
    EqOn flatStrip baseline {p | p.1<1/4 ∨ 3/4<p.1} ∧
    (∀ u, flatStrip (u,0)=![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ flatStrip (u,0) (a,0)=![a,0,0,0]) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤1 →
      (flatStrip (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
    flatStrip (τ,1/2)=![τ,1/2,0,0] ∧
    (∀ a b, fderiv ℝ flatNormal (τ,1/2) (a,b)=(-Real.pi*deriv flatTime τ*a,b/2)) ∧
    Bijective (fderiv ℝ flatNormal (τ,1/2)) ∧
    (∀ u, fderiv ℝ flatNormal (u,0) (0,1)=
      (Real.cos (angle u),-Real.sin (angle u)/2)) ∧
    flatStrip (τ,1)≠baseline (τ,1) := endpointFlatStripTarget_holds
end Poincare4D.EndpointFlatTwistStrip
