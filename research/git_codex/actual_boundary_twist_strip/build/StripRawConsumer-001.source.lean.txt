import StripBoundaryGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip

/-- Exact fully expanded raw consumer of the ACTUAL root-specified formula.
There is no input immersion, incidence or transverse-point certificate. -/
theorem exact_raw_consumer :
  ContDiff ℝ ∞ stripModel ∧ Injective stripModel ∧
  (∀ p, Injective (fderiv ℝ stripModel p)) ∧
  (∀ (p w : Plane), fderiv ℝ stripModel p w =
    ![w.1,2*Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+Real.sin (2*Real.pi*p.1)*w.2,
      -2*Real.pi*p.2*Real.sin (2*Real.pi*p.1)*w.1+Real.cos (2*Real.pi*p.1)*w.2,
      -Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+(2*p.2-Real.sin (2*Real.pi*p.1)/2)*w.2]) ∧
  (∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 →
    (stripModel (u,v)∈sheet ↔ v=0 ∨ (u=1/4 ∧ v=1/2))) ∧
  stripModel pCross=![1/4,1/2,0,0] ∧
  (∀ a b : ℝ, fderiv ℝ normalModel pCross (a,b)=(-Real.pi*a,b/2)) ∧
  Bijective (fderiv ℝ normalModel pCross) ∧
  (∀ u : ℝ, stripModel (u,0)=![u,0,0,0]) ∧
  (∀ v : ℝ, stripModel (0,v)=baseline (0,v) ∧ stripModel (1,v)=baseline (1,v)) ∧
  (∀ u : ℝ, fderiv ℝ normalModel (u,0) (0,1)=
    (Real.cos (2*Real.pi*u),-Real.sin (2*Real.pi*u)/2)) ∧
  (∀ u : ℝ, fderiv ℝ normalModel (u,0) (0,1)≠0) ∧
  (∀ v : ℝ, (fderiv ℝ stripModel (0,v) (1,0)) 1=2*Real.pi*v ∧
    (fderiv ℝ stripModel (1,v) (1,0)) 1=2*Real.pi*v) ∧
  (∀ p w : Plane, (fderiv ℝ baseline p w) 1=0) ∧
  stripModel (1/4,1)≠baseline (1/4,1) := stripRawTarget_holds

theorem actual_unique_transverse_parameter (u v : ℝ)
    (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1) :
    (stripModel (u,v)∈sheet ↔ (u,v)=pCross) ∧
    (∀ a b : ℝ, fderiv ℝ normalModel pCross (a,b)=(-Real.pi*a,b/2)) ∧
    Bijective (fderiv ℝ normalModel pCross) :=
  ⟨unique_interior_incidence u v hu hv,crossing_normal_derivative,crossing_normal_bijective⟩

/-- A literal obstruction to treating vertical value agreement as an open
smooth gluing germ. The derivative discrepancy forces genuine germ failure. -/
theorem vertical_no_germ (v : ℝ) (hv : v≠0) :
    ¬(stripModel=ᶠ[𝓝 (0,v)] baseline) := by
  intro h
  exact vertical_derivative_mismatch v hv (congrArg (fun D : Plane→L[ℝ] Four=>D (1,0)) h.fderiv_eq)

theorem right_vertical_no_germ (v : ℝ) (hv : v≠0) :
    ¬(stripModel=ᶠ[𝓝 (1,v)] baseline) := by
  intro h
  have he := congrArg (fun D : Plane→L[ℝ] Four=>(D (1,0)) 1) h.fderiv_eq
  rw [(vertical_u_derivative v).2,baseline_second_derivative] at he
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hv) he

end Poincare4D.ActualBoundaryTwistStrip
