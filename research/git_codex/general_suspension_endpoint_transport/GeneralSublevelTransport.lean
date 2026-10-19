import GeneralEndpointHomeomorph
import ScalarBandSign

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeJointSuspension
open ProperCobordism NativeComparisonTransport NativeSuspensionFlow
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P} {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε:ℝ}
  {C:GeneralComparisonSuspension U H ε}

/-- Actual sign preservation for arbitrary smooth H. Active trajectories
use their proved unit parameter speed; off-active trajectories are spatially
fixed, and the cutoff-one property prevents H from entering the zero band.
No global unit parameter velocity or affine parameter formula is assumed. -/
theorem GeneralSuspensionDynamics.forward_sublevel_iff
    (F:GeneralSuspensionDynamics U C) (x:CappedCylinder (U:Set P)) :
    H (x,0) ≤ 0 ↔ H (F.forward x,1) ≤ 0 := by
  have hL : 0 < 2*ε := mul_pos (by norm_num) C.positive
  by_cases hx : x ∈ C.active
  · have hd (u:ℝ) := hasDerivAt_df_comp_integralCurve H C.H_smooth C.Z
      (F.solves (x,0)) u
    have hz : ∀u∈Icc (0:ℝ) 1, |H (F.flow (x,0) u)| ≤ 2*ε →
        deriv (fun t => H (F.flow (x,0) t)) u = 0 := by
      intro u hu hb
      change deriv (H ∘ F.flow (x,0)) u = 0
      rw [(hd u).deriv]
      exact C.level_rate_zero _ hb (F.time_forward_bounds x hu)
    have hh := scalar_sublevel_iff_of_band_derivative
      (fun u => (hd u).differentiableAt) hL hz
    have h1 : F.flow (x,0) 1 = (F.forward x,1) :=
      Prod.ext rfl (F.time_forward x hx (by norm_num))
    change H (F.flow (x,0) 0) ≤ 0 ↔ H (F.flow (x,0) 1) ≤ 0 at hh
    rw [F.initial,h1] at hh
    exact hh
  · have hf : F.forward x = x := F.spatial_stationary_outside x hx 0 1
    rw [hf]
    apply scalar_sublevel_iff_of_band_derivative (f := fun u => H (x,u))
      (fun u => (parameterDerivative_hasDerivAt nativeModel H C.H_smooth (x,u)).differentiableAt) hL
    intro u hu hband
    have hχ := C.χ_one (x,u) hband hu
    have hmem : (x,u) ∈ tsupport C.χ :=
      subset_closure (by rw [mem_support,hχ]; exact one_ne_zero)
    have hxA : x ∈ C.active := by
      rw [C.active_eq]
      exact ⟨(x,u),hmem,rfl⟩
    exact (hx hxA).elim

/-- The actual complete native dynamics are constructed from S, not supplied
as a flow certificate by the caller. -/
def GeneralComparisonSuspension.dynamics (S : GeneralComparisonSuspension U H ε) :
    GeneralSuspensionDynamics U S :=
  Classical.choice (exists_general_suspension_dynamics U S)

/-- Genuine ambient endpoint homeomorphism of the ORIGINAL capped W, produced
from S alone. The inverse uses the actual flow from parameter one backwards. -/
def GeneralComparisonSuspension.endpointHomeomorph (S : GeneralComparisonSuspension U H ε) :
    CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P) :=
  S.dynamics.endpointHomeomorph

@[simp] theorem GeneralComparisonSuspension.endpointHomeomorph_point
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    S.endpointHomeomorph x = (S.dynamics.flow (x,0) 1).1 := rfl

@[simp] theorem GeneralComparisonSuspension.endpointHomeomorph_inverse_point
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    S.endpointHomeomorph.symm x = (S.dynamics.flow (x,1) (-1)).1 := rfl

theorem GeneralComparisonSuspension.endpointHomeomorph_ends
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    (S.endpointHomeomorph x ∈ range (bottom (U:Set P)) ↔ x ∈ range (bottom (U:Set P))) ∧
    (S.endpointHomeomorph x ∈ range (top (U:Set P)) ↔ x ∈ range (top (U:Set P))) :=
  S.dynamics.endpoint_ends x

theorem GeneralComparisonSuspension.endpointHomeomorph_inverse_ends
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    (S.endpointHomeomorph.symm x ∈ range (bottom (U:Set P)) ↔ x ∈ range (bottom (U:Set P))) ∧
    (S.endpointHomeomorph.symm x ∈ range (top (U:Set P)) ↔ x ∈ range (top (U:Set P))) :=
  S.dynamics.ends (x,1) (-1)

theorem GeneralComparisonSuspension.endpoint_sublevel_iff
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    H (S.endpointHomeomorph x,1) ≤ 0 ↔ H (x,0) ≤ 0 :=
  (S.dynamics.forward_sublevel_iff x).symm

/-- Literal zero sublevel homeomorphism for the two parameter endpoints of
arbitrary H. No single-critical-point or rounded-model identity is assumed. -/
def GeneralComparisonSuspension.sublevelHomeomorph (S : GeneralComparisonSuspension U H ε) :
    {x : CappedCylinder (U:Set P) | H (x,0) ≤ 0} ≃ₜ
      {x : CappedCylinder (U:Set P) | H (x,1) ≤ 0} :=
  S.endpointHomeomorph.subtype (fun x => (S.endpoint_sublevel_iff x).symm)

@[simp] theorem GeneralComparisonSuspension.sublevelHomeomorph_point
    (S : GeneralComparisonSuspension U H ε)
    (x : {x : CappedCylinder (U:Set P) | H (x,0) ≤ 0}) :
    (S.sublevelHomeomorph x).val = (S.dynamics.flow (x.val,0) 1).1 := rfl

@[simp] theorem GeneralComparisonSuspension.sublevelHomeomorph_inverse_point
    (S : GeneralComparisonSuspension U H ε)
    (x : {x : CappedCylinder (U:Set P) | H (x,1) ≤ 0}) :
    (S.sublevelHomeomorph.symm x).val = (S.dynamics.flow (x.val,1) (-1)).1 := rfl

end Poincare4D.NativeJointSuspension

#print axioms Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.endpointHomeomorph
#print axioms Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.endpoint_sublevel_iff
#print axioms Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.sublevelHomeomorph
