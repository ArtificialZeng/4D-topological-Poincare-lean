import SuspensionEndpointHomeomorph
import ScalarBandSign

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open ProperCobordism NativeComparisonTransport NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P}
variable {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {k:ℕ} {hk:k≤5} {c a:ℝ} {D:MorseChart 5 k hk c fiveModel g}
  {S:Set (CappedCylinder (U:Set P))} {T:InteriorRounding U g f₀ f₁ D S a}
  {C:ComparisonSuspension U T}

/-- Along the actual suspension, the comparison cannot change sign. This
uses the proved thin-strip rate only when the trajectory enters that strip;
no trajectory confinement in the thin strip is assumed. -/
theorem SuspensionDynamics.forward_comparison_sign (F:SuspensionDynamics U C)
    (x:CappedCylinder (U:Set P)) :
    comparisonFamily (roundingChart D) T.q 0 x≤0 ↔
      comparisonFamily (roundingChart D) T.q 1 (F.forward x)≤0 := by
  have hL : 0<2*T.q.τ := mul_pos (by norm_num) T.q.τ_pos
  by_cases hx:x∈C.active
  · let B : CappedCylinder (U:Set P)×ℝ→ℝ :=
      fun z=>comparisonFamily (roundingChart D) T.q z.2 z.1
    have hd (u:ℝ) := hasDerivAt_df_comp_integralCurve B T.native_family_smooth C.Z
      (F.solves (x,0)) u
    have hz : ∀u∈Icc (0:ℝ) 1,|B (F.flow (x,0) u)|≤2*T.q.τ →
        deriv (fun t=>B (F.flow (x,0) t)) u=0 := by
      intro u hu hb
      change deriv (B ∘ F.flow (x,0)) u=0
      rw [(hd u).deriv]
      exact C.level_rate_zero _ hb (F.time_forward_bounds x hu)
    have hh := scalar_sublevel_iff_of_band_derivative
      (fun u=>(hd u).differentiableAt) hL hz
    have h1 : F.flow (x,0) 1=(F.forward x,1) :=
      Prod.ext rfl (F.time_forward x hx (by norm_num))
    change B (F.flow (x,0) 0)≤0 ↔ B (F.flow (x,0) 1)≤0 at hh
    rw [F.initial,h1] at hh
    exact hh
  · have hf : F.forward x=x := F.spatial_stationary_outside x hx 0 1
    rw [hf]
    apply scalar_sublevel_iff_of_band_derivative
      (fun u=>(comparison_parameter_derivative U (roundingChart D) T.q x u).differentiableAt) hL
    intro u hu hband
    have hχ := C.χ_one (x,u) hband hu
    have hmem : (x,u)∈tsupport C.χ := subset_closure (by rw [mem_support,hχ]; exact one_ne_zero)
    have hxA : x∈C.active := by rw [C.active_eq]; exact ⟨(x,u),hmem,rfl⟩
    exact (hx hxA).elim

/-- Actual original upper-sublevel equivalence for every original point. -/
theorem SuspensionDynamics.rounded_upper_iff (F:SuspensionDynamics U C)
    (x:CappedCylinder (U:Set P)) :
    roundedFunction (roundingChart D) T.q x≤c ↔ g (F.endpointHomeomorph x)≤c+T.q.ε := by
  have hh := F.forward_comparison_sign x
  dsimp only [comparisonFamily] at hh
  simp only [sub_zero,one_mul,zero_mul,zero_add,sub_self,add_zero] at hh
  change roundedFunction (roundingChart D) T.q x≤c ↔ g (F.forward x)≤c+T.q.ε
  constructor <;> intro h
  · have hp := hh.mp (by linarith)
    linarith
  · apply (sub_nonpos.mp)
    exact hh.mpr (by linarith)

/-- The genuine rounded-to-ORIGINAL-upper homeomorphism, induced by the
constructed ambient endpoint homeomorphism on the same W. -/
def SuspensionDynamics.roundedToOriginalUpper (F:SuspensionDynamics U C) :
    SublevelSpace (roundedFunction (roundingChart D) T.q) c ≃ₜ SublevelSpace g (c+T.q.ε) :=
  F.endpointHomeomorph.subtype F.rounded_upper_iff

@[simp] theorem SuspensionDynamics.roundedToOriginalUpper_point (F:SuspensionDynamics U C)
    (x:SublevelSpace (roundedFunction (roundingChart D) T.q) c) :
    (F.roundedToOriginalUpper x).val=(F.flow (x.val,0) 1).1 := rfl

@[simp] theorem SuspensionDynamics.roundedToOriginalUpper_inverse_point (F:SuspensionDynamics U C)
    (x:SublevelSpace g (c+T.q.ε)) :
    (F.roundedToOriginalUpper.symm x).val=(F.flow (x.val,1) (-1)).1 := rfl

theorem SuspensionDynamics.roundedToOriginalUpper_ends (F:SuspensionDynamics U C)
    (x:SublevelSpace (roundedFunction (roundingChart D) T.q) c) :
    ((F.roundedToOriginalUpper x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((F.roundedToOriginalUpper x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P))) :=
  F.endpoint_ends x.val

theorem SuspensionDynamics.roundedToOriginalUpper_deep (F:SuspensionDynamics U C)
    (x:SublevelSpace (roundedFunction (roundingChart D) T.q) c)
    (hx:g x.val≤c-T.q.ε-(T.q.r^2+T.q.δ)/2) :
    (F.roundedToOriginalUpper x).val=x.val := (F.endpoint_deep x.val hx).1

theorem SuspensionDynamics.roundedToOriginalUpper_inverse_ends (F:SuspensionDynamics U C)
    (x:SublevelSpace g (c+T.q.ε)) :
    ((F.roundedToOriginalUpper.symm x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((F.roundedToOriginalUpper.symm x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P))) :=
  F.ends (x.val,1) (-1)

theorem SuspensionDynamics.roundedToOriginalUpper_inverse_deep (F:SuspensionDynamics U C)
    (x:SublevelSpace g (c+T.q.ε))
    (hx:g x.val≤c-T.q.ε-(T.q.r^2+T.q.δ)/2) :
    (F.roundedToOriginalUpper.symm x).val=x.val := (F.endpoint_deep x.val hx).2

/-- The actual zero-handle witness survives transport to the original upper
sublevel. No inhabited critical stratum or target is assumed. -/
theorem SuspensionDynamics.originalUpper_nonempty (F:SuspensionDynamics U C) :
    Nonempty (SublevelSpace g (c+T.q.ε)) := by
  obtain ⟨x⟩ := T.rounded_nonempty
  exact ⟨F.roundedToOriginalUpper x⟩

end Poincare4D.NativeSuspensionFlow
