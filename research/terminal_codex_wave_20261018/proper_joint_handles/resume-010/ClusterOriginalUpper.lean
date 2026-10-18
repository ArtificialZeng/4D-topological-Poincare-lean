import ClusterEndpointHomeomorph
import ScalarBandSign

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeFiniteClusterFlow
open NativeFiniteCluster NativeSuspensionFlow ProperJointHandles
open ProperCobordism NativeComparisonTransport NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P}
variable {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {u v c:ℝ} {N:Set (CappedCylinder (U:Set P))}
  {JH:JointFamily U g f₀ f₁ u v N} {T:ClusterScales U JH c}
  {C:ClusterSuspension U T}

/-- Along the actual suspension, the comparison cannot change sign. This
uses the proved thin-strip rate only when the trajectory enters that strip;
no trajectory confinement in the thin strip is assumed. -/
theorem ClusterDynamics.forward_comparison_sign (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) :
    T.family 0 x≤0 ↔
      T.family 1 (F.forward x)≤0 := by
  have hL : 0<2*(T.b/200) := mul_pos (by norm_num) (by have hb:=T.b_pos; positivity)
  by_cases hx:x∈C.active
  · let B : CappedCylinder (U:Set P)×ℝ→ℝ :=
      fun z=>T.family z.2 z.1
    have hd (u:ℝ) := hasDerivAt_df_comp_integralCurve B C.family_smooth C.Z
      (F.solves (x,0)) u
    have hz : ∀u∈Icc (0:ℝ) 1,|B (F.flow (x,0) u)|≤2*(T.b/200) →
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
      (fun u=>(T.parameter_derivative U x u).differentiableAt) hL
    intro u hu hband
    have hχ := C.χ_one (x,u) hband hu
    have hmem : (x,u)∈tsupport C.χ := subset_closure (by rw [mem_support,hχ]; exact one_ne_zero)
    have hxA : x∈C.active := by rw [C.active_eq]; exact ⟨(x,u),hmem,rfl⟩
    exact (hx hxA).elim

/-- Actual original upper-sublevel equivalence for every original point. -/
theorem ClusterDynamics.rounded_upper_iff (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) :
    T.rounded x≤c ↔ g (F.endpointHomeomorph x)≤c+(T.b/4) := by
  have hh := F.forward_comparison_sign x
  dsimp only [ClusterScales.family] at hh
  simp only [sub_zero,one_mul,zero_mul,zero_add,sub_self,add_zero] at hh
  change T.rounded x≤c ↔ g (F.forward x)≤c+(T.b/4)
  constructor <;> intro h
  · have hp := hh.mp (by linarith)
    linarith
  · apply (sub_nonpos.mp)
    exact hh.mpr (by linarith)

/-- The genuine rounded-to-ORIGINAL-upper homeomorphism, induced by the
constructed ambient endpoint homeomorphism on the same W. -/
def ClusterDynamics.roundedToOriginalUpper (F:ClusterDynamics U C) :
    SublevelSpace (T.rounded) c ≃ₜ SublevelSpace g (c+(T.b/4)) :=
  F.endpointHomeomorph.subtype F.rounded_upper_iff

@[simp] theorem ClusterDynamics.roundedToOriginalUpper_point (F:ClusterDynamics U C)
    (x:SublevelSpace (T.rounded) c) :
    (F.roundedToOriginalUpper x).val=(F.flow (x.val,0) 1).1 := rfl

@[simp] theorem ClusterDynamics.roundedToOriginalUpper_inverse_point (F:ClusterDynamics U C)
    (x:SublevelSpace g (c+(T.b/4))) :
    (F.roundedToOriginalUpper.symm x).val=(F.flow (x.val,1) (-1)).1 := rfl

theorem ClusterDynamics.roundedToOriginalUpper_ends (F:ClusterDynamics U C)
    (x:SublevelSpace (T.rounded) c) :
    ((F.roundedToOriginalUpper x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((F.roundedToOriginalUpper x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P))) :=
  F.endpoint_ends x.val

theorem ClusterDynamics.roundedToOriginalUpper_deep (F:ClusterDynamics U C)
    (x:SublevelSpace (T.rounded) c)
    (hx:g x.val≤c-(T.b/4)-((Real.sqrt T.b/2)^2+(T.b/20))/2) :
    (F.roundedToOriginalUpper x).val=x.val := (F.endpoint_deep x.val hx).1

theorem ClusterDynamics.roundedToOriginalUpper_inverse_ends (F:ClusterDynamics U C)
    (x:SublevelSpace g (c+(T.b/4))) :
    ((F.roundedToOriginalUpper.symm x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((F.roundedToOriginalUpper.symm x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P))) :=
  F.ends (x.val,1) (-1)

theorem ClusterDynamics.roundedToOriginalUpper_inverse_deep (F:ClusterDynamics U C)
    (x:SublevelSpace g (c+(T.b/4)))
    (hx:g x.val≤c-(T.b/4)-((Real.sqrt T.b/2)^2+(T.b/20))/2) :
    (F.roundedToOriginalUpper.symm x).val=x.val := (F.endpoint_deep x.val hx).2

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- A genuine original selected critical point witnesses nonemptiness of
both targets. It is not supplied by an assumed crossing or an empty family. -/
theorem cluster_originalUpper_nonempty (T:ClusterScales U JH c)
    (p:LevelCluster U g u v c) : Nonempty (SublevelSpace g (c+T.b/4)) := by
  refine ⟨⟨p.val.val,?_⟩⟩
  change g p.val.val≤c+T.b/4
  rw [p.property]
  linarith [T.b_pos]

theorem ClusterDynamics.rounded_nonempty (F:ClusterDynamics U C)
    (p:LevelCluster U g u v c) : Nonempty (SublevelSpace T.rounded c) := by
  obtain ⟨x⟩ := cluster_originalUpper_nonempty T p
  exact ⟨F.roundedToOriginalUpper.symm x⟩

end Poincare4D.NativeFiniteClusterFlow
