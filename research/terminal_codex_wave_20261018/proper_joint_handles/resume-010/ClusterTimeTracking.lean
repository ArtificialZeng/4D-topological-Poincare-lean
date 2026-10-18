import ClusterScalarTraces

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeFiniteClusterFlow
open NativeFiniteCluster NativeSuspensionFlow ProperJointHandles
open ProperCobordism NativeComparisonTransport NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
open DifferentialGeometry.Analysis.ODE
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P}
variable {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {u v c:ℝ} {N:Set (CappedCylinder (U:Set P))}
  {JH:JointFamily U g f₀ f₁ u v N} {T:ClusterScales U JH c}
  {C:ClusterSuspension U T}

omit [T2Space P] in
theorem ClusterDynamics.time_derivative (F:ClusterDynamics U C)
    (z:CappedCylinder (U:Set P)×ℝ) (t:ℝ) :
    HasDerivAt (fun u=>(F.flow z u).2) (C.Z (F.flow z t)).2 t := by
  have h := hasDerivAt_df_comp_integralCurve (I:=suspensionModel) Prod.snd
    contMDiff_snd C.Z (F.solves z) t
  rw [mfderiv_snd] at h
  exact h

omit [T2Space P] in
private theorem time_monotonicity (F:ClusterDynamics U C)
    (z:CappedCylinder (U:Set P)×ℝ) :
    Monotone (fun u=>(F.flow z u).2) ∧ Antitone (fun u=>(F.flow z u).2-u) := by
  constructor
  · exact monotone_of_deriv_nonneg (fun u=>(F.time_derivative z u).differentiableAt)
      (fun u=>by rw [(F.time_derivative z u).deriv]; exact (C.time_bounds _).1)
  · apply antitone_of_deriv_nonpos
      (fun u=>((F.time_derivative z u).sub (hasDerivAt_id u)).differentiableAt)
    intro u
    rw [((F.time_derivative z u).sub (hasDerivAt_id u)).deriv]
    linarith [(C.time_bounds (F.flow z u)).2]

omit [T2Space P] in
/-- Parameter confinement is derived from the actual global velocity bounds. -/
theorem ClusterDynamics.time_forward_bounds (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) {t:ℝ} (ht:t∈Icc 0 1) :
    (F.flow (x,0) t).2∈Icc (0:ℝ) 1 := by
  obtain ⟨hm,ha⟩ := time_monotonicity F (x,0)
  have hlo := hm ht.1
  have hhi := ha ht.1
  dsimp only at hlo hhi
  rw [F.initial] at hlo hhi
  dsimp only at hlo hhi
  constructor <;> linarith [ht.2]

omit [T2Space P] in
theorem ClusterDynamics.time_backward_bounds (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) {t:ℝ} (ht:t∈Icc (-1) 0) :
    (F.flow (x,1) t).2∈Icc (0:ℝ) 1 := by
  obtain ⟨hm,ha⟩ := time_monotonicity F (x,1)
  have hhi := hm ht.2
  have hlo := ha ht.2
  dsimp only at hlo hhi
  rw [F.initial] at hlo hhi
  dsimp only at hlo hhi
  constructor <;> linarith [ht.1]

/-- Actual unit speed throughout the active forward segment. -/
theorem ClusterDynamics.time_forward (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) (hx:x∈C.active) {t:ℝ} (ht:t∈Icc 0 1) :
    (F.flow (x,0) t).2=t := by
  have hd : ∀u∈Icc (0:ℝ) 1,HasDerivAt (fun v=>(F.flow (x,0) v).2) 1 u := by
    intro u hu
    exact (F.time_derivative (x,0) u).congr_deriv
      (C.time_unit_active _ ((F.active_iff (x,0) u).mpr hx) (F.time_forward_bounds x hu))
  exact eq_of_has_deriv_right_eq (f':=fun _=>1)
    (fun u hu=>(hd u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u _=>(hasDerivAt_id u).hasDerivWithinAt)
    ((F.solves (x,0)).continuous.snd.continuousOn) continuousOn_id
    (by rw [F.initial]; rfl) t ht

/-- Actual unit speed on the active backward segment, proved from its
own confinement, not from an assumed endpoint inverse. -/
theorem ClusterDynamics.time_backward (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) (hx:x∈C.active) {t:ℝ} (ht:t∈Icc (-1) 0) :
    (F.flow (x,1) t).2=1+t := by
  have hd : ∀u∈Icc (-1:ℝ) 0,HasDerivAt (fun v=>(F.flow (x,1) v).2-v) 0 u := by
    intro u hu
    have hr := (F.time_derivative (x,1) u).congr_deriv
      (C.time_unit_active _ ((F.active_iff (x,1) u).mpr hx) (F.time_backward_bounds x hu))
    have hh := hr.sub (hasDerivAt_id u)
    rw [sub_self] at hh
    exact hh
  have he := eq_of_has_deriv_right_eq (f:=fun v=>(F.flow (x,1) v).2-v)
    (g:=fun _=>(F.flow (x,1) (-1)).2-(-1)) (f':=fun _=>0)
    (fun u hu=>(hd u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u _=>(hasDerivAt_const u _).hasDerivWithinAt)
    (((F.solves (x,1)).continuous.snd.sub continuous_id).continuousOn)
    continuousOn_const rfl
  have he0 := he 0 (by norm_num : (0:ℝ)∈Icc (-1) 0)
  have het := he t ht
  rw [F.initial] at he0
  dsimp only at he0
  linarith
end Poincare4D.NativeFiniteClusterFlow
