import ConstructedCellLevelTraceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualConstructedCellLevelTrace

open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport NativeJointSuspension NativeSuspensionFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

section Generic

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

/-- The SAME actual suspension endpoint preserves the entire zero level in
both directions. Active trajectories use the existing scalar zero-band
theorem; off-active zero values would contradict the actual cutoff-one law. -/
theorem endpoint_zero_iff (S : GeneralComparisonSuspension U H ε)
    (x : CappedCylinder (U : Set P)) :
    H (S.endpointHomeomorph x,1)=0 ↔ H (x,0)=0 := by
  let F := S.dynamics
  change H (F.forward x,1)=0 ↔ H (x,0)=0
  have hL : 0 < 2*ε := mul_pos (by norm_num) S.positive
  by_cases hx : x ∈ S.active
  · have hd (u : ℝ) := hasDerivAt_df_comp_integralCurve H S.H_smooth S.Z
      (F.solves (x,0)) u
    have hz : ∀u∈Icc (0 : ℝ) 1, |H (F.flow (x,0) u)| ≤ 2*ε →
        deriv (fun t => H (F.flow (x,0) t)) u=0 := by
      intro u hu hb
      change deriv (H ∘ F.flow (x,0)) u=0
      rw [(hd u).deriv]
      exact S.level_rate_zero _ hb (F.time_forward_bounds x hu)
    have h1 : F.flow (x,0) 1=(F.forward x,1) :=
      Prod.ext rfl (F.time_forward x hx (by norm_num))
    have hiff : H (F.flow (x,0) 1)=0 ↔ H (F.flow (x,0) 0)=0 := by
      constructor
      · intro h
        exact scalar_zero_of_band_derivative
          (fun u => (hd u).differentiableAt) hL hz
          (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) h 0 (by norm_num)
      · intro h
        exact scalar_zero_of_band_derivative
          (fun u => (hd u).differentiableAt) hL hz
          (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) h 1 (by norm_num)
    rwa [F.initial,h1] at hiff
  · have hf : F.forward x=x := F.spatial_stationary_outside x hx 0 1
    rw [hf]
    have hnonzero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : H (x,s) ≠ 0 := by
      intro hzero
      have hband : |H (x,s)| ≤ 2*ε := by
        rw [hzero,abs_zero]
        exact hL.le
      have hχ := S.χ_one (x,s) hband hs
      have hsupport : (x,s) ∈ tsupport S.χ :=
        subset_closure (by rw [mem_support,hχ]; exact one_ne_zero)
      apply hx
      rw [S.active_eq]
      exact ⟨(x,s),hsupport,rfl⟩
    exact iff_of_false (hnonzero 1 (by norm_num)) (hnonzero 0 (by norm_num))

end Generic

theorem actual_endpoint_zero : endpointZeroTarget := by
  intro P _ _ _ _ U H ε S x
  exact endpoint_zero_iff S x

#print axioms endpoint_zero_iff
#print axioms actual_endpoint_zero

end Poincare4D.ActualConstructedCellLevelTrace
