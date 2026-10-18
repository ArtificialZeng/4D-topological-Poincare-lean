import ClusterTimeTracking

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeFiniteClusterFlow
open NativeFiniteCluster NativeSuspensionFlow ProperJointHandles
open ProperCobordism NativeComparisonTransport NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P}
variable {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {u v c:ℝ} {N:Set (CappedCylinder (U:Set P))}
  {JH:JointFamily U g f₀ f₁ u v N} {T:ClusterScales U JH c}
  {C:ClusterSuspension U T}

def ClusterDynamics.forward (F:ClusterDynamics U C) (x:CappedCylinder (U:Set P)) :=
  (F.flow (x,0) 1).1

def ClusterDynamics.backward (F:ClusterDynamics U C) (x:CappedCylinder (U:Set P)) :=
  (F.flow (x,1) (-1)).1

theorem ClusterDynamics.backward_forward (F:ClusterDynamics U C) (x:CappedCylinder (U:Set P)) :
    F.backward (F.forward x)=x := by
  by_cases hx:x∈C.active
  · have he : (F.forward x,1)=F.flow (x,0) 1 :=
      Prod.ext rfl (F.time_forward x hx (by norm_num)).symm
    change (F.flow (F.forward x,1) (-1)).1=x
    rw [he,←F.add,neg_add_cancel,F.initial]
  · have hf : F.forward x=x := F.spatial_stationary_outside x hx 0 1
    rw [hf]
    exact F.spatial_stationary_outside x hx 1 (-1)

theorem ClusterDynamics.forward_backward (F:ClusterDynamics U C) (x:CappedCylinder (U:Set P)) :
    F.forward (F.backward x)=x := by
  by_cases hx:x∈C.active
  · have he : (F.backward x,0)=F.flow (x,1) (-1) := by
      refine Prod.ext rfl ?_
      change 0=(F.flow (x,1) (-1)).2
      have ht := F.time_backward x hx (by norm_num : (-1:ℝ)∈Icc (-1) 0)
      linarith
    change (F.flow (F.backward x,0) 1).1=x
    rw [he,←F.add,add_neg_cancel,F.initial]
  · have hb : F.backward x=x := F.spatial_stationary_outside x hx 1 (-1)
    rw [hb]
    exact F.spatial_stationary_outside x hx 0 1

/-- Actual ambient endpoint homeomorphism on the ORIGINAL W. Its inverse
uses the backward suspension from parameter 1; the two cases in its proof
retain the compact cutoff mechanics. -/
def ClusterDynamics.endpointHomeomorph (F:ClusterDynamics U C) :
    CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P) where
  toFun := F.forward
  invFun := F.backward
  left_inv := F.backward_forward
  right_inv := F.forward_backward
  continuous_toFun := (F.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
  continuous_invFun := (F.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst

theorem ClusterDynamics.endpoint_ends (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) :
    (F.endpointHomeomorph x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (F.endpointHomeomorph x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) :=
  F.ends (x,0) 1

theorem ClusterDynamics.endpoint_deep (F:ClusterDynamics U C)
    (x:CappedCylinder (U:Set P)) (hx:g x≤c-(T.b/4)-((Real.sqrt T.b/2)^2+(T.b/20))/2) :
    F.endpointHomeomorph x=x ∧ F.endpointHomeomorph.symm x=x :=
  ⟨F.spatial_stationary_deep x hx (by norm_num) 1,
    F.spatial_stationary_deep x hx (by norm_num) (-1)⟩
end Poincare4D.NativeFiniteClusterFlow
