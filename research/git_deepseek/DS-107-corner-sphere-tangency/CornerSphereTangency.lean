import PrescribedCornerImmersion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion

namespace Poincare4D.CornerSphereTangency

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

set_option backward.isDefEq.respectTransparency false in
/-- The actual chart differential is literally the paired derivative of the two
original ambient normal projections, at every point of the chart's own source. -/
theorem chart_derivative_eq_normal_pair {p : X}
    (C : ActualCornerChart O T Q S a b p) {x : X}
    (hx : x∈C.chart.source) :
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart x :
      TangentSpace (𝓡∂ 4) x →L[ℝ] E2×E2) =
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) x).prod
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) x) := by
  have hxO : x∈O := (C.source_subset hx).1
  have hxQ : x∈Q := (C.source_subset hx).2
  have heq : C.chart =ᶠ[𝓝 x] pairedNormal O T Q S a b :=
    C.coordinate_eq.eventuallyEq_of_mem (C.chart.open_source.mem_nhds hx)
  have hmain := heq.mfderiv_eq (I := 𝓡∂ 4) (I' := 𝓘(ℝ,E2×E2))
  rw [pairedNormal_derivative O T Q S a b hxO hxQ] at hmain
  apply ContinuousLinearMap.ext
  intro v
  rw [hmain]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The real first-coordinate kernel of the actual chart differential is exactly
the tangent range of the ORIGINAL first normal slice. -/
theorem chart_first_ker_eq_slice_range {p : X}
    (C : ActualCornerChart O T Q S a b p) (u : CellBoundary 3)
    (hx : normalSlice O T a u∈C.chart.source) :
    ((ContinuousLinearMap.fst ℝ E2 E2).comp
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (normalSlice O T a u))).ker =
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u).range := by
  rw [chart_derivative_eq_normal_pair O T Q S a b C hx]
  rw [ContinuousLinearMap.fst_comp_prod]
  exact ambientNormal_ker_eq_slice_range O T a u

set_option backward.isDefEq.respectTransparency false in
/-- The real second-coordinate kernel of the actual chart differential is exactly
the tangent range of the ORIGINAL second normal slice. -/
theorem chart_second_ker_eq_slice_range {p : X}
    (C : ActualCornerChart O T Q S a b p) (v : CellBoundary 3)
    (hx : normalSlice Q S b v∈C.chart.source) :
    ((ContinuousLinearMap.snd ℝ E2 E2).comp
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (normalSlice Q S b v))).ker =
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) v).range := by
  rw [chart_derivative_eq_normal_pair O T Q S a b C hx]
  rw [ContinuousLinearMap.snd_comp_prod]
  exact ambientNormal_ker_eq_slice_range Q S b v

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-chart image of every genuine first-coordinate vector
`(0,ξ)` is tangent to the ORIGINAL first normal slice, at the same source point
and with the actual chart derivative equivalence constructed from `C`, `hx`. -/
theorem chart_first_inverse_vector_mem_slice_range {p : X}
    (C : ActualCornerChart O T Q S a b p) (u : CellBoundary 3)
    (hx : normalSlice O T a u∈C.chart.source) (ξ : E2) :
    let D := (actual_chart_mdifferentiable O T Q S a b C).mfderiv hx
    D.symm ((0:E2),ξ) ∈
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u).range := by
  dsimp only
  set D := (actual_chart_mdifferentiable O T Q S a b C).mfderiv hx
  have hker : D.symm ((0:E2),ξ) ∈
      ((ContinuousLinearMap.fst ℝ E2 E2).comp
        (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart
          (normalSlice O T a u))).ker := by
    rw [LinearMap.mem_ker]
    have happ : (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart
        (normalSlice O T a u)) (D.symm ((0:E2),ξ)) = ((0:E2),ξ) :=
      D.apply_symm_apply ((0:E2),ξ)
    have h2 : (ContinuousLinearMap.fst ℝ E2 E2)
        ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart
          (normalSlice O T a u)) (D.symm ((0:E2),ξ))) = 0 := by
      simp only [happ, ContinuousLinearMap.coe_fst']
    exact h2
  rwa [chart_first_ker_eq_slice_range O T Q S a b C u hx] at hker

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-chart image of every genuine second-coordinate vector
`(ξ,0)` is tangent to the ORIGINAL second normal slice, at the same source point
and with the actual chart derivative equivalence constructed from `C`, `hx`. -/
theorem chart_second_inverse_vector_mem_slice_range {p : X}
    (C : ActualCornerChart O T Q S a b p) (v : CellBoundary 3)
    (hx : normalSlice Q S b v∈C.chart.source) (ξ : E2) :
    let D := (actual_chart_mdifferentiable O T Q S a b C).mfderiv hx
    D.symm (ξ,(0:E2)) ∈
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) v).range := by
  dsimp only
  set D := (actual_chart_mdifferentiable O T Q S a b C).mfderiv hx
  have hker : D.symm (ξ,(0:E2)) ∈
      ((ContinuousLinearMap.snd ℝ E2 E2).comp
        (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart
          (normalSlice Q S b v))).ker := by
    rw [LinearMap.mem_ker]
    have happ : (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart
        (normalSlice Q S b v)) (D.symm (ξ,(0:E2))) = (ξ,(0:E2)) :=
      D.apply_symm_apply (ξ,(0:E2))
    have h2 : (ContinuousLinearMap.snd ℝ E2 E2)
        ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart
          (normalSlice Q S b v)) (D.symm (ξ,(0:E2)))) = 0 := by
      simp only [happ, ContinuousLinearMap.coe_snd']
    exact h2
  rwa [chart_second_ker_eq_slice_range O T Q S a b C v hx] at hker

end Poincare4D.CornerSphereTangency
