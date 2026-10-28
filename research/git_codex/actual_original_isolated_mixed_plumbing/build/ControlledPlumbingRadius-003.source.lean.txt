import NativeComplementaryDifferenceCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualDoublePointPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {x y : ℂ} {q : X}

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Choose ONE positive closed-cell radius from the inverse-chart neighborhood
and both actual interior source neighborhoods BEFORE constructing plumbing. -/
theorem controlled_mixed_plumbing_radius (C : DoublePointNormalForm f g x y q)
    (S K : Set ℂ) (hx : x∈interior S) (hy : y∈interior K)
    (N : Set X) (hN : IsOpen N) (hqN : q∈N) :
    ∃ r : ℝ, 0<r ∧ r<C.radius ∧ closedPolydisk r⊆C.chart.target ∧
      MapsTo (H0 C) (closedPolydisk r) N ∧
      MapsTo (H1 C) (closedPolydisk r) N ∧
      (∀ u∈closedBall (0:ℂ) r, x+u∈S) ∧
      (∀ v∈closedBall (0:ℂ) r, y+v∈K) := by
  have hzero : (0:Ambient)∈C.chart.target :=
    C.center_eq ▸ C.chart.toOpenPartialHomeomorph.map_source C.center_mem
  have hc0 : C.chart.symm (0:Ambient)=q := by
    rw [←C.center_eq]
    exact C.chart.toOpenPartialHomeomorph.left_inv C.center_mem
  have hci : ContinuousAt C.chart.symm (0:Ambient) :=
    (C.chart.symm.contMDiffOn.contMDiffAt (C.chart.open_target.mem_nhds hzero)).continuousAt
  have hN0 : N∈ 𝓝 (C.chart.symm (0:Ambient)) := by
    rw [hc0]
    exact hN.mem_nhds hqN
  have hgoodN : C.chart.target ∩ C.chart.symm ⁻¹' N∈ 𝓝 (0:Ambient) :=
    inter_mem (C.chart.open_target.mem_nhds hzero) (hci.preimage_mem_nhds hN0)
  obtain ⟨ε,hε,hεball⟩ := Metric.mem_nhds_iff.mp hgoodN
  obtain ⟨δx,hδx,hxball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨δy,hδy,hyball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let r := min (C.radius/2) (min (ε/2) (min (δx/2) (δy/2)))
  have hr : 0<r := lt_min (half_pos C.radius_pos)
    (lt_min (half_pos hε) (lt_min (half_pos hδx) (half_pos hδy)))
  have hrc : r<C.radius := (min_le_left _ _).trans_lt (half_lt_self C.radius_pos)
  have hr1 : r≤min (ε/2) (min (δx/2) (δy/2)) := min_le_right _ _
  have hr2 : r≤min (δx/2) (δy/2) := hr1.trans (min_le_right _ _)
  have hre : r<ε := (hr1.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hrx : r<δx := (hr2.trans (min_le_left _ _)).trans_lt (half_lt_self hδx)
  have hry : r<δy := (hr2.trans (min_le_right _ _)).trans_lt (half_lt_self hδy)
  have hgood (z : Ambient) (hz : z∈closedPolydisk r) :
      z∈C.chart.target ∧ C.chart.symm z∈N := by
    apply hεball
    have hz' : z∈closedBall (0:Ambient) r := by
      change max (dist z.1 0) (dist z.2 0)≤r
      exact max_le (mem_closedBall.mp hz.1) (mem_closedBall.mp hz.2)
    exact (mem_closedBall.mp hz').trans_lt hre
  refine ⟨r,hr,hrc,(fun z hz => (hgood z hz).1),
    (fun z hz => (hgood z hz).2),
    (fun z hz => (hgood z.swap (swap_mem_closedPolydisk hz)).2),?_,?_⟩
  · intro u hu
    apply hxball
    have heq : (x+u)-x=u := by abel
    rw [mem_ball,dist_eq_norm,heq]
    exact (mem_closedBall_zero_iff.mp hu).trans_lt hrx
  · intro v hv
    apply hyball
    have heq : (y+v)-y=v := by abel
    rw [mem_ball,dist_eq_norm,heq]
    exact (mem_closedBall_zero_iff.mp hv).trans_lt hry

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.controlled_mixed_plumbing_radius
