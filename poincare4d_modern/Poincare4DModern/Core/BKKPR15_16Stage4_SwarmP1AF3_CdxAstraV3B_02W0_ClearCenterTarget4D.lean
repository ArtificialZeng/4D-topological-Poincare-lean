import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D

/-! Exiting the union of all original cap cores at a selected crossing. -/
set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Every prescribed open neighborhood of the crossing contains a reachable
point outside the entire original core family, including at a self crossing. -/
theorem cdxAstraV3B_clear_center_target
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
    {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
    {Zo : Set M} {Zc : Idx → Set M} {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}
    (Sel : Extra05EPunctureSelection G) (x : Idx) (u : Sel.P x)
    {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {U : Set M} (hU : IsOpen U) (hu : (G.C x).disc.core u.1 ∈ U) :
    ∃ m ∈ U, m ∉ ⋃ i, Set.range (G.C i).disc.core ∧ JoinedIn U ((G.C x).disc.core u.1) m := by
  obtain ⟨T, hAll, _, _⟩ := cdxAstraV3B_actual_selected_clean_chart Sel x u hr δ
    hU.isClosed_compl (not_not.mpr hu) 1 1 zero_lt_one zero_lt_one
  let z : Euc4 := WithLp.toLp 2 ![1,0,1,0]
  have hz : z ∈ closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    norm_num [z, Fin.sum_univ_four, Real.sqrt_le_iff]
  have h0 : (0 : Euc4) ∈ closedBall (0 : Euc4) 4 := mem_closedBall_self (by norm_num)
  have hroom : T.chart.scaledEmbed '' closedBall (0 : Euc4) 4 ⊆ U := by
    intro m hm
    by_contra h
    exact disjoint_left.mp T.chart.disjoint_K (T.chart.scaledEmbed_subset_imgBall T.scale_four.le hm) h
  refine ⟨T.chart.scaledEmbed z, hroom ⟨z,hz,rfl⟩, ?_, ?_⟩
  · intro hm
    rcases (hAll z hz).mp hm with ha | hb
    · have h : z 2 = 0 := ha.1
      norm_num [z] at h
    · have h : z 0 = 0 := hb.1
      norm_num [z] at h
  · have hj := ((((convex_closedBall (0 : Euc4) 4).isPathConnected ⟨0,h0⟩).joinedIn 0 h0 z hz).map
      (T.chart.scaledEmbed_continuousOn T.scale_four.le)).mono hroom
    exact (congrArg (fun v => JoinedIn U v (T.chart.scaledEmbed z)) T.center_eq).mp hj

#print axioms cdxAstraV3B_clear_center_target
end Poincare4DModern.Core
