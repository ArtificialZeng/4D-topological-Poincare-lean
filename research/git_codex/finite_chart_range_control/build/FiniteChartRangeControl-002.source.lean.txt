import FiniteChartRangeTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl
open CoreReembedding.WhitneyGeneralPosition
open Poincare4D.ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Inverse chart range control on one compact constraint. This extends the
existing C2 chart-margin argument to an actual open inverse-image constraint;
only continuity ON the compact chart-source set is needed for the chart. -/
theorem exists_compact_inverse_chart_margin
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ → X) (hδ : Continuous δ) (C : Set ℂ) (hC : IsCompact C)
    (hchart : MapsTo δ C e.source) (O : Set X) (hO : IsOpen O)
    (hCO : MapsTo δ C O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ y : Ambient,
      ‖y-e (δ z)‖ < ε → y ∈ e.target ∧ e.symm y ∈ O := by
  let T : Set Ambient := e.target ∩ e.symm ⁻¹' O
  have hT : IsOpen T :=
    e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_target hO
  have heδ : ContinuousOn (e ∘ δ) C :=
    e.contMDiffOn.continuousOn.comp hδ.continuousOn hchart
  have hK : IsCompact ((e ∘ δ) '' C) := hC.image_of_continuousOn heδ
  have hKT : (e ∘ δ) '' C ⊆ T := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨e.map_source (hchart hz),?_⟩
    change e.symm (e (δ z)) ∈ O
    exact (e.left_inv (hchart hz)).symm ▸ hCO hz
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open hT hKT
  refine ⟨ε,hε,?_⟩
  intro z hz y hy
  apply hsub
  exact mem_cthickening_of_dist_le y ((e ∘ δ) z) ε ((e ∘ δ) '' C) ⟨z,hz,rfl⟩
    (by simpa only [dist_eq_norm, Function.comp_apply] using hy.le)

/-- A genuine common positive margin for all future chart ranges. The finite
minimum also includes the whole current compact B and remains positive when
the future index type or any compact A_i is empty. -/
theorem exists_finite_chart_margin
    {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ → X) (hδ : Continuous δ) (B : Set ℂ) (hB : IsCompact B)
    (hchart : MapsTo δ B e.source) (A : ι → Set ℂ) (O : ι → Set X)
    (hA : ∀ i, IsCompact (A i)) (hO : ∀ i, IsOpen (O i))
    (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z ∈ B, ∀ y : Ambient, ‖y-e (δ z)‖ < ε → y ∈ e.target) ∧
      ∀ i z, z ∈ A i ∩ B → ∀ y : Ambient,
        ‖y-e (δ z)‖ < ε → y ∈ e.target ∧ e.symm y ∈ O i := by
  classical
  obtain ⟨ε₀,hε₀,H₀⟩ := exists_compact_inverse_chart_margin e δ hδ B hB hchart
    univ isOpen_univ (mapsTo_univ _ _)
  have hi : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ A i ∩ B, ∀ y : Ambient,
      ‖y-e (δ z)‖ < r → y ∈ e.target ∧ e.symm y ∈ O i := by
    intro i
    exact exists_compact_inverse_chart_margin e δ hδ (A i ∩ B)
      ((hA i).inter_right hB.isClosed)
      (fun z hz => hchart hz.2) (O i) (hO i) (fun z hz => hAO i hz.1)
  choose r hr Hi using hi
  have hmin : ∀ S : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i ∈ S, ε ≤ r i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ε₀,hε₀,le_rfl,by simp⟩
    | @insert i S _hnot ih =>
      obtain ⟨ε,hε,hbase,H⟩ := ih
      refine ⟨min ε (r i),lt_min hε (hr i),(min_le_left _ _).trans hbase,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (H j hj)
  obtain ⟨ε,hε,hbase,H⟩ := hmin Finset.univ
  refine ⟨ε,hε,?_,?_⟩
  · intro z hz y hy
    exact (H₀ z hz y (hy.trans_le hbase)).1
  · intro i z hz y hy
    exact Hi i z hz y (hy.trans_le (H i (Finset.mem_univ i)))

theorem finiteChartMarginTarget_holds : finiteChartMarginTarget (X:=X) :=
  @exists_finite_chart_margin X _ _ _ _

/-- Actual pointwise proof for chartPath and chartPaste using the compactly
DERIVED margin. No range-preservation certificate is a raw input. -/
theorem chartPath_preserves_finite_constraints : finiteChartPreservationTarget (X:=X) := by
  intro ι _ e δ hδ B hB hchart A O hA hO hAO
  obtain ⟨ε,hε,Hwhole,Hfuture⟩ := exists_finite_chart_margin e δ hδ B hB hchart A O hA hO hAO
  refine ⟨ε,hε,?_⟩
  intro c g V _hV hVB heq hsmall
  have hclose : ∀ (t : unitInterval) z, z ∈ V →
      ‖coordinateSegment c g (t,z)-e (δ z)‖ < ε := by
    intro t z hz
    have H := (segment_norm_bound c g t z).trans_lt (hsmall z hz)
    have heqz : c z = e (δ z) := heq hz
    simpa only [coordinateSegment, heqz] using H
  have hpath : ∀ t z, z ∈ V → coordinateSegment c g (t,z) ∈ e.target := by
    intro t z hz
    exact Hwhole z (hVB hz) _ (hclose t z hz)
  have hfuture : ∀ (t : unitInterval) i,
      MapsTo (fun z => chartPath e δ c g V (t,z)) (A i) (O i) := by
    intro t i z hz
    by_cases hzV : z ∈ V
    · have H := (Hfuture i z ⟨hz,hVB hzV⟩ _ (hclose t z hzV)).2
      simpa only [chartPath,ite_eq_left hzV] using H
    · simpa only [chartPath,ite_eq_right hzV] using hAO i hz
  refine ⟨hpath,hfuture,?_⟩
  intro i z hz
  rw [←(chartPath_endpoints e δ c g (fun z hz => hchart (hVB hz)) heq z).2]
  exact hfuture 1 i hz

end Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl
