import DoublePointPlumbingTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {x y : ℂ} {q : X}

/-- The same actual chart, with its two complex coordinates interchanged. -/
def swappedChart (c : PartialDiffeomorph JFour ICoord X Ambient ∞) :
    PartialDiffeomorph JFour ICoord X Ambient ∞ :=
  c.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.toPartialDiffeomorph

@[simp] theorem swappedChart_apply (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (z : X) :
    swappedChart c z = (c z).swap := rfl

@[simp] theorem swappedChart_symm (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (z : Ambient) :
    (swappedChart c).symm z = c.symm z.swap := rfl

theorem mem_swappedChart_source (c : PartialDiffeomorph JFour ICoord X Ambient ∞) {z : X}
    (hz : z ∈ c.source) : z ∈ (swappedChart c).source := by
  exact ⟨hz,Set.mem_univ _⟩

theorem mem_swappedChart_target (c : PartialDiffeomorph JFour ICoord X Ambient ∞) {z : Ambient}
    (hz : z.swap ∈ c.target) : z ∈ (swappedChart c).target := by
  exact ⟨Set.mem_univ _,hz⟩

theorem openPolydisk_subset_closed (r : ℝ) : openPolydisk r ⊆ closedPolydisk r :=
  fun _ hz => ⟨ball_subset_closedBall hz.1,ball_subset_closedBall hz.2⟩

theorem swap_mem_closedPolydisk {r : ℝ} {z : Ambient} (hz : z ∈ closedPolydisk r) :
    z.swap ∈ closedPolydisk r := ⟨hz.2,hz.1⟩

theorem swap_mem_openPolydisk {r : ℝ} {z : Ambient} (hz : z ∈ openPolydisk r) :
    z.swap ∈ openPolydisk r := ⟨hz.2,hz.1⟩

/-- A strictly smaller CLOSED polydisk lies in the actual simultaneous chart target. -/
theorem closed_polydisk_in_target (C : DoublePointNormalForm f g x y q) :
    ∃ r : ℝ, 0 < r ∧ r < C.radius ∧ IsCompact (closedPolydisk r) ∧
      closedPolydisk r ⊆ C.chart.target := by
  have hzero : (0 : Ambient) ∈ C.chart.target :=
    C.center_eq ▸ C.chart.toOpenPartialHomeomorph.map_source C.center_mem
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (C.chart.open_target.mem_nhds hzero)
  let r : ℝ := min (C.radius/2) (ε/2)
  have hr : 0 < r := lt_min (half_pos C.radius_pos) (half_pos hε)
  have hrc : r < C.radius := lt_of_le_of_lt (min_le_left _ _) (half_lt_self C.radius_pos)
  have hre : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  refine ⟨r,hr,hrc,(isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) r),?_⟩
  intro z hz
  apply hball
  have hz' : z ∈ closedBall (0 : Ambient) r := by
    change max (dist z.1 0) (dist z.2 0) ≤ r
    exact max_le (Metric.mem_closedBall.mp hz.1) (Metric.mem_closedBall.mp hz.2)
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz') hre

/-- Restrict the literal inverse chart to any embedded subspace of its target. -/
theorem inverse_chart_embedding {S : Type*} [TopologicalSpace S]
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : S → Ambient) (ha : IsEmbedding a) (ht : ∀ z, a z ∈ c.target) :
    IsEmbedding (fun z => c.symm (a z)) := by
  let b : S → X := fun z => c.symm (a z)
  have hb : Continuous b := c.symm.contMDiffOn.continuousOn.comp_continuous ha.continuous ht
  have hm : ∀ z, b z ∈ c.source := fun z => c.symm.toOpenPartialHomeomorph.map_source (ht z)
  let B : S → c.source := fun z => ⟨b z,hm z⟩
  have hB : Continuous B := hb.subtype_mk hm
  have hc : Continuous (fun z : c.source => c z) := c.contMDiffOn.continuousOn.domRestrict
  have hcomp : IsEmbedding ((fun z : c.source => c z) ∘ B) := by
    convert ha using 1
    funext z
    exact c.toOpenPartialHomeomorph.right_inv (ht z)
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hB hc hcomp)

theorem inverse_chart_fullrank (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    {z : Ambient} (hz : z ∈ c.target) : Bijective (mfderiv ICoord JFour c.symm z) :=
  (chartMDifferentiable c).symm.mfderiv_bijective hz

end Poincare4D.ActualDoublePointPlumbing
