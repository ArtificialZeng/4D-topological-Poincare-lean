import FinitePlumbingRoomsTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFinitePlumbingRooms
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualDoublePointPlumbing OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {x y : ℂ} {q : X}

/-- Explicit same-chart/same-radius strengthening. Reuses the sealed local
plumbing geometry and quotient proofs; no fresh chart or inverse theorem. -/
def sameChartPlumbing (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g) (C : DoublePointNormalForm f g x y q)
    (r : ℝ) (hr : 0 < r) (hrc : r < C.radius) (ht : closedPolydisk r ⊆ C.chart.target) :
    LocalPlumbing f g x y q := by
  have hcompact : IsCompact (closedPolydisk r) :=
    (isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) r)
  have hball (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) r) : u ∈ ball (0 : ℂ) C.radius :=
    lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hrc
  have hto : openPolydisk r ⊆ C.chart.target := fun _ hz => ht (openPolydisk_subset_closed r hz)
  let c1 := swappedChart C.chart
  have ht1 : closedPolydisk r ⊆ c1.target := fun _ hz =>
    mem_swappedChart_target C.chart (ht (swap_mem_closedPolydisk hz))
  have hto1 : openPolydisk r ⊆ c1.target := fun _ hz => ht1 (openPolydisk_subset_closed r hz)
  have hm1 : ∀ t ∈ ball (0 : ℂ) C.radius, g (y+t) ∈ c1.source :=
    fun t ht => mem_swappedChart_source C.chart (C.right_mem t ht)
  have ha1 : ∀ t ∈ ball (0 : ℂ) C.radius, c1 (g (y+t)) = (t,0) := by
    intro t ht
    change (C.chart (g (y+t))).swap = (t,0)
    rw [C.right_axis t ht]
    rfl
  have hi1 : ∀ t ∈ ball (0 : ℂ) C.radius, c1.symm (t,0) = g (y+t) :=
    fun t ht => C.right_inverse t ht
  have hc0 : H0 C (0,0) = q := by
    change C.chart.symm (0 : Ambient) = q
    rw [← C.center_eq]
    exact C.chart.toOpenPartialHomeomorph.left_inv C.center_mem
  refine {
    normalForm := C
    radius := r
    radius_pos := hr
    radius_lt := hrc
    closed_compact := hcompact
    closed_target := ht
    left_smooth := C.chart.symm.contMDiffOn.mono hto
    right_smooth := c1.symm.contMDiffOn.mono hto1
    left_closed_embedding := inverse_chart_embedding C.chart Subtype.val
      IsEmbedding.subtypeVal (fun z => ht z.2)
    right_closed_embedding := inverse_chart_embedding c1 Subtype.val
      IsEmbedding.subtypeVal (fun z => ht1 z.2)
    left_open_embedding := inverse_chart_embedding C.chart Subtype.val
      IsEmbedding.subtypeVal (fun z => hto z.2)
    right_open_embedding := inverse_chart_embedding c1 Subtype.val
      IsEmbedding.subtypeVal (fun z => hto1 z.2)
    left_fullrank := fun _ hz => inverse_chart_fullrank C.chart (hto hz)
    right_fullrank := fun _ hz => inverse_chart_fullrank c1 (hto1 hz)
    left_eq := fun u hu => C.left_inverse u (hball u hu)
    right_eq := fun u hu => C.right_inverse u (hball u hu)
    left_center := hc0
    right_center := hc0
    interchange := fun z _ => rfl
    left_basis := ?_
    right_basis := ?_ }
  · intro u hu
    have hum := hball u hu
    have hder := original_axis_derivative hf C.chart C.left_mem C.left_axis hum
    refine ⟨originalQuotientBasis C.chart (C.left_mem u hum) hder,?_⟩
    intro i
    exact originalQuotientBasis_apply C.chart (C.left_mem u hum) hder
      (C.left_axis u hum) (C.left_inverse u hum) i
  · intro v hv
    have hvm := hball v hv
    have hder := original_axis_derivative hg c1 hm1 ha1 hvm
    refine ⟨originalQuotientBasis c1 (hm1 v hvm) hder,?_⟩
    intro i
    exact originalQuotientBasis_apply c1 (hm1 v hvm) hder (ha1 v hvm) (hi1 v hvm) i

@[simp] theorem sameChartPlumbing_chart (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g) (C : DoublePointNormalForm f g x y q)
    (r : ℝ) (hr : 0 < r) (hrc : r < C.radius) (ht : closedPolydisk r ⊆ C.chart.target) :
    (sameChartPlumbing hf hg C r hr hrc ht).normalForm = C := rfl

@[simp] theorem sameChartPlumbing_radius (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g) (C : DoublePointNormalForm f g x y q)
    (r : ℝ) (hr : 0 < r) (hrc : r < C.radius) (ht : closedPolydisk r ⊆ C.chart.target) :
    (sameChartPlumbing hf hg C r hr hrc ht).radius = r := rfl

end Poincare4D.ActualFinitePlumbingRooms
