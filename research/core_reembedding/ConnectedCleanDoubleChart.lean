import ConnectedDoubleChart
import WhitneyWholeImmersion

/-! A simultaneous double-point chart clean with respect to the ENTIRE
connected immersed plane. Properness excludes remote source sheets; the
remaining source patches are exactly the two coordinate axes by injectivity
of the actual inverse-function chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedCleanDoubleChart
open Set Metric Topology KinkyPlumbing
open ConnectedFinger
variable {y : ℝ}

theorem proper_map (y : ℝ) : IsProperMap (map (y^2)) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨(contDiff_map (y^2)).continuous,fun _ h => WhitneyWholeImmersion.compact_preimage y h⟩

def positiveNeighborhood (hy : y ≠ 0) : Set Plane :=
  {z | (z-positiveSource y,(0 : Plane)) ∈ (ConnectedDoubleChart.chart hy).source}
def negativeNeighborhood (hy : y ≠ 0) : Set Plane :=
  {z | ((0 : Plane),z-negativeSource y) ∈ (ConnectedDoubleChart.chart hy).source}

theorem isOpen_positiveNeighborhood (hy : y ≠ 0) : IsOpen (positiveNeighborhood hy) :=
  (ConnectedDoubleChart.chart hy).open_source.preimage
    ((continuous_id.sub continuous_const).prodMk continuous_const)
theorem isOpen_negativeNeighborhood (hy : y ≠ 0) : IsOpen (negativeNeighborhood hy) :=
  (ConnectedDoubleChart.chart hy).open_source.preimage
    (continuous_const.prodMk (continuous_id.sub continuous_const))

theorem positive_mem (hy : y ≠ 0) : positiveSource y ∈ positiveNeighborhood hy := by
  have h := ConnectedDoubleChart.zero_mem_source hy
  change ((0 : Plane),(0 : Plane)) ∈ (ConnectedDoubleChart.chart hy).source at h
  simpa only [positiveNeighborhood,mem_ofPred_eq,sub_self] using h
theorem negative_mem (hy : y ≠ 0) : negativeSource y ∈ negativeNeighborhood hy := by
  have h := ConnectedDoubleChart.zero_mem_source hy
  change ((0 : Plane),(0 : Plane)) ∈ (ConnectedDoubleChart.chart hy).source at h
  simpa only [negativeNeighborhood,mem_ofPred_eq,sub_self] using h

/-- The complete double fiber, before any chart restriction. -/
theorem double_fiber (y : ℝ) (z : Plane) :
    map (y^2) z = map (y^2) (positiveSource y) ↔
      z = positiveSource y ∨ z = negativeSource y := by
  constructor
  · intro h
    have hi : z.im = y := by simpa using congrArg (fun p : Ambient => p.1.im) h
    rcases (map_eq_iff _ _ _).mp h with he | he
    · exact Or.inl he
    · rcases he.2.2 with he | he
      · exact Or.inl (Complex.ext (by simpa using he.1) (by simpa using hi))
      · exact Or.inr (Complex.ext (by simpa using he.1) (by simpa using hi))
  · rintro (rfl|rfl)
    · rfl
    · exact (pair_points_equal y).symm

def cleanTarget (hy : y ≠ 0) : Set Ambient :=
  (map (y^2) '' (positiveNeighborhood hy ∪ negativeNeighborhood hy)ᶜ)ᶜ

theorem isOpen_cleanTarget (hy : y ≠ 0) : IsOpen (cleanTarget hy) :=
  ((proper_map y).isClosedMap _
    ((isOpen_positiveNeighborhood hy).union (isOpen_negativeNeighborhood hy)).isClosed_compl).isOpen_compl

theorem double_mem_cleanTarget (hy : y ≠ 0) :
    map (y^2) (positiveSource y) ∈ cleanTarget hy := by
  rintro ⟨z,hz,he⟩
  rcases (double_fiber y z).mp he with rfl | rfl
  · exact hz (Or.inl (positive_mem hy))
  · exact hz (Or.inr (negative_mem hy))

def cleanDomain (hy : y ≠ 0) : Set Ambient :=
  ConnectedDoubleChart.crossingMap y ⁻¹' cleanTarget hy

theorem isOpen_cleanDomain (hy : y ≠ 0) : IsOpen (cleanDomain hy) :=
  (isOpen_cleanTarget hy).preimage (ConnectedDoubleChart.contDiff_crossingMap y).continuous

def chart (hy : y ≠ 0) : OpenPartialHomeomorph Ambient Ambient :=
  (ConnectedDoubleChart.chart hy).restrOpen (cleanDomain hy) (isOpen_cleanDomain hy)

theorem chart_apply (hy : y ≠ 0) (p : Ambient) :
    chart hy p = ConnectedDoubleChart.crossingMap y p := rfl

theorem zero_mem_source (hy : y ≠ 0) : (0 : Ambient) ∈ (chart hy).source := by
  refine ⟨ConnectedDoubleChart.zero_mem_source hy,?_⟩
  change ConnectedDoubleChart.crossingMap y 0 ∈ cleanTarget hy
  rw [ConnectedDoubleChart.crossingMap_zero]
  exact double_mem_cleanTarget hy

/-- Actual whole-source inverse-image classification, with both source
parameters recovered, rather than merely inclusion of the displayed axes. -/
theorem entire_preimage_iff (hy : y ≠ 0) (p : Ambient) (hp : p ∈ (chart hy).source) (z : Plane) :
    chart hy p = map (y^2) z ↔
      (p.2 = 0 ∧ z = positiveSource y+p.1) ∨
      (p.1 = 0 ∧ z = negativeSource y+p.2) := by
  constructor
  · intro h
    have hn : map (y^2) z ∈ cleanTarget hy := h ▸ hp.2
    have hz : z ∈ positiveNeighborhood hy ∪ negativeNeighborhood hy := by
      by_contra hnot
      exact hn ⟨z,hnot,rfl⟩
    rcases hz with hz | hz
    · have he : (ConnectedDoubleChart.chart hy) p =
          (ConnectedDoubleChart.chart hy) (z-positiveSource y,0) := by
        rw [ConnectedDoubleChart.chart_positive_axis]
        simpa only [chart,OpenPartialHomeomorph.coe_restrOpen,add_sub_cancel] using h
      have he' := (ConnectedDoubleChart.chart hy).injOn hp.1 hz he
      left
      refine ⟨congrArg Prod.snd he',?_⟩
      have hfst := congrArg Prod.fst he'
      rw [hfst]
      simp only [← add_sub_assoc,add_sub_cancel_left]
    · have he : (ConnectedDoubleChart.chart hy) p =
          (ConnectedDoubleChart.chart hy) (0,z-negativeSource y) := by
        rw [ConnectedDoubleChart.chart_negative_axis]
        simpa only [chart,OpenPartialHomeomorph.coe_restrOpen,add_sub_cancel] using h
      have he' := (ConnectedDoubleChart.chart hy).injOn hp.1 hz he
      right
      refine ⟨congrArg Prod.fst he',?_⟩
      have hsnd := congrArg Prod.snd he'
      rw [hsnd]
      simp only [← add_sub_assoc,add_sub_cancel_left]
  · rintro (⟨hs,rfl⟩|⟨hf,rfl⟩)
    · change ConnectedDoubleChart.chart hy p = _
      convert ConnectedDoubleChart.chart_positive_axis hy p.1 using 1
      exact congrArg (ConnectedDoubleChart.chart hy) (Prod.ext rfl hs)
    · change ConnectedDoubleChart.chart hy p = _
      convert ConnectedDoubleChart.chart_negative_axis hy p.2 using 1
      exact congrArg (ConnectedDoubleChart.chart hy) (Prod.ext hf rfl)

theorem mem_whole_immersion_iff_axes (hy : y ≠ 0) (p : Ambient) (hp : p ∈ (chart hy).source) :
    chart hy p ∈ range (map (y^2)) ↔ p.1 = 0 ∨ p.2 = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    rcases (entire_preimage_iff hy p hp z).mp hz.symm with h|h
    · exact Or.inr h.1
    · exact Or.inl h.1
  · rintro (hf|hs)
    · exact ⟨negativeSource y+p.2,((entire_preimage_iff hy p hp _).mpr (Or.inr ⟨hf,rfl⟩)).symm⟩
    · exact ⟨positiveSource y+p.1,((entire_preimage_iff hy p hp _).mpr (Or.inl ⟨hs,rfl⟩)).symm⟩

/-- A complete small closed bidisk lies in this clean actual chart. -/
theorem exists_closed_bidisk_in_source (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ u v : Plane, ‖u‖ ≤ r → ‖v‖ ≤ r → (u,v) ∈ (chart hy).source := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((chart hy).open_source.mem_nhds (zero_mem_source hy))
  refine ⟨ε/2,half_pos hε,fun u v hu hv => he ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
  exact max_lt (lt_of_le_of_lt hu (half_lt_self hε))
    (lt_of_le_of_lt hv (half_lt_self hε))

end Poincare4D.CoreReembedding.ConnectedCleanDoubleChart
