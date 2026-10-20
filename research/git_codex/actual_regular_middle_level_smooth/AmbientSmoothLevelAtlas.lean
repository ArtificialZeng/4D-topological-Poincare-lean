import FullLevelTopologicalAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Manifold.RegularLevel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Actual chart data retains smooth ambient forward formulas and the
literal native inverse formula. These are constructed internally by the
final regular-level producer, not assumed as an extra target hypothesis. -/
structure AmbientSmoothLevelChart (A Bd : M → Prop) (x₀ : {x : M // A x}) where
  chart : OpenPartialHomeomorph {x : M // A x} (EuclideanHalfSpace 4)
  center_mem : x₀∈chart.source
  domain : Set M
  forward : M → EuclideanHalfSpace 4
  forward_smooth : ContMDiffOn I (𝓡∂ 4) ∞ forward domain
  source_domain : ∀ x∈chart.source, x.val∈domain
  forward_eq : ∀ x∈chart.source, forward x.val=chart x
  inverse_smooth : ContMDiffOn (𝓡∂ 4) I ∞ (fun y => (chart.symm y).val) chart.target
  boundary_at_center : (chart x₀).val 0=0 ↔ Bd x₀.val

variable {I} {A Bd : M → Prop} {x₁ x₂ : {x : M // A x}}

/-- Real overlap compatibility, factoring through the same original
ambient manifold. No smoothness of arbitrary topological charts is used. -/
theorem AmbientSmoothLevelChart.transition_smooth
    (C₁ : AmbientSmoothLevelChart I A Bd x₁) (C₂ : AmbientSmoothLevelChart I A Bd x₂) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (C₁.chart.symm.trans C₂.chart)
      (C₁.chart.symm.trans C₂.chart).source := by
  have hinv : ContMDiffOn (𝓡∂ 4) I ∞ (fun y => (C₁.chart.symm y).val)
      (C₁.chart.symm.trans C₂.chart).source :=
    C₁.inverse_smooth.mono inter_subset_left
  have hcomp := C₂.forward_smooth.comp hinv
    (fun y hy => C₂.source_domain (C₁.chart.symm y) hy.2)
  apply hcomp.congr
  intro y hy
  change C₂.chart (C₁.chart.symm y)=C₂.forward (C₁.chart.symm y).val
  exact (C₂.forward_eq (C₁.chart.symm y) hy.2).symm

variable (I A Bd) (D : ∀ x : {x : M // A x}, AmbientSmoothLevelChart I A Bd x)

/-- Select only actual certified local charts. -/
@[reducible] def ambientSmoothLevelChartedSpace : ChartedSpace (EuclideanHalfSpace 4) {x : M // A x} where
  atlas := range (fun x => (D x).chart)
  chartAt x := (D x).chart
  mem_chart_source x := (D x).center_mem
  chart_mem_atlas x := ⟨x,rfl⟩

theorem ambientSmoothLevel_isManifold :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    IsManifold (𝓡∂ 4) ∞ {x : M // A x} := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  apply isManifold_of_contDiffOn (𝓡∂ 4) ∞ {x : M // A x}
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact contDiffOn_of_contMDiffOn_modelSpace (𝓡∂ 4)
    ((D x).transition_smooth (D y))

/-- The inclusion is genuinely C∞ in the SAME original native model. -/
theorem ambientSmoothLevel_inclusion_smooth :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiff (𝓡∂ 4) I ∞ (Subtype.val : {x : M // A x} → M) := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  let _ : IsManifold (𝓡∂ 4) ∞ {x : M // A x} := ambientSmoothLevel_isManifold I A Bd D
  change ContMDiff (𝓡∂ 4) I ∞ (Subtype.val : {x : M // A x} → M)
  intro x
  have he : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (D x).chart x :=
    contMDiffOn_chart.contMDiffAt ((D x).chart.open_source.mem_nhds (D x).center_mem)
  have hi : ContMDiffAt (𝓡∂ 4) I ∞ (fun y => ((D x).chart.symm y).val) ((D x).chart x) :=
    (D x).inverse_smooth.contMDiffAt
      ((D x).chart.open_target.mem_nhds ((D x).chart.map_source (D x).center_mem))
  apply (hi.comp x he).congr_of_eventuallyEq
  filter_upwards [(D x).chart.open_source.mem_nhds (D x).center_mem] with y hy
  exact congrArg Subtype.val ((D x).chart.left_inv hy).symm

theorem ambientSmoothLevel_boundary_iff (x : {x : M // A x}) :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    (𝓡∂ 4).IsBoundaryPoint x ↔ Bd x.val := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  change (𝓡∂ 4).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 : ℝ)=((D x).chart x).val 0 ↔ Bd x.val
  rw [eq_comm]
  exact (D x).boundary_at_center

end Poincare4D.ActualRegularMiddleLevelSmooth
