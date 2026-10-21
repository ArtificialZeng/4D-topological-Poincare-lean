import AmbientSmoothLevelAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Manifold.RegularLevel

/-- Exact smooth-lifting criterion for the SAME canonical actual full-level atlas.

A subtype-valued map `f : X → {x : M // A x}` is `C^∞` for the atlas
`ambientSmoothLevelChartedSpace I A Bd D` exactly when its ambient value map
`fun x => (f x).val` is `C^∞` in the original model `I`.  No smoothness of an
arbitrary topological chart, no embedding/atlas-compatibility hypothesis, and no
ambient manifold structure beyond the charted-space typeclass is used: the
constructed charts themselves carry the actual forward/inverse smooth data.

The forward direction composes with the native smooth inclusion.  In the reverse
direction, at `x` the chart of `f x` gives the neighbourhood
`f ⁻¹' (D (f x)).chart.source`; on it the chart equals the actual smooth forward
map of the ambient value, and the chart inverse (smooth because the constructed
atlas is a genuine `IsManifold`) restores `f`.  The set is not assumed open in
the target; `ContMDiffOn.comp` is applied directly on the source neighbourhood,
with `source_domain` supplying the membership in the forward domain. -/
theorem ambientSmoothLevel_contMDiff_iff
    {E H M F K X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace X] [ChartedSpace K X]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (A Bd : M → Prop)
    (D : ∀ x : {x : M // A x}, AmbientSmoothLevelChart I A Bd x)
    (f : X → {x : M // A x}) :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiff J (𝓡∂ 4) ∞ f ↔ ContMDiff J I ∞ (fun x => (f x).val) := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  constructor
  · intro hf
    exact (ambientSmoothLevel_inclusion_smooth I A Bd D).comp hf
  · intro hf
    let _ : IsManifold (𝓡∂ 4) ∞ {x : M // A x} :=
      ambientSmoothLevel_isManifold I A Bd D
    intro x
    let C := D (f x)
    have hfcont : Continuous f :=
      hf.continuous.subtype_mk (fun x => (f x).property)
    have hs : f ⁻¹' C.chart.source ∈ 𝓝 x :=
      (C.chart.open_source.preimage hfcont).mem_nhds C.center_mem
    have hchartOn : ContMDiffOn J (𝓡∂ 4) ∞ (fun y => C.chart (f y))
        (f ⁻¹' C.chart.source) := by
      have hcomp := C.forward_smooth.comp hf.contMDiffOn
        (fun y hy => C.source_domain (f y) hy)
      refine hcomp.congr ?_
      intro y hy
      exact (C.forward_eq (f y) hy).symm
    have hchartAt : ContMDiffAt J (𝓡∂ 4) ∞ (fun y => C.chart (f y)) x :=
      hchartOn.contMDiffAt hs
    have hchart_eq : chartAt (EuclideanHalfSpace 4) (f x) = C.chart := rfl
    have hsymm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ C.chart.symm (C.chart (f x)) := by
      have hmem : C.chart (f x) ∈ (chartAt (EuclideanHalfSpace 4) (f x)).target := by
        rw [hchart_eq]
        exact C.chart.map_source C.center_mem
      have h := (contMDiffOn_chart_symm (I := 𝓡∂ 4) (n := ∞) (x := f x)).contMDiffAt
        ((chartAt (EuclideanHalfSpace 4) (f x)).open_target.mem_nhds hmem)
      rw [hchart_eq] at h
      simpa using h
    refine (hsymm.comp x hchartAt).congr_of_eventuallyEq ?_
    filter_upwards [hs] with y hy
    exact (C.chart.left_inv hy).symm

end Poincare4D.ActualRegularMiddleLevelSmooth
