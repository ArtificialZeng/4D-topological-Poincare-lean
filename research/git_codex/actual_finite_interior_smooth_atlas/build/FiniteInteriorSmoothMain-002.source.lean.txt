import FiniteInteriorSmoothTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteInteriorSmoothAtlas
open Set Topology Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteOrientationTransitions
variable {n : ℕ}

abbrev Label (n : ℕ) := {i : ChartIndex n // Nonempty (sourceSet i)}

theorem interiorMap_openEmbedding (sign : Fin n → Bool) (i : ChartIndex n) :
    IsOpenEmbedding (interiorMap sign i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((isOpenEmbedding_chartMap sign i).continuous.subtype_mk _) ?_
    ((isOpenEmbedding_chartMap sign i).isOpenMap.subtype_mk _)
  intro p q h
  exact (isOpenEmbedding_chartMap sign i).injective (congrArg Subtype.val h)

def chart (sign : Fin n → Bool) (i : Label n) :
    OpenPartialHomeomorph (Interior sign) Ambient := by
  letI : Nonempty (sourceSet i.val) := i.property
  exact ((interiorMap_openEmbedding sign i.val).toOpenPartialHomeomorph
    (interiorMap sign i.val)).symm.trans
    ((isOpen_sourceSet i.val).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : sourceSet i.val → Ambient))

theorem chart_source (sign : Fin n → Bool) (i : Label n) :
    (chart sign i).source = range (interiorMap sign i.val) := by
  simp [chart]

theorem chart_apply (sign : Fin n → Bool) (i : Label n) (p : sourceSet i.val) :
    chart sign i (interiorMap sign i.val p) = (p : Ambient) := by
  let : Nonempty (sourceSet i.val) := i.property
  change (((interiorMap_openEmbedding sign i.val).toOpenPartialHomeomorph
    (interiorMap sign i.val)).symm (interiorMap sign i.val p) : Ambient) = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem chart_target (sign : Fin n → Bool) (i : Label n) :
    (chart sign i).target = sourceSet i.val := by
  simp [chart]

theorem chart_transition (sign : Fin n → Bool) (i j : Label n) (x : Ambient)
    (hx : x ∈ ((chart sign i).symm.trans (chart sign j)).source) :
    (chart sign j) ((chart sign i).symm x) = transition sign i.val j.val x := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hi : (chart sign i).symm x ∈ (chart sign i).source :=
    (chart sign i).map_target hx.1
  have hj : (chart sign i).symm x ∈ (chart sign j).source := hx.2
  rw [chart_source] at hi hj
  obtain ⟨p,hp⟩ := hi
  obtain ⟨q,hq⟩ := hj
  have hpx : (p : Ambient) = x := by
    calc
      (p : Ambient) = chart sign i (interiorMap sign i.val p) := (chart_apply sign i p).symm
      _ = chart sign i ((chart sign i).symm x) := congrArg _ hp
      _ = x := (chart sign i).right_inv hx.1
  rw [← hq, chart_apply]
  have he := chartMap_overlap_transition sign i.val j.val p q
    (congrArg Subtype.val (hp.trans hq.symm))
  simpa only [hpx] using he

theorem chart_transition_contDiff (sign : Fin n → Bool) (i j : Label n) :
    ContDiffOn ℝ ∞ ((chart sign i).symm.trans (chart sign j))
      ((chart sign i).symm.trans (chart sign j)).source := by
  have ha : ContDiff ℝ ∞ (transition sign i.val j.val) :=
    (transitionLinear sign i.val j.val).contDiff.add contDiff_const
  exact ha.contDiffOn.congr (fun x hx => chart_transition sign i j x hx)

theorem exists_chart (sign : Fin n → Bool) (x : Interior sign) :
    ∃ i : Label n, x ∈ (chart sign i).source := by
  obtain ⟨i,p,hp⟩ := exists_chartMap sign x.val x.property
  refine ⟨⟨i,⟨p⟩⟩,?_⟩
  rw [chart_source]
  exact ⟨p, Subtype.ext hp⟩

def selectedLabel (sign : Fin n → Bool) (x : Interior sign) : Label n :=
  Classical.choose (exists_chart sign x)

@[instance_reducible]
def interiorChartedSpace (sign : Fin n → Bool) : ChartedSpace Ambient (Interior sign) where
  atlas := range (chart sign)
  chartAt x := chart sign (selectedLabel sign x)
  mem_chart_source x := Classical.choose_spec (exists_chart sign x)
  chart_mem_atlas x := ⟨selectedLabel sign x,rfl⟩

theorem interior_isManifold (sign : Fin n → Bool) :
    letI := interiorChartedSpace sign
    IsManifold 𝓘(ℝ, Ambient) ∞ (Interior sign) := by
  let := interiorChartedSpace sign
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa using chart_transition_contDiff sign i j

/-- Genuine smooth structure on the original physical interior, with full
actual quotient coordinate marks. No successful atlas is an input. -/
theorem finiteInteriorSmoothAtlasTarget_holds : finiteInteriorSmoothAtlasTarget := by
  intro n sign
  refine ⟨interiorChartedSpace sign, interior_isManifold sign, ?_⟩
  intro x
  exact ⟨(selectedLabel sign x).val, chart_source sign _, chart_apply sign _⟩

end Poincare4D.ActualFiniteInteriorSmoothAtlas
