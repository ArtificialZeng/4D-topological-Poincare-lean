import ActualFullLevelSmoothFactor
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelTangent
open ActualRegularMiddleLevelSmooth

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  (A Bd : M → Prop) (D : ∀ x : {x : M // A x}, AmbientSmoothLevelChart I A Bd x)

/-- Actual partial-chart inverse composed with its certified original
ambient forward formula. It is a local retraction along the real level. -/
def localRetraction (x : {x : M // A x}) : M → {x : M // A x} :=
  fun y => (D x).chart.symm ((D x).forward y)

theorem localRetraction_eventually_leftInverse (x : {x : M // A x}) :
    (fun y : {x : M // A x} => localRetraction I A Bd D x y.val) =ᶠ[𝓝 x] id := by
  filter_upwards [(D x).chart.open_source.mem_nhds (D x).center_mem] with y hy
  change (D x).chart.symm ((D x).forward y.val)=y
  rw [(D x).forward_eq y hy]
  exact (D x).chart.left_inv hy

/-- Smoothness is claimed on the existing certified domain, not on an
unproved ambient-open extension of that domain. -/
theorem localRetraction_smoothWithin (x : {x : M // A x}) :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiffWithinAt I (𝓡∂ 4) ∞ (localRetraction I A Bd D x) (D x).domain x.val := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  let _ : IsManifold (𝓡∂ 4) ∞ {x : M // A x} := ambientSmoothLevel_isManifold I A Bd D
  have hs : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (D x).chart.symm ((D x).chart x) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((D x).chart.open_target.mem_nhds ((D x).chart.map_source (D x).center_mem))
  have hf := (D x).forward_smooth x.val ((D x).source_domain x (D x).center_mem)
  have hval := (D x).forward_eq x (D x).center_mem
  rw [← hval] at hs
  exact hs.comp_contMDiffWithinAt x.val hf

/-- The real chart retraction gives a continuous linear left inverse to
the inclusion derivative. No immersion or injectivity certificate is an input. -/
theorem inclusion_derivative_leftInverse (x : {x : M // A x}) :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ∃ L : TangentSpace I x.val →L[ℝ] TangentSpace (𝓡∂ 4) x,
      L.comp (mfderiv (𝓡∂ 4) I (Subtype.val : {x : M // A x} → M) x) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 4) x) := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  let _ : IsManifold (𝓡∂ 4) ∞ {x : M // A x} := ambientSmoothLevel_isManifold I A Bd D
  have hinc := (ambientSmoothLevel_inclusion_smooth I A Bd D).mdifferentiableAt (by simp) (x := x)
  have hret := (localRetraction_smoothWithin I A Bd D x).mdifferentiableWithinAt (by simp)
  have hdom : (Subtype.val : {x : M // A x} → M) ⁻¹' (D x).domain ∈ 𝓝 x := by
    apply Filter.mem_of_superset ((D x).chart.open_source.mem_nhds (D x).center_mem)
    exact fun y hy => (D x).source_domain y hy
  have hc := mfderivWithin_comp_of_preimage_mem_nhdsWithin x hret
    hinc.mdifferentiableWithinAt (nhdsWithin_le_nhds hdom)
    (uniqueMDiffWithinAt_univ (𝓡∂ 4))
  simp only [mfderivWithin_univ] at hc
  let L : TangentSpace I x.val →L[ℝ] TangentSpace (𝓡∂ 4) x :=
    (tangentSpaceCast (𝓡∂ 4) (localRetraction I A Bd D x x.val) x).toContinuousLinearMap.comp
      (mfderivWithin I (𝓡∂ 4) (localRetraction I A Bd D x) (D x).domain x.val)
  refine ⟨L,?_⟩
  change ((tangentSpaceCast (𝓡∂ 4) (localRetraction I A Bd D x x.val) x).toContinuousLinearMap.comp
      (mfderivWithin I (𝓡∂ 4) (localRetraction I A Bd D x) (D x).domain x.val)).comp
      (mfderiv (𝓡∂ 4) I (Subtype.val : {x : M // A x} → M) x) = _
  rw [ContinuousLinearMap.comp_assoc,← hc]
  have hh := (localRetraction_eventually_leftInverse I A Bd D x).mfderiv_eq
      (I := (𝓡∂ 4)) (I' := (𝓡∂ 4))
  change (tangentSpaceCast (𝓡∂ 4) (localRetraction I A Bd D x x.val) x).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (fun y : {x : M // A x} => localRetraction I A Bd D x y.val) x) = _
  rw [hh,mfderiv_id]
  ext v
  rfl

/-- Actual injectivity, obtained by applying the constructed linear left
inverse to an equality of inclusion tangent vectors. -/
theorem inclusion_derivative_injective (x : {x : M // A x}) :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    Injective (mfderiv (𝓡∂ 4) I (Subtype.val : {x : M // A x} → M) x) := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  change Injective (mfderiv (𝓡∂ 4) I (Subtype.val : {x : M // A x} → M) x)
  obtain ⟨L,h⟩ := inclusion_derivative_leftInverse I A Bd D x
  intro v w hvw
  have hh := congrArg L hvw
  have hv := congrArg (fun K => K v) h
  have hw := congrArg (fun K => K w) h
  exact hv.symm.trans (hh.trans hw)

end Poincare4D.ActualRegularLevelTangent
