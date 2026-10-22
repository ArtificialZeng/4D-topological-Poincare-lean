import ChartDerivativeFrame
import DifferentialGeometry.Topology.Manifold.MapPerturbation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual native chart translation of a parameter-dependent previous map.
The translation parameter vanishes at zero, so the zero value is unchanged. -/
theorem native_chart_motion_zero
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (f : E → X)
    (T : E →L[ℝ] Ambient) :
    e.patchMap f (fun p => e (f p) + T p) 0 = f 0 := by
  apply e.patchMap_eq_self
  simp only [map_zero, add_zero]

/-- The first derivative of an actual native chart translation is the old
derivative plus the inverse-chart image of the coordinate velocity. In
particular the old parameter dependence is retained, as finite composition
requires; no local addition or smooth ambient tube is an input. -/
theorem native_chart_motion_first_jet
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (f : E → X)
    (hf : MDifferentiableAt 𝓘(ℝ,E) JFour f 0) (hs : f 0 ∈ e.source)
    (T : E →L[ℝ] Ambient) :
    HasMFDerivAt 𝓘(ℝ,E) JFour
      (e.patchMap f (fun p => e (f p) + T p)) 0
      ((show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) +
        (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          ((chartMDifferentiable e).mfderiv hs).symm.toContinuousLinearMap.comp T)) := by
  let D : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient := (chartMDifferentiable e).mfderiv hs
  have he : MDifferentiableAt JFour ICoord e (f 0) :=
    e.mdifferentiableAt (by simp) hs
  have heinv : MDifferentiableAt ICoord JFour e.symm (e (f 0)) :=
    e.symm.mdifferentiableAt (by simp) (e.map_source hs)
  have hcoord : HasMFDerivAt 𝓘(ℝ,E) ICoord
      (fun p => e (f p) + T p) 0
      (D.toContinuousLinearMap.comp (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) + T) :=
    (he.hasMFDerivAt.comp 0 hf.hasMFDerivAt).add T.hasMFDerivAt
  have hzero : e (f (0 : E)) + T 0 = e (f 0) := by simp only [map_zero, add_zero]
  have hinv : HasMFDerivAt ICoord JFour e.symm
      (e (f (0 : E)) + T 0) D.symm.toContinuousLinearMap := by
    change HasMFDerivAt ICoord JFour e.symm (e (f (0 : E)) + T 0)
      (mfderiv ICoord JFour e.symm (e (f 0)))
    rw [map_zero, add_zero]
    exact heinv.hasMFDerivAt
  have hchain := hinv.comp 0 hcoord
  have hnear : (e.patchMap f (fun p => e (f p) + T p)) =ᶠ[𝓝 (0 : E)]
      (e.symm ∘ (fun p => e (f p) + T p)) := by
    filter_upwards [hf.continuousAt (e.open_source.mem_nhds hs)] with p hp
    exact e.patchMap_of_mem f _ hp
  have hresult := hchain.congr_of_eventuallyEq_abuse hnear
  have halg : D.symm.toContinuousLinearMap.comp
      (D.toContinuousLinearMap.comp (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) + T) =
      (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) + D.symm.toContinuousLinearMap.comp T := by
    apply ContinuousLinearMap.ext
    intro a
    change D.symm (D ((show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) a) + T a) =
      (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) a + D.symm (T a)
    rw [map_add, D.symm_apply_apply]
  rw [halg] at hresult
  exact hresult

end Poincare4D.ActualImmersedNormalThickening
