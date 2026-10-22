import OpenRegularRoom

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualNormalTransition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A normal block of an ACTUAL ambient chart-overlap derivative. No variable
unbundled native tangent-space trivialization is introduced. -/
def ambientNormalChange {d : ℂ → X} {x y : ℂ}
    (C : ImmersionChart d x) (F : ImmersionChart d y) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((fderiv ℝ (F.chart ∘ C.chart.symm) (C.chart (d z))).comp
      (ContinuousLinearMap.inr ℝ ℂ ℂ))

theorem ambientNormalChange_contMDiffAt {d : ℂ → X} {x y : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (F : ImmersionChart d y)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) (hw : z-y ∈ ball 0 F.radius) :
    ContMDiffAt IPlane 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (ambientNormalChange C F) z := by
  have hback : C.chart.symm (C.chart (d z)) = d z := C.chart.left_inv (patch_source C hz)
  have hc := C.chart.contMDiffOn.contMDiffAt
    (C.chart.open_source.mem_nhds (patch_source C hz))
  have hf := F.chart.contMDiffOn.contMDiffAt
    (F.chart.open_source.mem_nhds (patch_source F hw))
  have hci := C.chart.symm.contMDiffOn.contMDiffAt
    (C.chart.open_target.mem_nhds (C.chart.map_source (patch_source C hz)))
  have hf' : ContMDiffAt JFour ICoord ∞ F.chart (C.chart.symm (C.chart (d z))) := by
    exact hback.symm ▸ hf
  have hov : ContDiffAt ℝ ∞ (F.chart ∘ C.chart.symm) (C.chart (d z)) :=
    (hf'.comp _ hci).contDiffAt
  have hder : ContDiffAt ℝ ∞ (fderiv ℝ (F.chart ∘ C.chart.symm)) (C.chart (d z)) :=
    hov.fderiv_right (by simp)
  have heval : ContDiffAt ℝ ∞ (fun w : ℂ => C.chart (d w)) z := (hc.comp z (hd z)).contDiffAt
  have hfull := hder.comp z heval
  exact ((contDiffAt_const.clm_comp (hfull.clm_comp contDiffAt_const)).contMDiffAt)

/-- Native chain rule identifies that smooth ambient derivative block with the
supplier's exact normal change for the same native disk tangent column. -/
theorem ambientNormalChange_eq {d : ℂ → X} {x y : ℂ}
    (C : ImmersionChart d x) (F : ImmersionChart d y)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) (hw : z-y ∈ ball 0 F.radius) :
    ambientNormalChange C F z = normalChange (coordinateSplitting C z hz) (coordinateSplitting F z hw) := by
  have hback : C.chart.symm (C.chart (d z)) = d z := C.chart.left_inv (patch_source C hz)
  have hci := C.chart.symm.mdifferentiableAt (by simp)
    (C.chart.map_source (patch_source C hz))
  have hf := F.chart.mdifferentiableAt (by simp) (patch_source F hw)
  have hf' : MDifferentiableAt JFour ICoord F.chart (C.chart.symm (C.chart (d z))) := by
    exact hback.symm ▸ hf
  have hm := mfderiv_comp (C.chart (d z)) hf' hci
  have hm' : (show Ambient →L[ℝ] Ambient from
      mfderiv ICoord ICoord (F.chart ∘ C.chart.symm) (C.chart (d z))) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
        mfderiv JFour ICoord F.chart (C.chart.symm (C.chart (d z)))).comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ICoord JFour C.chart.symm (C.chart (d z))) := hm
  have hn : (show Ambient →L[ℝ] Ambient from
      mfderiv ICoord ICoord (F.chart ∘ C.chart.symm) (C.chart (d z))) =
      fderiv ℝ (F.chart ∘ C.chart.symm) (C.chart (d z)) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hn] at hm'
  have hFder : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord F.chart (C.chart.symm (C.chart (d z)))) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord F.chart (d z)) :=
    congrArg (fun p : X => (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord F.chart p)) hback
  have hm'' := hm'.trans (congrArg
    (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient => L.comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ICoord JFour C.chart.symm (C.chart (d z)))) hFder)
  apply ContinuousLinearMap.ext
  intro a
  change (fderiv ℝ (F.chart ∘ C.chart.symm) (C.chart (d z)) (0,a)).2 = _
  rw [hm'']
  rfl

end Poincare4D.ActualSmoothNormalQuotientBundle
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.ambientNormalChange_contMDiffAt
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.ambientNormalChange_eq
