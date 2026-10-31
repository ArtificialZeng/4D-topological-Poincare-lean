import SameGPushNativeCalculus

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The original complex source and its literal IPlane, without introducing
an extra generic normed-space instance into the native derivative. -/
theorem native_plane_chart_derivative
    (F : ℂ → X) (p : ℂ) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hF : MDifferentiableAt IPlane JFour F p) (hp : F p∈c.source)
    (L : ℂ →L[ℝ] Ambient) (h : HasFDerivAt (c ∘ F) L p) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (F p)).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F p)=L := by
  have hc := c.mdifferentiableAt (by simp) hp
  have hm := mfderiv_comp p hc hF
  have hn : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (c ∘ F) p)=
      fderiv ℝ (c ∘ F) p := by
    rw [mfderiv_eq_fderiv]
    rfl
  exact hm.symm.trans (hn.trans h.fderiv)

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_plane_chart_derivative
