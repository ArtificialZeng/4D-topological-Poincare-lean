import FrameThickeningTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- F1 differentiates the zero identity only on its actual open germ. -/
theorem horizontal_derivative
    (d : ℂ → X) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (F : ℂ × ℂ → X) (hF0 : ∀ z ∈ Ω, F (z,0) = d z)
    (z : ℂ) (hz : z ∈ Ω)
    (hF : MDifferentiableAt (IPlane.prod IPlane) JFour F (z,0)) (a : ℂ) :
    tangentTransport (hF0 z hz)
      (mfderiv (IPlane.prod IPlane) JFour F (z,0) (a,0)) =
        mfderiv IPlane JFour d z a := by
  have heq : (fun y : ℂ => F (y,0)) =ᶠ[𝓝 z] d :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) (fun y hy => hF0 y hy)
  have hh : HasMFDerivAt IPlane (IPlane.prod IPlane) (fun y : ℂ => (y,(0 : ℂ))) z
      (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
    (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const (0 : ℂ) z)
  have hc := (hF.hasMFDerivAt.comp z hh).mfderiv
  have ha := congrArg (fun B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => B a) hc
  have hb := congrArg (fun B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => B a)
    (heq.mfderiv_eq (I := IPlane) (I' := JFour))
  rw [transport_apply]
  exact ha.symm.trans hb

end Poincare4D.ActualFrameFromThickening
