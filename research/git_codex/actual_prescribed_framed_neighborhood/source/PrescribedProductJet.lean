import PrescribedBlock

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

/-- The actual full native derivative is the prescribed block, before any
invertibility argument. The horizontal and vertical restrictions determine it. -/
theorem native_product_first_jet
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (H : ℂ × ℂ → X) (d : ℂ → X) (z : ℂ)
    (hH : MDifferentiableAt (IPlane.prod IPlane) JFour H (z,0))
    (hzero : ∀ a, H (a,0) = d a)
    (N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hv : HasMFDerivAt IPlane JFour (fun w => H (z,w)) 0 N) :
    mfderiv (IPlane.prod IPlane) JFour H (z,0) = (mfderiv IPlane JFour d z).coprod N := by
  let D : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (IPlane.prod IPlane) JFour H (z,0)
  have hh : HasMFDerivAt IPlane (IPlane.prod IPlane) (fun a : ℂ => (a,(0 : ℂ))) z
      (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
    (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const (0 : ℂ) z)
  have hvc : HasMFDerivAt IPlane (IPlane.prod IPlane) (fun w : ℂ => (z,w)) 0
      (ContinuousLinearMap.inr ℝ ℂ ℂ) :=
    (hasMFDerivAt_const z 0).prodMk (hasMFDerivAt_id (0 : ℂ))
  have hhorizontal := (hH.hasMFDerivAt.comp z hh).mfderiv
  have hfunction : (fun a => H (a,0)) = d := funext hzero
  change mfderiv IPlane JFour (fun a => H (a,0)) z =
    D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ) at hhorizontal
  rw [hfunction] at hhorizontal
  have hvertical := (hH.hasMFDerivAt.comp 0 hvc).mfderiv
  change mfderiv IPlane JFour (fun w => H (z,w)) 0 =
    D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ) at hvertical
  rw [hv.mfderiv] at hvertical
  apply ContinuousLinearMap.ext
  rintro ⟨a,w⟩
  have hha : D (a,0) = mfderiv IPlane JFour d z a :=
    (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A a) hhorizontal).symm
  have hvw : D (0,w) = N w :=
    (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A w) hvertical).symm
  change D (a,w) = (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
    mfderiv IPlane JFour d z) a + N w
  rw [show (a,w) = (a,0)+(0,w) by simp, map_add,hha,hvw]
  rfl

end Poincare4D.ActualPrescribedFramedNeighborhood
