import WeightedNormalJet

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The genuine horizontal and vertical source restrictions determine the
FULL actual native differential of a jointly differentiable map. -/
theorem native_product_jet_equiv
    (H : ℂ × ℂ → X) (d : ℂ → X) (z : ℂ)
    (hH : MDifferentiableAt (IPlane.prod IPlane) JFour H (z,0))
    (hzero : ∀ a, H (a,0) = d a)
    (N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hv : HasMFDerivAt IPlane JFour (fun w => H (z,w)) 0 N)
    (L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hLh : ∀ a : ℂ, L (a,0) = mfderiv IPlane JFour d z a)
    (hLv : ∀ w : ℂ, L (0,w) = N w) :
    mfderiv (IPlane.prod IPlane) JFour H (z,0) = L.toContinuousLinearMap := by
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
  have hha : D (a,0) = L (a,0) := by
    rw [hLh]
    exact (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A a) hhorizontal).symm
  have hvw : D (0,w) = L (0,w) := by
    rw [hLv]
    exact (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A w) hvertical).symm
  change D (a,w) = L (a,w)
  calc
    D (a,w) = D (a,0) + D (0,w) := by rw [← map_add]; simp only [Prod.mk_add_mk,add_zero,zero_add]
    _ = L (a,0) + L (0,w) := by rw [hha,hvw]
    _ = L (a,w) := by rw [← map_add]; simp only [Prod.mk_add_mk,add_zero,zero_add]

end Poincare4D.ActualImmersedNormalThickening
