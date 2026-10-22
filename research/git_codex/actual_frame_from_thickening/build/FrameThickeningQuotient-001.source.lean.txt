import FrameThickeningHorizontal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualMorseSphereNormalFraming
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The normal quotient basis uses the LITERAL complex real basis. -/
theorem quotient_basis_of_actual_jet (d : ℂ → X) (z : ℂ)
    (L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z))
    (hh : ∀ a : ℂ, L (a,0) = mfderiv IPlane JFour d z a) :
    ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
      ∀ i, b i = Submodule.Quotient.mk (L (0,Complex.basisOneI i)) := by
  let A := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans L
  have ht : tangentPart A = mfderiv IPlane JFour d z := by
    ext a
    exact hh a
  let Q := Submodule.quotEquivOfEq _ _
    (congrArg (fun D : ℂ →L[ℝ] TangentSpace JFour (d z) => D.range) ht)
  let b := (Complex.basisOneI.map (normalQuotientEquiv A).symm).map Q
  refine ⟨b,?_⟩
  intro i
  have hi : (normalQuotientEquiv A).symm (Complex.basisOneI i) =
      Submodule.Quotient.mk (normalPart A (Complex.basisOneI i)) := by
    apply (normalQuotientEquiv A).injective
    rw [LinearEquiv.apply_symm_apply,normalQuotientEquiv_normalPart]
  change Q ((normalQuotientEquiv A).symm (Complex.basisOneI i)) = _
  rw [hi]
  rfl

end Poincare4D.ActualFrameFromThickening
