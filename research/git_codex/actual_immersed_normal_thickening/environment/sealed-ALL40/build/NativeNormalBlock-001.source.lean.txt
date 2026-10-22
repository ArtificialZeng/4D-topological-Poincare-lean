import NormalBlockEquivalence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualImmersedNormalThickening
open ManifoldRelativeImmersion ActualImmersionNormalFrame
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Typed specialization to the LITERAL native derivative quotient. -/
theorem native_normal_block (d : ℂ→X) (z : ℂ)
    (hr : Injective (mfderiv IPlane JFour d z))
    (v : Fin 2→TangentSpace JFour (d z))
    (b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (hb : ∀ i, b i=(Submodule.Quotient.mk (v i) : DiskNormalQuotient d z)) :
    ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
      (∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z a) ∧
      (∀ w : ℂ, L (0,w)=frameColumn v w) := by
  let A : ℂ→L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d z
  let vv : Fin 2→EuclideanSpace ℝ (Fin 4) := v
  let bb : Module.Basis (Fin 2) ℝ ((EuclideanSpace ℝ (Fin 4)) ⧸ A.range) := b
  have hbb : ∀ i, bb i=(Submodule.Quotient.mk (vv i) : (EuclideanSpace ℝ (Fin 4)) ⧸ A.range) := hb
  exact quotient_basis_block_equiv (V:=EuclideanSpace ℝ (Fin 4)) A hr vv bb hbb

end Poincare4D.ActualImmersedNormalThickening
