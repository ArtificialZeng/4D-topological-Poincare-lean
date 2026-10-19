import NormalQuotientAlgebra
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseSphereNormalFraming

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- Actual derivative equivalence, using Mathlib's already-proved genuine
open-partial-diffeomorphism chain-rule inverse. Both domains are univ here;
no desired derivative inverse or rank certificate is supplied. -/
def diffeomorphDerivative (e : M ≃ₘ⟮I,J⟯ N) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace J (e x) :=
  let e' := e.toHomeomorph.toOpenPartialHomeomorph
  let h : e'.MDifferentiable I J :=
    ⟨e.mdifferentiableOn univ (by simp),
      e.symm.mdifferentiableOn univ (by simp)⟩
  h.mfderiv (by trivial)

@[simp] theorem diffeomorphDerivative_apply (e : M ≃ₘ⟮I,J⟯ N) (x : M)
    (v : TangentSpace I x) : diffeomorphDerivative e x v=mfderiv I J e x v := rfl

@[simp] theorem diffeomorphDerivative_symm_apply (e : M ≃ₘ⟮I,J⟯ N) (x : M)
    (v : TangentSpace J (e x)) :
    (diffeomorphDerivative e x).symm v=mfderiv J I e.symm (e x) v := rfl

/-- Constructed actual inverse-derivative law in the correct source fiber. -/
theorem diffeomorph_derivative_left_inverse (e : M ≃ₘ⟮I,J⟯ N) (x : M) :
    (mfderiv J I e.symm (e x)).comp (mfderiv I J e x)=
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v
  exact (diffeomorphDerivative e x).symm_apply_apply v

/-- Constructed inverse law in the correct original target fiber. -/
theorem diffeomorph_derivative_right_inverse (e : M ≃ₘ⟮I,J⟯ N) (x : M) :
    (mfderiv I J e x).comp (mfderiv J I e.symm (e x))=
      ContinuousLinearMap.id ℝ (TangentSpace J (e x)) := by
  ext v
  exact (diffeomorphDerivative e x).apply_symm_apply v

end Poincare4D.ActualMorseSphereNormalFraming
