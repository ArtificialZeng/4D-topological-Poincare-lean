import Poincare4DModern.Core.GenuineDETArchitecture4D
import Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

variable {M : Type*} [TopologicalSpace M]
variable {r : M → HalfLine} {η_fill : ControlRadius} {K : Set M}

private def probeTrivial (f : C(ClosedD2, M)) (hinj : Function.Injective f)
    (A : Set M) : SignedDiscSelfIntersectionTrivial4D r η_fill A f :=
  let h := signedDiscSelfIntersectionTrivial_of_injective (r := r) (δ := η_fill) (K := A) hinj
  { points := h.points
    eq_offdiag_coincidence := h.eq_offdiag_coincidence
    finite := h.finite
    sign := h.sign
    pairInvolution := h.pairInvolution
    involutive := h.involutive
    no_fixed := h.no_fixed
    opposite_sign := h.opposite_sign
    controlled_whitney := h.controlled_whitney }

example (f : C(ClosedD2, M)) (hinj : Function.Injective f) :
    Nonempty (SignedDiscSelfIntersectionTrivial4D r η_fill K f) :=
  ⟨probeTrivial f hinj K⟩

end Poincare4DModern.Core
