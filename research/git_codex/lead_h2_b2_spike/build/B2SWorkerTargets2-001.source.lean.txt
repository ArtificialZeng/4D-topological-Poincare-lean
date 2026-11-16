import B2SBirthProductDeriv
import B2SDiskReparam
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.B2S

def axialProfile (a t : ℝ) : ℝ := Real.smoothTransition ((4*a^2-t^2)/(3*a^2))
def axialProfileD (a t : ℝ) : ℝ :=
  deriv Real.smoothTransition ((4*a^2-t^2)/(3*a^2)) * (-2*t/(3*a^2))
def transverseProfile (R : ℝ) (y : BirthTrans) : ℝ :=
  Real.smoothTransition ((4*R^2-‖y‖^2)/(3*R^2))
def transverseProfileD (R : ℝ) (y : BirthTrans) : BirthTrans →L[ℝ] ℝ :=
  (-2*deriv Real.smoothTransition ((4*R^2-‖y‖^2)/(3*R^2))/(3*R^2)) •
    InnerProductSpace.toDual ℝ BirthTrans y

/-- New helper candidates only; none is asserted as a proved theorem. -/
def W2TransitionDerivativeBound : Prop := ∃ M : ℝ, 0 < M ∧
  (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) ∧
  (∀ t : ℝ, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0)

def W2AxialProfile : Prop := ∀ a M : ℝ, 0 < a → 0 < M →
  (∀ t, |deriv Real.smoothTransition t| ≤ M) →
  (∀ t, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0) →
  ContDiff ℝ ∞ (axialProfile a) ∧ ∀ t : ℝ,
    HasDerivAt (axialProfile a) (axialProfileD a t) t ∧
    axialProfile a t ∈ Icc 0 1 ∧ |axialProfileD a t| ≤ (4*M/3)/a ∧
    (|t| ≤ a → axialProfile a t = 1 ∧ axialProfileD a t = 0) ∧
    (2*a ≤ |t| → axialProfile a t = 0 ∧ axialProfileD a t = 0)

def W2TransverseProfile : Prop := ∀ R M : ℝ, 0 < R → 0 < M →
  (∀ t, |deriv Real.smoothTransition t| ≤ M) →
  (∀ t, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0) →
  ContDiff ℝ ∞ (transverseProfile R) ∧ ∀ y : BirthTrans,
    HasFDerivAt (transverseProfile R) (transverseProfileD R y) y ∧
    transverseProfile R y ∈ Icc 0 1 ∧ ‖transverseProfileD R y‖ ≤ (4*M/3)/R ∧
    (‖y‖ ≤ R → transverseProfile R y = 1 ∧ transverseProfileD R y = 0) ∧
    (2*R ≤ ‖y‖ → transverseProfile R y = 0 ∧ transverseProfileD R y = 0)

def W2SmallProductSupport : Prop := ∀ V : Set BirthSpace, IsOpen V → (0:BirthSpace) ∈ V →
  ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ productSupport a R ⊆ V

def W2GlobalBaselineBijective : Prop := ∀ s0 : ℝ, 0 < s0 → ∀ (y : BirthTrans) (b : ℝ),
  ∃! t : ℝ, t^3+s0*t+transverseQ y = b

def W2UniformDiagonalGap : Prop := ∀ F : ℂ → E4,
  (∀ z ∈ Metric.closedBall (0:ℂ) 1, ∃ U : Set ℂ,
    IsOpen U ∧ z ∈ U ∧ Set.InjOn F U) →
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall (0:ℂ) 1,
    ∀ w ∈ Metric.closedBall (0:ℂ) 1, F z = F w → dist z w < δ → z = w
end Poincare4D.B2S
