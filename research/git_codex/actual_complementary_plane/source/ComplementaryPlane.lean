import ComplementaryPlaneExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open Function

namespace Poincare4D.ActualComplementaryPlane
open ActualMorseSphereNormalFraming

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

@[simp] theorem normalColumn_apply (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) (v : ℂ) :
    normalColumn hV A hA v = (normalCoordinateEquiv hV A hA v : V) := by
  simp [normalColumn, productExtension, -productExtension_right]

theorem normalColumn_range (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    (normalColumn hV A hA).range = chosenComplement A := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    change normalColumn hV A hA v ∈ chosenComplement A
    rw [normalColumn_apply]
    exact Subtype.property _
  · intro hy
    obtain ⟨v, hv⟩ := (normalCoordinateEquiv hV A hA).surjective ⟨y, hy⟩
    refine ⟨v, ?_⟩
    change normalColumn hV A hA v = y
    rw [normalColumn_apply]
    exact congrArg Subtype.val hv

theorem normalColumn_isCompl (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    IsCompl A.range (normalColumn hV A hA).range := by
  rw [normalColumn_range]
  exact chosenComplement_isCompl A

theorem productExtension_apply (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) (u v : ℂ) :
    productExtension hV A hA (u, v) = A u + normalColumn hV A hA v := by
  have hp : (u, v) = (u, (0 : ℂ)) + (0, v) := by simp
  rw [hp, map_add, productExtension_left, productExtension_right]

/-- Swap factors solely to reuse the existing tangent/normal quotient API. -/
def normalFirstExtension (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) : (ℂ × ℂ) ≃L[ℝ] V :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans (productExtension hV A hA)

@[simp] theorem tangentPart_normalFirstExtension (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    tangentPart (normalFirstExtension hV A hA) = A := by
  ext u
  exact productExtension_left hV A hA u

@[simp] theorem normalPart_normalFirstExtension (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    normalPart (normalFirstExtension hV A hA) = normalColumn hV A hA := by
  ext v
  rfl

/-- The actual normal quotient is identified with the constructed normal factor,
using the existing quotient theorem for a continuous linear equivalence. -/
def actualQuotientEquiv (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) : (V ⧸ A.range) ≃ₗ[ℝ] ℂ :=
  (Submodule.quotEquivOfEq _ _
    (congrArg (fun f : ℂ →L[ℝ] V => f.range) (tangentPart_normalFirstExtension hV A hA).symm)).trans
      (normalQuotientEquiv (normalFirstExtension hV A hA))

@[simp] theorem actualQuotientEquiv_normalColumn (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) (v : ℂ) :
    actualQuotientEquiv hV A hA (Submodule.Quotient.mk (normalColumn hV A hA v)) = v := by
  simp only [actualQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rw [← normalPart_normalFirstExtension]
  exact normalQuotientEquiv_normalPart _ v

/-- Basis of the literal quotient by the actual input A, represented by B(1), B(I). -/
def actualQuotientBasis (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) : Module.Basis (Fin 2) ℝ (V ⧸ A.range) :=
  Complex.basisOneI.map (actualQuotientEquiv hV A hA).symm

theorem actualQuotientBasis_apply (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) (i : Fin 2) :
    actualQuotientBasis hV A hA i =
      Submodule.Quotient.mk (normalColumn hV A hA (Complex.basisOneI i)) := by
  apply (actualQuotientEquiv hV A hA).injective
  simp only [actualQuotientBasis, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, actualQuotientEquiv_normalColumn]

@[simp] theorem actualQuotientBasis_zero (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    actualQuotientBasis hV A hA 0 = Submodule.Quotient.mk (normalColumn hV A hA 1) := by
  simpa using actualQuotientBasis_apply hV A hA 0

@[simp] theorem actualQuotientBasis_one (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    actualQuotientBasis hV A hA 1 =
      Submodule.Quotient.mk (normalColumn hV A hA Complex.I) := by
  simpa using actualQuotientBasis_apply hV A hA 1

/-- The required actual data are produced from injectivity alone. -/
def complementaryPlane (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) : ComplementaryPlane A where
  normal := normalColumn hV A hA
  equiv := productExtension hV A hA
  equiv_left := productExtension_left hV A hA
  equiv_right := productExtension_right hV A hA
  complementary_ranges := normalColumn_isCompl hV A hA
  quotientBasis := actualQuotientBasis hV A hA
  quotientBasis_zero := actualQuotientBasis_zero hV A hA
  quotientBasis_one := actualQuotientBasis_one hV A hA

theorem rawTarget_holds : rawTarget := by
  intro A hA
  exact ⟨complementaryPlane (by simp [E4]) A hA⟩

theorem ambientTarget_holds : ambientTarget := by
  intro A hA
  exact ⟨complementaryPlane (by simp [Ambient, Module.finrank_prod]) A hA⟩

end Poincare4D.ActualComplementaryPlane
