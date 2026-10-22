import ComplementaryPlane

noncomputable section
set_option autoImplicit false
open Function Set

namespace Poincare4D.ActualComplementaryPlane

/-- Literal raw E4 consumer: only the given injective derivative is input.
The quotient basis is represented by the actual constructed normal columns. -/
theorem exists_native_complementary_plane (A : ℂ →L[ℝ] E4) (hA : Injective A) :
    ∃ (B : ℂ →L[ℝ] E4) (E : (ℂ × ℂ) ≃L[ℝ] E4),
      (∀ u, E (u, 0) = A u) ∧ (∀ v, E (0, v) = B v) ∧
      IsCompl A.range B.range ∧
      ∃ b : Module.Basis (Fin 2) ℝ (E4 ⧸ A.range),
        b 0 = Submodule.Quotient.mk (B 1) ∧
        b 1 = Submodule.Quotient.mk (B Complex.I) := by
  obtain ⟨c⟩ := rawTarget_holds A hA
  exact ⟨c.normal, c.equiv, c.equiv_left, c.equiv_right, c.complementary_ranges,
    c.quotientBasis, c.quotientBasis_zero, c.quotientBasis_one⟩

/-- C3's actual coordinate codomain, with no chosen complement as input. -/
theorem exists_ambient_complementary_plane (A : ℂ →L[ℝ] Ambient) (hA : Injective A) :
    ∃ (B : ℂ →L[ℝ] Ambient) (E : (ℂ × ℂ) ≃L[ℝ] Ambient),
      (∀ u, E (u, 0) = A u) ∧ (∀ v, E (0, v) = B v) ∧
      IsCompl A.range B.range ∧
      ∃ b : Module.Basis (Fin 2) ℝ (Ambient ⧸ A.range),
        b 0 = Submodule.Quotient.mk (B 1) ∧
        b 1 = Submodule.Quotient.mk (B Complex.I) := by
  obtain ⟨c⟩ := ambientTarget_holds A hA
  exact ⟨c.normal, c.equiv, c.equiv_left, c.equiv_right, c.complementary_ranges,
    c.quotientBasis, c.quotientBasis_zero, c.quotientBasis_one⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem quotient_normal_columns_linearIndependent (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    LinearIndependent ℝ (fun i : Fin 2 =>
      (Submodule.Quotient.mk (normalColumn hV A hA (Complex.basisOneI i)) : V ⧸ A.range)) := by
  simpa only [← actualQuotientBasis_apply hV A hA] using
    (actualQuotientBasis hV A hA).linearIndependent

theorem quotient_normal_columns_span (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    Submodule.span ℝ (range (fun i : Fin 2 =>
      (Submodule.Quotient.mk (normalColumn hV A hA (Complex.basisOneI i)) : V ⧸ A.range))) = ⊤ := by
  simpa only [← actualQuotientBasis_apply hV A hA] using
    (actualQuotientBasis hV A hA).span_eq

/-- The actual native coordinate input in which A is the horizontal inclusion. -/
example : Nonempty (ComplementaryPlane (ContinuousLinearMap.inl ℝ ℂ ℂ)) := by
  exact ambientTarget_holds _ (by intro a b h; exact congrArg Prod.fst h)

end Poincare4D.ActualComplementaryPlane
