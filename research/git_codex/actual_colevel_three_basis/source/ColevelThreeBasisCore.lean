import ColevelThreeAssembly

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualColevelThreeBasis

/-- Complete frozen H3 target with the existing source class, genuine local
models, true finite excision and SAME a supplied internally. -/
theorem colevelThreeBasisTarget_holds : colevelThreeBasisTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A a hg
  exact colevelThreeBasisMap_bijective F A a hg

#print axioms colevelThreeBasisTarget_holds
end Poincare4D.ActualColevelThreeBasis
