import Poincare4D.Freedman.Smoothing.Microbundle.BundleMapLocalEquivalence

/-! Pointwise control for the actual open restriction produced by Milnor 6.4. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle.BundleMapRepresentative

open Set Topology
open scoped ContinuousMap

variable {E B T T' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [TopologicalSpace T]
  [TopologicalSpace T'] {ξ : Microbundle E B T} {η : Microbundle E B T'}

/-- The produced germ equivalence agrees with the given representative on its
actual source, which is a subset of the original source. Openness is proved,
not supplied as an input. This controls inverse germs as well. -/
theorem exists_controlled_germEquiv
    (F : BundleMapRepresentative ξ η (ContinuousMap.id B)) :
    ∃ g : GermEquiv ξ η, g.chart.source ⊆ F.source ∧
      ∀ z ∈ g.chart.source, g.chart z = F.toFun z := by
  classical
  obtain ⟨U, hU, hUF, hsU, ho⟩ := F.exists_open_restriction_of_identity_base
  let R := F.restrict U hU hUF hsU
  let g := R.toGermEquivOfOpen ho
  refine ⟨g, ?_, ?_⟩
  · by_cases hT : IsEmpty T
    · let := hT
      intro z
      exact isEmptyElim z
    · simp only [g, toGermEquivOfOpen, dite_eq_right hT]
      exact hUF
  · by_cases hT : IsEmpty T
    · let := hT
      intro z
      exact isEmptyElim z
    · intro z _
      simp only [g, toGermEquivOfOpen, dite_eq_right hT]
      rfl

end PunctureSmoothing.Microbundle.BundleMapRepresentative
