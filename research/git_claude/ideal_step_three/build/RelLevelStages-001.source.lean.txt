import RelLevelPair

/-!
# The level criterion, relative and with slabs (proof)

Proof of the frozen `relLevelStagesTarget`: it is the case `C = ∅` of the level criterion for pairs
(`relLevelPair_holds`). The lead's own direct proof (probe draft `dev/drafts/RelLevelStages.lean.draft.txt`, never
officially compiled) is superseded by this derivation.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.RelLevelStages

open Set
open Poincare4D.BingShrinking (NearHomeomorphismRel)

/-- **The level criterion, relative and with slabs.** -/
theorem relLevelStages_holds : relLevelStagesTarget := by
  intro X Y _ _ _ _ f hf hsurj A hyp ε hε
  obtain ⟨e, h1, h2, -⟩ :=
    relLevelPair_holds hf hsurj A ∅ isClosed_empty (by rw [frontier_empty]; exact empty_subset A) hyp ε hε
  exact ⟨e, h1, h2⟩

end Poincare4D.RelLevelStages
