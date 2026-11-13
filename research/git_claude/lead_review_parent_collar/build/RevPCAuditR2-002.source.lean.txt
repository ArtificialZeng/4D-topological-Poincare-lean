import RevPCPlugR2
import PCollConeModel
import PCollR2Sanity
/-! Reviewer audit, revision 2. -/
open Poincare4D
#print axioms RevPC.seamCollar_of_plugR2
#print axioms RevPC.ParentCollarR2.restrict
#print axioms ParentCollarLead.coneModel_strictAnti
#print axioms ParentCollarLead.coneModel2_injective
#print axioms ParentCollarLead.jPolarR2_core
/-- `pcollA2TargetR2` follows from one collar per tube by restriction (κ decoupled). -/
example : (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ), Nonempty (ParentCollarLead.ParentCollarR2 sign k N)) →
    ParentCollarLead.pcollA2TargetR2 := by
  intro h n sign k N ε₀ hε₀
  obtain ⟨P⟩ := h n sign k N
  exact ⟨RevPC.ParentCollarR2.restrict P (min ε₀ P.ε) (lt_min hε₀ P.ε_pos) (min_le_right _ _), min_le_left _ _⟩
