import H3XProbeModels

/-! The smallest B-active rank data, tested in the integral incidence model.
The reference witness has no geometric or anchored realization fields. -/
set_option autoImplicit false
namespace Poincare4D.H3X

open Matrix

/-- Each adjacent X block sees one K column, the minus and plus copies of B1. -/
def minimalKColumn (side : Bool) : Fin 2 := if side then 1 else 0

def minimalIdentified (s : Bool → ℤ) : Prop :=
  ∀ (side : Bool) (v : Fin 1 → ℤ), s side * v 0 = v 0

theorem selected_ident_inhabited : ∃ s : Bool → ℤ, minimalIdentified s := by
  exact ⟨fun _ => 1, fun _ _ => one_mul _⟩

theorem selected_ident_has_two_active_columns :
    minimalKColumn false ≠ minimalKColumn true ∧
      minimalIdentified (fun _ => 1) := by
  exact ⟨by decide, fun _ _ => one_mul _⟩

theorem all_orientations_ident_refuted :
    ¬ ∀ s : Bool → ℤ, (∀ i, IsUnit (s i)) → minimalIdentified s := by
  intro h
  have he := h (fun _ => -1) (fun _ => isUnit_one.neg) false (fun _ => 1)
  norm_num at he

#print axioms selected_ident_inhabited
#print axioms selected_ident_has_two_active_columns
#print axioms all_orientations_ident_refuted
end Poincare4D.H3X
