import R3CB7ActualPi1
import R3CB8CorrectionReduction
import Lean.Util.CollectAxioms

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34.R2 (AnnulusUnionNegligible)
open B7Exterior (pi1_map_comp)

section
variable {X : Type} [TopologicalSpace X] {n : ℕ} (A : Fin n → Set X)

/-- The portion of the actual outside space left after excluding the first
k annuli in their processing order. -/
def afterDeleting (k : ℕ) : Set X := {x | ∀ i : Fin n, i.val < k → x ∉ A i}

def afterDeletingStep (k : ℕ) : C(↥(afterDeleting A (k+1)),↥(afterDeleting A k)) :=
  ⟨fun x => ⟨x.val,fun i hi => x.property i (by omega)⟩,continuous_subtype_val.subtype_mk _⟩

private def deleteToAmbient (k : ℕ) : C(↥(afterDeleting A k),X) :=
  ⟨Subtype.val,continuous_subtype_val⟩

omit [TopologicalSpace X] in
theorem afterDeleting_all : afterDeleting A n = (⋃ i, A i)ᶜ := by
  ext x
  change (∀ i : Fin n, i.val < n → x ∉ A i) ↔ x ∉ ⋃ i, A i
  simp only [mem_iUnion,not_exists]
  exact ⟨fun h i => h i i.isLt,fun h i _ => h i⟩

/-- A deletion theorem at each step composes to the required inclusion into
the collar exterior, at every basepoint of the final complement. -/
theorem annulusUnion_negligible_of_ordered_steps
    (hc : PathConnectedSpace ↥(afterDeleting A n))
    (h : ∀ k < n, ∀ x, Function.Bijective (FundamentalGroup.map (afterDeletingStep A k) x)) :
    AnnulusUnionNegligible (⋃ i, A i) := by
  have R : ∀ k ≤ n, ∀ x, Function.Bijective (FundamentalGroup.map (deleteToAmbient A k) x) := by
    intro k hk
    induction k with
    | zero =>
      intro x
      let e : ↥(afterDeleting A 0) ≃ₜ X :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ }
      exact B7Exterior.equiv_pi1 e.toHomotopyEquiv x
    | succ k ih =>
      intro x
      have e : deleteToAmbient A (k+1) =
          (deleteToAmbient A k).comp (afterDeletingStep A k) := rfl
      rw [e,pi1_map_comp]
      exact (ih (by omega) (afterDeletingStep A k x)).comp (h k (by omega) x)
  let P (s : Set X) : Prop :=
    PathConnectedSpace ↥s ∧ ∀ x : ↥s,
      Function.Bijective (FundamentalGroup.map
        (⟨Subtype.val,continuous_subtype_val⟩ : C(↥s,X)) x)
  change P ((⋃ i, A i)ᶜ)
  have H : P (afterDeleting A n) := ⟨hc,R n le_rfl⟩
  exact Eq.mp (congrArg P (afterDeleting_all A)) H

end
end Poincare4D.Row34R31

open Lean Elab Command in
run_cmd do
  let used ← collectAxioms ``Poincare4D.Row34R31.annulusUnion_negligible_of_ordered_steps
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for axiomName in used do
    unless allowed.contains axiomName do
      throwError "Unexpected annulus deletion axiom {axiomName}"
  logInfo m!"R3C_ANNULUS_PI1_PASS {used}"
