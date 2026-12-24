import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SingleCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Signed bookkeeping for an actual local Casson move. Deleting an
opposite-sign pair need not preserve a previously chosen opposite-sign
involution. It preserves balance by cancellation of finite cardinalities.
Then every disjoint union of new opposite-sign pairs restores balance. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set
open scoped BigOperators

theorem IsAlgebraicallyBalanced.sdiff_balanced
    {α : Type*} {S D : Set α} {sgn : α → ℤ}
    (hS : IsAlgebraicallyBalanced S sgn)
    (hD : IsAlgebraicallyBalanced D sgn) (hDS : D ⊆ S) :
    IsAlgebraicallyBalanced (S \ D) sgn := by
  let Pos (T : Set α) := {x ∈ T | sgn x = 1}
  let Neg (T : Set α) := {x ∈ T | sgn x = -1}
  have hPfin (T : Set α) (hT : T.Finite) : (Pos T).Finite :=
    hT.subset fun x hx => hx.1
  have hNfin (T : Set α) (hT : T.Finite) : (Neg T).Finite :=
    hT.subset fun x hx => hx.1
  have heS : (Pos S).ncard = (Neg S).ncard :=
    Nat.card_congr hS.2.2.some
  have heD : (Pos D).ncard = (Neg D).ncard :=
    Nat.card_congr hD.2.2.some
  have hPos : Pos (S \ D) = Pos S \ Pos D := by
    ext x
    simp only [Pos, Set.mem_setOf_eq, Set.mem_sdiff]
    tauto
  have hNeg : Neg (S \ D) = Neg S \ Neg D := by
    ext x
    simp only [Neg, Set.mem_setOf_eq, Set.mem_sdiff]
    tauto
  have hPs : Pos D ⊆ Pos S := fun x hx => ⟨hDS hx.1,hx.2⟩
  have hNs : Neg D ⊆ Neg S := fun x hx => ⟨hDS hx.1,hx.2⟩
  have hp := Set.ncard_sdiff_add_ncard_of_subset hPs (hPfin S hS.1)
  have hn := Set.ncard_sdiff_add_ncard_of_subset hNs (hNfin S hS.1)
  have he : (Pos (S \ D)).ncard = (Neg (S \ D)).ncard := by
    rw [hPos,hNeg]
    omega
  letI : Fintype (Pos (S \ D)) := (hPfin _ hS.1.sdiff).fintype
  letI : Fintype (Neg (S \ D)) := (hNfin _ hS.1.sdiff).fintype
  refine ⟨hS.1.sdiff, fun x hx => hS.2.1 x hx.1, ⟨?_⟩⟩
  change Pos (S \ D) ≃ Neg (S \ D)
  exact Fintype.equivOfCardEq (by simpa only [Set.fintypeCard_eq_ncard] using he)

/-- A local signed patch replacement preserves the algebraic sum when it
removes a balanced finite subset and inserts a new balanced subset. No
unchanged choice of signed pairing is required. -/
theorem IsAlgebraicallyBalanced.replace_balanced
    {α : Type*} {S D A : Set α} {sgn sgn' : α → ℤ}
    (hS : IsAlgebraicallyBalanced S sgn)
    (hD : IsAlgebraicallyBalanced D sgn) (hDS : D ⊆ S)
    (hA : IsAlgebraicallyBalanced A sgn')
    (hdisj : Disjoint (S \ D) A)
    (hstay : ∀ x ∈ S \ D, sgn' x = sgn x) :
    IsAlgebraicallyBalanced ((S \ D) ∪ A) sgn' := by
  have hrem : IsAlgebraicallyBalanced (S \ D) sgn' :=
    IsAlgebraicallyBalanced.of_equiv (hS.sdiff_balanced hD hDS) (Equiv.refl _) (fun x => hstay _ x.2)
  exact hrem.union_disjoint hA hdisj

/-- Deleting exactly two distinct opposite-sign crossings strictly
decreases the cardinality of the actual finite intersection set. -/
theorem IsAlgebraicallyBalanced.delete_pair
    {α : Type*} {S : Set α} {sgn : α → ℤ} {x y : α}
    (hS : IsAlgebraicallyBalanced S sgn) (hx : x ∈ S) (hy : y ∈ S)
    (hp : sgn x = 1) (hn : sgn y = -1) :
    IsAlgebraicallyBalanced (S \ {x,y}) sgn ∧
      (S \ {x,y}).ncard + 2 = S.ncard := by
  have hne : x ≠ y := fun h => by rw [h,hn] at hp; norm_num at hp
  have hsub : ({x,y} : Set α) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  refine ⟨hS.sdiff_balanced (IsAlgebraicallyBalanced.of_pair x y sgn hne hp hn) hsub,?_⟩
  have hsize : ({x,y} : Set α).ncard = 2 := Set.ncard_pair hne
  simpa only [hsize] using Set.ncard_sdiff_add_ncard_of_subset hsub hS.1

#print axioms IsAlgebraicallyBalanced.sdiff_balanced
#print axioms IsAlgebraicallyBalanced.replace_balanced
#print axioms IsAlgebraicallyBalanced.delete_pair
end Poincare4DModern.Core
