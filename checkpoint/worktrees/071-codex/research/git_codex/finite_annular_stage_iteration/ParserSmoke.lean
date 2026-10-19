import AnnularRecurrenceState
inductive TestPlain : Type where
  | zero : TestPlain
  | next : TestPlain → TestPlain
inductive TestIndexPlain (n : Nat) : Nat → List Nat → Nat → Type 1 where
  | empty : (s : Nat) → TestIndexPlain n s List.nil s
  | append : {s t : Nat} → TestIndexPlain n s List.nil t → TestIndexPlain n s List.nil t
namespace Test
open LashofFiniteAnnularStageIteration
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Poincare4D.Euclidean4 M]
  {φ : LashofFormalSpatialGerms.FormalRepresentative (E := Poincare4D.Euclidean4)
    (LashofRegularGermSSet.Parameter (SimplexCategory.mk 0)) M Poincare4D.Euclidean4 Set.univ}
inductive TestIndex (K : CompactExhaustion M) (n : ℕ) :
    RecurrenceState φ → List (AnnularPiece K n) → RecurrenceState φ → Type 1 where
  | empty : ∀ (state : RecurrenceState φ), TestIndex K n state List.nil state
  | append : {s t : RecurrenceState φ} → {p : AnnularPiece K n} →
      {ps : List (AnnularPiece K n)} →
      (b : BatchStep K n s p) → TestIndex K n b.result ps t →
      TestIndex K n s (p :: ps) t
end Test
