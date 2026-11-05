import GroupLabelAnchor
import SimplyConnectedSourceComparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic

noncomputable section
set_option autoImplicit false
open Topology
open scoped BigOperators Classical

namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w j

/-- The actual labeled ledger with constant whiskers at the retained unit hit. -/
def selectedResidualWhiskerClause {A : Type u} {B : Type v} {X : Type w} {J : Type j}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [Fintype J]
    (S : C(A,X)) (f : C(B,X))
    (E : Option (Sum J J) ≃ {p : A × B // S p.1=f p.2})
    (qUnit : A) (y0 : B) (hu : S qUnit=f y0) (mu : J → ℤ) (sigmaUnit : ℤ) : Prop :=
  let W := retainedUnitWhiskers S f qUnit y0 hu
  ∃ L : Option (Sum J J) → FundamentalGroup X W.base,
    (∀ i (p : Path W.leftAnchor (E i).val.1) (q : Path W.rightAnchor (E i).val.2),
      L i = whiskeredIntersectionLabel W (E i).property p q) ∧
    L none = 1 ∧
    (∀ k, L (some (Sum.inl k)) = L (some (Sum.inr k))) ∧
    (let sign : Option (Sum J J) → ℤ := fun
       | none => sigmaUnit
       | some (Sum.inl k) => -mu k
       | some (Sum.inr k) => mu k
     ∑ i, Finsupp.single (L i) (sign i) =
       Finsupp.single (1 : FundamentalGroup X W.base) sigmaUnit)

/-- The generic bookkeeping consumer. Pair equality comes from geometry in the
original application, and the entire labeled ledger is an output. -/
def residualGroupClauseTarget : Prop :=
  ∀ (A : Type u) (B : Type v) (X : Type w) (J : Type j)
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [SimplyConnectedSpace A] [SimplyConnectedSpace B] [Fintype J]
    (S : C(A,X)) (f : C(B,X))
    (E : Option (Sum J J) ≃ {p : A × B // S p.1=f p.2})
    (qUnit : A) (y0 : B) (hu : S qUnit=f y0),
    (E none).val=(qUnit,y0) →
    ∀ (mu : J → ℤ) (sigmaUnit : ℤ),
      let W := retainedUnitWhiskers S f qUnit y0 hu
      (∀ (k : J)
        (pL : Path W.leftAnchor (E (some (Sum.inl k))).val.1)
        (pU : Path W.leftAnchor (E (some (Sum.inr k))).val.1)
        (qL : Path W.rightAnchor (E (some (Sum.inl k))).val.2)
        (qU : Path W.rightAnchor (E (some (Sum.inr k))).val.2),
        whiskeredIntersectionLabel W (E (some (Sum.inl k))).property pL qL =
          whiskeredIntersectionLabel W (E (some (Sum.inr k))).property pU qU) →
      selectedResidualWhiskerClause S f E qUnit y0 hu mu sigmaUnit

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.selectedResidualWhiskerClause
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.residualGroupClauseTarget
