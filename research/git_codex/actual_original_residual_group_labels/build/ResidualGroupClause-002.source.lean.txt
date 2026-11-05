import ResidualGroupClauseLiteral
import Mathlib.Data.Fintype.BigOperators

noncomputable section
set_option autoImplicit false
open Topology
open scoped BigOperators Classical

namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w j

/-- Every label uses the actual source-pair equivalence and the constant
reserved whiskers. The supplied same-label pairs cancel coefficientwise. -/
theorem actual_residual_group_clause : residualGroupClauseTarget.{u,v,w,j} := by
  intro A B X J _ _ _ _ _ _ S f E qUnit y0 hu hNone mu sigmaUnit W hPair
  let leftPath (i : Option (Sum J J)) : Path W.leftAnchor (E i).val.1 :=
    PathConnectedSpace.somePath _ _
  let rightPath (i : Option (Sum J J)) : Path W.rightAnchor (E i).val.2 :=
    PathConnectedSpace.somePath _ _
  let L (i : Option (Sum J J)) : FundamentalGroup X W.base :=
    whiskeredIntersectionLabel W (E i).property (leftPath i) (rightPath i)
  have hAll (i : Option (Sum J J)) (p : Path W.leftAnchor (E i).val.1)
      (q : Path W.rightAnchor (E i).val.2) :
      L i = whiskeredIntersectionLabel W (E i).property p q :=
    whiskered_label_source_choice W (E i).property (leftPath i) p (rightPath i) q
  have hUnitLabel : whiskeredIntersectionLabel W hu (Path.refl qUnit) (Path.refl y0)=1 := by
    unfold whiskeredIntersectionLabel
    let R : Path W.base (S qUnit) := (Path.refl (f y0)).cast rfl hu
    have hLeft : leftApproach W (Path.refl qUnit)=R := by
      apply Path.ext
      funext t
      change (R.trans ((Path.refl qUnit).map S.continuous)) t=R t
      rw [Path.trans_apply]
      split_ifs
      · rfl
      · exact hu
    have hRight : rightApproach W hu (Path.refl y0)=R := by
      apply Path.ext
      funext t
      change ((Path.refl (f y0)).trans ((Path.refl y0).map f.continuous)) t=f y0
      rw [Path.trans_apply]
      split_ifs <;> rfl
    rw [hLeft,hRight]
    exact congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_symm R))
  have hUnit : L none=1 := by
    let hit := E none
    have hHit : hit=⟨(qUnit,y0),hu⟩ := Subtype.ext hNone
    change whiskeredIntersectionLabel W hit.property
      (PathConnectedSpace.somePath W.leftAnchor hit.val.1)
      (PathConnectedSpace.somePath W.rightAnchor hit.val.2)=1
    rw [hHit]
    exact (whiskered_label_source_choice W hu _ (Path.refl qUnit) _ (Path.refl y0)).trans hUnitLabel
  have hPairs (k : J) : L (some (Sum.inl k)) = L (some (Sum.inr k)) :=
    hPair k (leftPath _) (leftPath _) (rightPath _) (rightPath _)
  have hZero : (∑ k, Finsupp.single (L (some (Sum.inl k))) (-mu k)) +
      (∑ k, Finsupp.single (L (some (Sum.inr k))) (mu k)) = 0 := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    rw [hPairs k, ←Finsupp.single_add, neg_add_cancel, Finsupp.single_zero]
  refine ⟨L,hAll,hUnit,hPairs,?_⟩
  intro sign
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  change Finsupp.single (L none) sigmaUnit +
      ((∑ k, Finsupp.single (L (some (Sum.inl k))) (-mu k)) +
        (∑ k, Finsupp.single (L (some (Sum.inr k))) (mu k))) =
    Finsupp.single (1 : FundamentalGroup X W.base) sigmaUnit
  rw [hUnit,hZero,add_zero]

theorem actual_residual_group_clause_literal :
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
           Finsupp.single (1 : FundamentalGroup X W.base) sigmaUnit) :=
  residualGroupClause_contract_iff.mp actual_residual_group_clause

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.actual_residual_group_clause
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.actual_residual_group_clause_literal
