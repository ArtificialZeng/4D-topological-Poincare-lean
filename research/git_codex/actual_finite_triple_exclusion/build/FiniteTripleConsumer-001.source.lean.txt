import FiniteTripleExclusionFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalTripleExclusion

/-- Independently elaborated literal raw consumer. -/
theorem original_finite_triple_exclusion
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (htrans : NativeSelfTransverse d S) (hprotected : InjOn d (S \ U)) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S,Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S,JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β S ∧ RelativeReplacement d β U ∧
      selfTriples β S=∅ ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite :=
  finiteTripleExclusionTarget_holds X d hd S U hS hU himm hint htrans hprotected

/-- Semantic consumer states absence of three ORIGINAL source preimages
directly, without hiding it in the ordered-triple set definition. -/
theorem original_three_distinct_preimages_absent
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (htrans : NativeSelfTransverse d S) (hprotected : InjOn d (S \ U)) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S,Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S,JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β S ∧ RelativeReplacement d β U ∧
      (∀ x∈S,∀ y∈S,∀ z∈S,x≠y → x≠z → y≠z → ¬(β x=β y ∧ β x=β z)) ∧
      (selfPairs β S).Finite ∧ ActualPairInvolution β S ∧ (doublePointImages β S).Finite := by
  obtain ⟨β,hβ,hr,hi,ht,hrel,hno,hpairs⟩ :=
    original_finite_triple_exclusion X d hd S U hS hU himm hint htrans hprotected
  refine ⟨β,hβ,hr,hi,ht,hrel,?_,hpairs⟩
  intro x hx y hy z hz hxy hxz hyz heq
  have hmem : (x,y,z)∈selfTriples β S := ⟨hx,hy,hz,hxy,hxz,hyz,heq⟩
  rw [hno] at hmem
  exact hmem

#print axioms original_finite_triple_exclusion
#print axioms original_three_distinct_preimages_absent
end Poincare4D.ActualFiniteTripleExclusion
