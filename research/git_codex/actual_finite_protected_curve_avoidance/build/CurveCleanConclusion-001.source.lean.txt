import CurveMasterRegions

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ActualProtectedCurveAvoidance

/-- The genuine compact residual/core partition plus uniform near-diagonal
injectivity clears ALL original curve parameters, not just finitely many centres. -/
theorem curve_clean_of_separation_and_processed
    {X : Type} {m n : ℕ} (β : ℂ → X) (c : Fin m → ℝ → ℂ)
    (S U : Set ℂ) (hcurve : ∀ i,MapsTo (c i) (Icc (0:ℝ) 1) (S \ U))
    (ε : ℝ) (label : Fin n → Fin m) (A : Fin n → Set CurvePair)
    (hsep : ∀ x∈S,∀ y∈S,dist x y<ε → β x=β y → x=y)
    (hfree : ∀ i,CurveFreeOn β (c i)
      (processedCurveRegion (residualCurveRegion c S ε label A) label A i n)) :
    ∀ i,∀ t∈Icc (0:ℝ) 1,∀ z∈S,β (c i t)=β z → c i t=z := by
  intro i t ht z hz heq
  by_contra hne
  have hdist : ε ≤ dist (c i t) z := by
    by_contra h
    exact hne (hsep _ (hcurve i ht).1 _ hz (lt_of_not_ge h) heq)
  let q : CurvePair := (t,z)
  apply hfree i q ?_ heq
  by_cases h : q∈curveCoreCover label A i
  · obtain ⟨j,hji,hq⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨j,hji,j.isLt,interior_subset hq⟩)
  · exact Or.inl ⟨⟨⟨ht,hz⟩,hdist⟩,h⟩

end Poincare4D.ActualFiniteProtectedCurveAvoidance
