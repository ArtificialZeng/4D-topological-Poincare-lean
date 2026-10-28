import IsolatedMixedPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open Set Function
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualDoublePointNormalForm

/-- Complementary ORIGINAL native derivative ranges supply the mixed-difference
witness (u,-v); the left equality transport is literally reflexive. -/
theorem nativeComplementaryDifferenceTarget_holds : nativeComplementaryDifferenceTarget := by
  intro X _ _ _ _ f g x y h hc
  let A : ℂ →L[ℝ] TangentSpace JFour (f x) := mfderiv IPlane JFour f x
  let B : ℂ →L[ℝ] TangentSpace JFour (f x) :=
    (tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)
  have hsum : A.range ⊔ B.range=⊤ := hc.sup_eq_top
  intro w
  have hw : w∈A.range ⊔ B.range := by rw [hsum]; trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hw
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨(u,-v),?_⟩
  have hvalue : nativeDifference f g x y (f x) rfl h (u,-v)=A u+B v := by
    change A u - B (-v) = A u + B v
    rw [map_neg,sub_neg_eq_add]
  exact hvalue.trans hab

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget_holds
