import IsolatedSelfPlumbingCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing ActualDoublePointNormalForm
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Absence of actual three-source coincidences supplies the exact TWO
preimages of an existing distinct self-pair. No uniqueness premise is assumed. -/
theorem no_self_triples_two_preimages {X : Type} (f : ℂ → X) (S : Set ℂ)
    (hNo : selfTriples f S=∅) (x y : ℂ) (hx : x∈S) (hy : y∈S)
    (hxy : x≠y) (hEq : f x=f y) :
    ∀ z∈S, f z=f x → z=x ∨ z=y := by
  intro z hz heq
  by_cases hzX : z=x
  · exact Or.inl hzX
  by_cases hzY : z=y
  · exact Or.inr hzY
  have hBad : (x,y,z)∈selfTriples f S :=
    ⟨hx,hy,hz,hxy,Ne.symm hzX,Ne.symm hzY,hEq,heq.symm⟩
  rw [hNo] at hBad
  exact False.elim hBad

/-- Every actual INTERIOR self-pair of the actual transverse, triple-free
immersion supplies the genuine same-map self-plumbing. -/
theorem interiorSelfPlumbingTarget_holds : interiorSelfPlumbingTarget := by
  intro X _ _ _ _ f hf S hS hInt hTrans hNo x hx y hy hxy hEq
  have hxS := interior_subset hx
  have hyS := interior_subset hy
  obtain ⟨hDisjoint,hSpan⟩ := hTrans x hxS y hyS hxy hEq
  have hCompl : IsCompl (mfderiv IPlane JFour f x).range
      (((tangentTransport hEq.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range) :=
    ⟨hDisjoint,codisjoint_iff.mpr hSpan⟩
  have hNative := nativeComplementaryDifferenceTarget_holds X f f x y hEq.symm hCompl
  exact isolatedSelfPlumbingTarget_holds X f hf S hS x y (f x) rfl hEq.symm hxy
    hx hy (hInt x hxS) hNative (no_self_triples_two_preimages f S hNo x y hxS hyS hxy hEq)

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.no_self_triples_two_preimages
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.interiorSelfPlumbingTarget_holds
