import IntegerWholeBoundaryTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualIntegerWholeBoundaryIndex
open ActualIntegerFramingObstruction RectangleRadialExcision ActualIntegerFrequencyQuotient
open ActualTwistWholeBoundaryIndex ActualRectangleBoundaryClock ActualMultifrequencyBoundaryWinding
open ActualWindingSourcePower ActualOriginalBoundaryRatioExcision RectangleExcisionTakeover

theorem Rcircle_one : (Rcircle (1:Circle):ℂ)= -Complex.I := by
  simp [Rcircle,reading,denominator,ActualMultifrequencyBoundaryWinding.radius,Complex.equivRealProdCLM_symm_apply]

def actualModelBoundary (m:ℤ) (b:Circle ≃ₜ frontier RectangleRadialExcision.rectangle) :
    C(Circle,Punctured) :=
  (Rcircle.comp (sourcePower m)).comp (rectangleClock.comp ⟨b,b.continuous⟩)

theorem actualModelBoundary_value (m:ℤ)
    (b:Circle ≃ₜ frontier RectangleRadialExcision.rectangle) (z:Circle) :
    (actualModelBoundary m b z:ℂ)=
      multiReading m (planeOf (b z).val) ClosedBoundaryTwistPatch.e1 := by
  let q := b z
  change (Rcircle (clockValue q ^ m):ℂ)=_
  by_cases hb:q.val.im=0
  · rw [clock_bottom q hb,Rcircle_bottomReading]
    change bottomReading m q.val.re=multiReading m (q.val.re,q.val.im) ClosedBoundaryTwistPatch.e1
    rw [hb,bottom_reading_formula]
  · have hs:q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 := by
      rcases frontier_rectangle_sides q with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hb h).elim
      · exact Or.inr (Or.inr h)
    rw [clock_sides q hs,one_zpow,Rcircle_one]
    change -Complex.I=multiReading m (q.val.re,q.val.im) ClosedBoundaryTwistPatch.e1
    rcases hs with h|h|h
    · rw [h,left_edge_reading]
    · rw [h,right_edge_reading]
    · rw [h,top_edge_reading]

theorem actualModelBoundary_winding (m:ℤ) (τ:ℝ) (h0:0<τ) (h1:τ<1)
    (b:Circle ≃ₜ frontier RectangleRadialExcision.rectangle)
    (hb:∀z,(b z).val=boundaryPoint τ z) :
    integerWinding (actualModelBoundary m b)= -m := by
  unfold actualModelBoundary
  rw [integerWinding_comp,Rcircle_power_winding,rectangleClock_winding τ h0 h1 b hb,mul_one]

theorem integerWholeBoundaryIndexTarget_holds : integerWholeBoundaryIndexTarget := by
  intro τ h0 h1
  obtain ⟨_,b,hb,_⟩ := scalarToFullTarget_holds scalarInput_produced τ h0 h1
  exact ⟨b,hb,fun m=>⟨actualModelBoundary m b,actualModelBoundary_value m b,
    actualModelBoundary_winding m τ h0 h1 b hb⟩⟩

#print axioms integerWholeBoundaryIndexTarget_holds
end Poincare4D.ActualIntegerWholeBoundaryIndex
