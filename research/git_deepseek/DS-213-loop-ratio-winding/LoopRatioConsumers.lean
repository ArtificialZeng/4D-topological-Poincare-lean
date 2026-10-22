import LoopRatioCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualLoopRatioWinding
open ActualIntegerFramingObstruction

/-- Literal full raw target; the quotient is the original pointwise complex division. -/
theorem loopRatioWindingTarget_expanded :
  (∀ (c' c : C(Circle,Punctured)) (u : Circle),
    (loopQuotient c' c u).val=(c' u).val/(c u).val) ∧
  (∀ c' c : C(Circle,Punctured),
    integerWinding (loopQuotient c' c)=integerWinding c'-integerWinding c) ∧
  (∀ c : C(Circle,Punctured),loopQuotient c c=unitLoop) ∧
  (∀ a : Punctured,integerWinding (ContinuousMap.const Circle a)=0) ∧
  (∀ (c' c : C(Circle,Punctured)) (u : Circle),
    c' u=c u → (loopQuotient c' c u).val=1) := loopRatioWindingTarget_holds

/-- Actual excision consumer: original new/old boundary coordinate loops, ratio=1
where those coordinate values really agree, and the genuine winding difference. -/
theorem quotient_relative_boundary_consumer (c' c : C(Circle,Punctured))
    (E : Set Circle) (heq : EqOn c' c E) :
    EqOn (fun u => (loopQuotient c' c u).val) (fun _ => (1:ℂ)) E ∧
    integerWinding (loopQuotient c' c)=integerWinding c'-integerWinding c := by
  refine ⟨fun u hu => loopRatioWindingTarget_holds.2.2.2.2 c' c u (heq hu),
    loopRatioWindingTarget_holds.2.1 c' c⟩

#print axioms loopRatioWindingTarget_expanded
#print axioms quotient_relative_boundary_consumer
end Poincare4D.ActualLoopRatioWinding
