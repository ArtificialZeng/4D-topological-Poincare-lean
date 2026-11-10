import Section10SkeletonTarget

/-!
ONLY previously available implications of the conditional §10 skeleton.
The original theorem is INCOMPLETE. No H1--H8 node is proved here.
There is deliberately no theorem for any of the open geometric links.
-/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10Skeleton
open OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- H7→H8 on the literal W, using the already proved exhaustion construction. -/
theorem H7_to_H8 (R : OriginalRealization U) : H7Target R → H8Target R := by
  rintro ⟨C⟩
  exact ProperExhaustionProduct.properExhaustionProductTarget_holds _ _ C.exhaustion

/-- The same implication under the EXISTING terminal quantifiers. -/
theorem ownH7_to_ownH8 : OwnH7Target → OwnH8Target :=
  TopChainTerminal.originalRealizationTerminal_holds.{0}.2

universe u
/-- H8's universally quantified producer→H9. This is the existing conditional
terminal, with no independent claim that such a producer exists. -/
theorem ownH8_to_H9 : OwnH8Target → H9Target.{u} :=
  TopChainTerminal.originalRealizationTerminal_holds.{u}.1

/-- Consolidated conditional endpoint. This does NOT prove H9Target. -/
theorem ownH7_to_H9 : OwnH7Target → H9Target.{u} :=
  fun h => ownH8_to_H9 (ownH7_to_ownH8 h)

end Poincare4D.Section10Skeleton
