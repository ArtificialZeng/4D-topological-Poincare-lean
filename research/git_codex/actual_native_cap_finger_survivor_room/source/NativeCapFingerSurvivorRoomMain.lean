import NativeCapFingerSurvivorRoomCore
import NativeCapFingerSurvivorRoomLiteral
import OriginalQtCapFingerFullWitnessTarget
import NativePairDerivativeAlgebra

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativeCapFingerSurvivorRoom
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)

theorem exact_raw_native_cap_finger_survivor_room :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (β g : ℂ → X) (G : ℝ → ℂ → X) (R : ℝ) (A Pmove : Set ℂ),
    let K := closedBall (0 : ℂ) R
    IsCompact Pmove → Pmove ⊆ A → A ⊆ ball (0 : ℂ) R →
    Continuous g → (∀ t : ℝ, Continuous (G t)) →
    (∀ t : ℝ, EqOn (G t) g Pmoveᶜ) →
    Disjoint A (g ⁻¹' (β '' frontier complexLens)) →
    (∀ x ∈ K, ∀ z ∈ complexLens, G 1 x = β z ↔ x ∉ A ∧ g x = β z) →
    let W := (g '' Pmove ∪ (G 1) '' Pmove)ᶜ
    IsOpen W ∧ β '' frontier complexLens ⊆ W ∧
    (∀ (x : ℂ) (q : X), q ∈ W → (G 1 x = q ↔ g x = q)) ∧
    (((G 1) '' K) ∩ W = (g '' K) ∩ W) ∧
    ((G 1) ⁻¹' W = g ⁻¹' W) ∧
    (K ∩ (G 1) ⁻¹' W = K ∩ g ⁻¹' W) ∧
    (∀ x : ℂ, g x ∈ W → ∀ t : ℝ, (G t) =ᶠ[𝓝 x] g) ∧
    ∀ z ∈ complexLens, ∀ x ∈ K, G 1 x = β z →
      x ∉ A ∧
      (∀ t : ℝ, (G t) =ᶠ[𝓝 x] g) ∧
      G 1 x = g x ∧
      (K ∩ g ⁻¹' {β z} = {x} → K ∩ (G 1) ⁻¹' {β z} = {x}) ∧
      (complexLens ∩ β ⁻¹' {G 1 x} = complexLens ∩ β ⁻¹' {g x}) :=
  nativeCapFingerSurvivorRoomTarget_literal.mp nativeCapFingerSurvivorRoomTarget_holds

theorem exact_raw_native_cap_finger_survivor_right_tangent :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (β g f : ℂ → X) (z x : ℂ),
    f =ᶠ[𝓝 x] g →
    (∀ h : g x = β z, IsCompl (mfderiv IPlane JFour β z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) →
    ∀ h : f x = β z, IsCompl (mfderiv IPlane JFour β z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f x)).range) :=
  nativeCapFingerSurvivorRightTangentTarget_literal.mp nativeCapFingerSurvivorRightTangentTarget_holds

end Poincare4D.ActualNativeCapFingerSurvivorRoom

#print axioms Poincare4D.ActualNativeCapFingerSurvivorRoom.exact_raw_native_cap_finger_survivor_room
#print axioms Poincare4D.ActualNativeCapFingerSurvivorRoom.exact_raw_native_cap_finger_survivor_right_tangent
