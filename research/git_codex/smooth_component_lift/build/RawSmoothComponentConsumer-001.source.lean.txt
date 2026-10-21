import ActualSmoothComponentFactor

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.SmoothComponentLift
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth ActualDETLevelComponent
open DifferentialGeometry.Topology.Morse

example : smoothComponentLiftTarget := smoothComponentLiftTarget_holds
example : actualSmoothComponentFactorTarget := actualSmoothComponentFactorTarget_holds

section Native
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)
  {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  [TopologicalSpace X] [ChartedSpace G X] [PreconnectedSpace X]

/-- Raw original-W consumer: the whole connected smooth sheet/tube map,
its literal ambient values, closed embedding and injective differential all
factor through ONE specified component atlas. No smooth lift is an input. -/
theorem original_whole_map_smooth_component_consumer
    (a : C(X,CappedCylinder (U : Set P))) (hlevel : ∀ x, g (a x)=c) (x₀ : X)
    (ha : ContMDiff J nativeModel ∞ a) :
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT ⟨a x₀,hlevel x₀⟩
    ∃ b : C(X,LevelComponent U g c (⟨a x₀,hlevel x₀⟩ : FullLevel U g c)),
      ContMDiff J (𝓡∂ 4) ∞ b ∧
      (∀ x, (b x).val.val=a x) ∧
      (IsClosedEmbedding a → IsClosedEmbedding b) ∧
      ∀ x, Function.Injective (mfderiv J nativeModel a x) →
        Function.Injective (mfderiv J (𝓡∂ 4) b x) := by
  let _ := actualComponentChartedSpace U g hg c hrI hrB hrT ⟨a x₀,hlevel x₀⟩
  refine ⟨actualAmbientComponentLift U g c a hlevel x₀,
    actualAmbientComponentLift_smooth U g hg c hrI hrB hrT J a hlevel x₀ ha,
    fun _ => rfl,?_,?_⟩
  · exact actualAmbientComponentLift_isClosedEmbedding U g c a hlevel x₀
  · intro x hi
    exact actualAmbientComponentLift_injective_mfderiv U g hg c hrI hrB hrT J a hlevel x₀ ha x hi
end Native

end Poincare4D.SmoothComponentLift

#print axioms Poincare4D.SmoothComponentLift.smoothComponentLiftTarget_holds
#print axioms Poincare4D.SmoothComponentLift.actualSmoothComponentFactorTarget_holds
#print axioms Poincare4D.SmoothComponentLift.original_whole_map_smooth_component_consumer
