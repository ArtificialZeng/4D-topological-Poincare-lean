import WhitneyCircleFilling
import ActualDETLevelComponent

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWhitneyCircle
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualDETLevelComponent ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Topology.Morse

section Lift
universe u
variable {V : Type u} [TopologicalSpace V] (A : CleanArcPair V)

theorem right_arc_mem_left_component (t : unitInterval) :
    A.right t ∈ connectedComponent (A.left 0) := by
  rw [A.start]
  exact map_mem_image_component A.right 0 t

/-- Both actual arcs factor into ONE component, using their actual shared
endpoint. Component membership is produced, not an extra input. -/
def componentArcPair : CleanArcPair (connectedComponent (A.left 0)) where
  left := componentLift A.left 0
  right := ⟨fun t => ⟨A.right t,right_arc_mem_left_component A t⟩,
    A.right.continuous.subtype_mk _⟩
  left_injective := fun _ _ h => A.left_injective (congrArg Subtype.val h)
  right_injective := fun _ _ h => A.right_injective (congrArg Subtype.val h)
  start := Subtype.ext A.start
  finish := Subtype.ext A.finish
  cross := fun s t h => A.cross s t (congrArg Subtype.val h)

/-- No change to the actual Whitney circle after passing to the component. -/
theorem component_circle_val (z : Circle) :
    (circleMap (componentArcPair A) z).val = circleMap A z := by
  change (if 0 ≤ (z : ℂ).im then (componentArcPair A).left (circleTime z)
    else (componentArcPair A).right (circleTime z)).val =
      (if 0 ≤ (z : ℂ).im then A.left (circleTime z) else A.right (circleTime z))
  split_ifs <;> rfl
end Lift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Named unresolved G input on the literal selected component, not on W. -/
def ActualWorkingComponentSC (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (c : ℝ) (v₀ : FullLevel U g c) : Prop :=
  SimplyConnectedSpace (LevelComponent U g c v₀)

/-- Conditional T core on the original full level. W02 supplies the actual
connected four-manifold; the explicitly named G premise supplies its SC.
The resulting disk takes values in that SAME component of the SAME W. -/
theorem actual_component_whitney_circle_core
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)
    (A : CleanArcPair (FullLevel U g c))
    (hSC : ActualWorkingComponentSC U g c (A.left 0)) :
    ComponentEnvironment U g c (A.left 0) ∧
    ∃ k : C(Circle,LevelComponent U g c (A.left 0)),
      IsClosedEmbedding k ∧ (∀ z, (k z).val = circleMap A z) ∧
      ∃ D : C(ClosedDisk,LevelComponent U g c (A.left 0)),
        ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = k z := by
  let _ : SimplyConnectedSpace (LevelComponent U g c (A.left 0)) := hSC
  obtain ⟨k,hk,htrace,_,D,hD⟩ :=
    whitneyCircleCoreTarget_holds.1 _ (componentArcPair A)
  refine ⟨actual_component_environment U g hg c hrI hrB hrT (A.left 0),k,hk,?_,D,hD⟩
  intro z
  change (k z).val = circleMap A z
  rw [htrace]
  exact component_circle_val A z

end Poincare4D.ActualWhitneyCircle
