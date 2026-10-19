import ProtectedFiniteOriginalData

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
namespace Poincare4D.CountableMorseSourceCheck
open ProperCobordism ProperJointHandles ProtectedFiniteCriticalAttachments
open DifferentialGeometry.Topology.Morse
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v d : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
/-- A genuine resident of the unchanged zero-crossing source. This tiny lemma
illustrates source shape only, not a countable exhaustion or its impossibility. -/
theorem zero_value_source_resident (D : ProtectedFiniteData F u v d)
    (hn : D.data.n=0) (x : SublevelSpace g u) : Nonempty D.model := by
  rw [D.model_of_no_values hn]
  exact ⟨x⟩
end Poincare4D.CountableMorseSourceCheck
#print axioms Poincare4D.CountableMorseSourceCheck.zero_value_source_resident
