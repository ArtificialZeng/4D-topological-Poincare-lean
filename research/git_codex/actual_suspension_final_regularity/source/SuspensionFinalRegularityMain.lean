import SuspensionFinalRegularityCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionFinalRegularity
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport NativeJointSuspension
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualJointGlobalRegularFamily
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual SAME-S final native/bottom/top regularity; every field is internally supplied. -/
theorem actual_suspension_final_regularity : suspensionFinalRegularityTarget :=
  suspensionFinalRegularityTarget_holds

/-- Full original fixed-A normalized-family application; no new regularity success input. -/
theorem actual_normalized_final_regularity : normalizedFinalRegularityTarget :=
  normalizedFinalRegularityTarget_holds

/-- Complete generic raw with ALL three final-stratum property fields inlined. -/
theorem actual_suspension_final_regularity_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U:Set P)×ℝ→ℝ) (ε : ℝ)
    (_S : GeneralComparisonSuspension U H ε)
    (g : CappedCylinder (U:Set P)→ℝ)
    (_hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α : ℝ) (_hone : ∀x,H (x,1)=g x-α),
    (∀x,g x=α → ¬IsCriticalPointAt nativeModel g x) ∧
  (∀x : P,g (bottom (U:Set P) x)=α →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P=>g (bottom (U:Set P) y)) x) ∧
  (∀x : U,g (top (U:Set P) x)=α →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U=>g (top (U:Set P) y)) x) := actual_suspension_final_regularity

/-- Complete normalized raw with the ALL three physical-stratum outputs inlined. -/
theorem actual_normalized_final_regularity_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (_S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (_hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g),
    (∀x,g x=(c+A.b/4) → ¬IsCriticalPointAt nativeModel g x) ∧
  (∀x : P,g (bottom (U:Set P) x)=(c+A.b/4) →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P=>g (bottom (U:Set P) y)) x) ∧
  (∀x : U,g (top (U:Set P) x)=(c+A.b/4) →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U=>g (top (U:Set P) y)) x) := actual_normalized_final_regularity

#print axioms actual_suspension_final_regularity
#print axioms actual_normalized_final_regularity
#print axioms actual_suspension_final_regularity_literal
#print axioms actual_normalized_final_regularity_literal
end Poincare4D.ActualSuspensionFinalRegularity
