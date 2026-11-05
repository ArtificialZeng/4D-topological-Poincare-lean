import FixedRoundingRadialComparisonMain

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

/-- True final native regularity AND both actual original end restrictions. -/
def finalLevelRegularity {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) : Prop :=
  (∀x,g x=α → ¬IsCriticalPointAt nativeModel g x) ∧
  (∀x : P,g (bottom (U:Set P) x)=α →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P=>g (bottom (U:Set P) y)) x) ∧
  (∀x : U,g (top (U:Set P) x)=α →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U=>g (top (U:Set P) y)) x)

/-- SAME actual suspension supplies the spatial rate and end tangency.
No successful regularity or tangent lift is an outer premise. -/
def suspensionFinalRegularityTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U:Set P)×ℝ→ℝ) (ε : ℝ)
    (_S : GeneralComparisonSuspension U H ε)
    (g : CappedCylinder (U:Set P)→ℝ)
    (_hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α : ℝ) (_hone : ∀x,H (x,1)=g x-α),
    finalLevelRegularity U g α

/-- Original fixed A/S application internally supplies the actual t1 formula.
No original regularity/band/flow/smooth-level chart success is assumed. -/
def normalizedFinalRegularityTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (_S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (_hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g),
    finalLevelRegularity U g (c+A.b/4)

#print axioms finalLevelRegularity
#print axioms suspensionFinalRegularityTarget
#print axioms normalizedFinalRegularityTarget
end Poincare4D.ActualSuspensionFinalRegularity
