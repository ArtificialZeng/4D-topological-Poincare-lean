import ActualEndpointZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionZeroFinish

open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

/-- Arbitrary initial parameter, SAME actual dynamics and entire remaining
time segment. Neither unit speed nor zero-level preservation is assumed. -/
def zeroFinishProperty (S : GeneralComparisonSuspension U H ε) : Prop :=
  ∀ (x : CappedCylinder (U : Set P)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
    H (x,s)=0 → ∀ t ∈ Icc (0 : ℝ) (1-s),
      (S.dynamics.flow (x,s) t).2=s+t ∧ H (S.dynamics.flow (x,s) t)=0

/-- A continuous geometric zero-axis is transported by the SAME retained S
to the literal final zero level, with exact initial/end maps and all-time
physical formula. The geometric zero-axis input is supplied internally by
the later original-chart consumer, never by an original success premise. -/
def axisFinishHomotopyProperty (S : GeneralComparisonSuspension U H ε)
    {X : Type} [TopologicalSpace X]
    (γ : C(unitInterval × X,CappedCylinder (U : Set P))) : Prop :=
  ∃ f₀ f₁ : C(X,{y : CappedCylinder (U : Set P) | H (y,1)=0}),
    (∀x, (f₀ x).val=S.endpointHomeomorph (γ (0,x))) ∧
    (∀x, (f₁ x).val=γ (1,x)) ∧
    ∃ K : f₀.Homotopy f₁,
      ∀s x, (K (s,x)).val=
        (S.dynamics.flow (γ (s,x),(s : ℝ)) (1-(s : ℝ))).1

def zeroFinishTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε), zeroFinishProperty S

def axisFinishHomotopyTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε)
    (X : Type) [TopologicalSpace X]
    (γ : C(unitInterval × X,CappedCylinder (U : Set P)))
    (_hγ : ∀s x, H (γ (s,x),(s : ℝ))=0), axisFinishHomotopyProperty S γ

#print axioms zeroFinishProperty
#print axioms axisFinishHomotopyProperty
#print axioms zeroFinishTarget
#print axioms axisFinishHomotopyTarget

end Poincare4D.ActualSuspensionZeroFinish
