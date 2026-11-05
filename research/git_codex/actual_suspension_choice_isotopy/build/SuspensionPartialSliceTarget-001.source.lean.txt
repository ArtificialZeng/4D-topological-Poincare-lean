import ZeroFinishCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionChoiceIsotopy

open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

/-- Spatial slices of the SAME genuine suspension, including their actual
backward formula. Joint continuity, inverses and zero correspondence are
outputs; the product flow and time tracking are never success inputs. -/
def partialSliceProperty (S : GeneralComparisonSuspension U H ε)
    (h : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P)) : Prop :=
  (∀s x,h s x=(S.dynamics.flow (x,(s:ℝ)) (1-(s:ℝ))).1) ∧
  (∀s y,(h s).symm y=(S.dynamics.flow (y,1) ((s:ℝ)-1)).1) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => h sx.1 sx.2) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (h sx.1).symm sx.2) ∧
  h 0=S.endpointHomeomorph ∧
  h 1=Homeomorph.refl (CappedCylinder (U : Set P)) ∧
  (∀s x,
    (h s x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    (h s x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
  (∀s x,
    ((h s).symm x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    ((h s).symm x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
  (∀s x,x∉S.active → h s x=x ∧ (h s).symm x=x) ∧
  ∀s x,H (h s x,1)=0 ↔ H (x,(s:ℝ))=0

def partialSliceTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε),
    ∃h : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
      partialSliceProperty S h

#print axioms partialSliceProperty
#print axioms partialSliceTarget
end Poincare4D.ActualSuspensionChoiceIsotopy
