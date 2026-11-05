import SuspensionPartialSliceTarget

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
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {εS εT : ℝ}

/-- Entire-W explicit ambient homeotopy comparing TWO actual choices for
SAME H, with their own possibly different positive epsilons. Its restriction
to the literal final zero level is also a genuine jointly continuous family
of homeomorphisms. No choice, flow, inverse or zero success is assumed. -/
def choiceIsotopyProperty (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) : Prop :=
  ∃hS hT : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
    partialSliceProperty S hS ∧ partialSliceProperty T hT ∧
    ∃C : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
      (∀s,C s=(hS s).symm.trans (hT s)) ∧
      Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => C sx.1 sx.2) ∧
      Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (C sx.1).symm sx.2) ∧
      C 0=S.endpointHomeomorph.symm.trans T.endpointHomeomorph ∧
      C 1=Homeomorph.refl (CappedCylinder (U : Set P)) ∧
      (∀s x,C s x=(T.dynamics.flow
        ((S.dynamics.flow (x,1) ((s:ℝ)-1)).1,(s:ℝ)) (1-(s:ℝ))).1) ∧
      (∀s y,(C s).symm y=(S.dynamics.flow
        ((T.dynamics.flow (y,1) ((s:ℝ)-1)).1,(s:ℝ)) (1-(s:ℝ))).1) ∧
      (∀s x,
        (C s x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
        (C s x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
      (∀s x,
        ((C s).symm x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
        ((C s).symm x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
      IsCompact (S.active∪T.active) ∧
      (∀s x,x∉S.active∪T.active → C s x=x ∧ (C s).symm x=x) ∧
      (∀s x,H (C s x,1)=0 ↔ H (x,1)=0) ∧
      ∃Z : unitInterval → {x : CappedCylinder (U : Set P) | H (x,1)=0} ≃ₜ
          {x : CappedCylinder (U : Set P) | H (x,1)=0},
        Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)=0} => Z sx.1 sx.2) ∧
        Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)=0} => (Z sx.1).symm sx.2) ∧
        (∀s x,(Z s x).val=C s x.val) ∧
        (∀s y,((Z s).symm y).val=(C s).symm y.val) ∧
        (∀x,(Z 0 x).val=T.endpointHomeomorph (S.endpointHomeomorph.symm x.val)) ∧
        Z 1=Homeomorph.refl {x : CappedCylinder (U : Set P) | H (x,1)=0}

/-- The sign/sublevel leaf is separate from the mandatory whole-W/zero
contract. Its no-crossing conclusion must be proved, not supplied. -/
def choiceNonpositiveProperty (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) : Prop :=
  ∃C : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
    (∀s x,C s x=(T.dynamics.flow
      ((S.dynamics.flow (x,1) ((s:ℝ)-1)).1,(s:ℝ)) (1-(s:ℝ))).1) ∧
    (∀s y,(C s).symm y=(S.dynamics.flow
      ((T.dynamics.flow (y,1) ((s:ℝ)-1)).1,(s:ℝ)) (1-(s:ℝ))).1) ∧
    Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => C sx.1 sx.2) ∧
    Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (C sx.1).symm sx.2) ∧
    C 0=S.endpointHomeomorph.symm.trans T.endpointHomeomorph ∧
    C 1=Homeomorph.refl (CappedCylinder (U : Set P)) ∧
    (∀s x,H (C s x,1)=0 ↔ H (x,1)=0) ∧
    (∀s x,H (C s x,1)≤0 ↔ H (x,1)≤0) ∧
    ∃L : unitInterval → {x : CappedCylinder (U : Set P) | H (x,1)≤0} ≃ₜ
        {x : CappedCylinder (U : Set P) | H (x,1)≤0},
      Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)≤0} => L sx.1 sx.2) ∧
      Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)≤0} => (L sx.1).symm sx.2) ∧
      (∀s x,(L s x).val=C s x.val) ∧
      (∀s y,((L s).symm y).val=(C s).symm y.val) ∧
      (∀x,(L 0 x).val=T.endpointHomeomorph (S.endpointHomeomorph.symm x.val)) ∧
      L 1=Homeomorph.refl {x : CappedCylinder (U : Set P) | H (x,1)≤0}

def choiceIsotopyTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (εS εT : ℝ)
    (S : GeneralComparisonSuspension U H εS) (T : GeneralComparisonSuspension U H εT),
    choiceIsotopyProperty S T

def choiceNonpositiveTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (εS εT : ℝ)
    (S : GeneralComparisonSuspension U H εS) (T : GeneralComparisonSuspension U H εT),
    choiceNonpositiveProperty S T

#print axioms choiceIsotopyProperty
#print axioms choiceNonpositiveProperty
#print axioms choiceIsotopyTarget
#print axioms choiceNonpositiveTarget
end Poincare4D.ActualSuspensionChoiceIsotopy
