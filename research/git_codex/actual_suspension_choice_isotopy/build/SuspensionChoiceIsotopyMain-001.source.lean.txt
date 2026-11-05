import SuspensionChoiceNonpositive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionChoiceIsotopy
open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

theorem actual_suspension_partial_slice : partialSliceTarget := actual_partial_slice

theorem actual_suspension_choice_isotopy : choiceIsotopyTarget := actual_choice_isotopy

theorem actual_suspension_choice_nonpositive : choiceNonpositiveTarget := actual_choice_nonpositive

theorem actual_suspension_partial_slice_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε),
    ∃h : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
      (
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
  ) :=
  actual_suspension_partial_slice

theorem actual_suspension_choice_isotopy_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (εS εT : ℝ)
    (S : GeneralComparisonSuspension U H εS) (T : GeneralComparisonSuspension U H εT),
    (
  ∃hS hT : unitInterval → CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
    (
  (∀s x,hS s x=(S.dynamics.flow (x,(s:ℝ)) (1-(s:ℝ))).1) ∧
  (∀s y,(hS s).symm y=(S.dynamics.flow (y,1) ((s:ℝ)-1)).1) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => hS sx.1 sx.2) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (hS sx.1).symm sx.2) ∧
  hS 0=S.endpointHomeomorph ∧
  hS 1=Homeomorph.refl (CappedCylinder (U : Set P)) ∧
  (∀s x,
    (hS s x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    (hS s x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
  (∀s x,
    ((hS s).symm x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    ((hS s).symm x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
  (∀s x,x∉S.active → hS s x=x ∧ (hS s).symm x=x) ∧
  ∀s x,H (hS s x,1)=0 ↔ H (x,(s:ℝ))=0
  ) ∧ (
  (∀s x,hT s x=(T.dynamics.flow (x,(s:ℝ)) (1-(s:ℝ))).1) ∧
  (∀s y,(hT s).symm y=(T.dynamics.flow (y,1) ((s:ℝ)-1)).1) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => hT sx.1 sx.2) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (hT sx.1).symm sx.2) ∧
  hT 0=T.endpointHomeomorph ∧
  hT 1=Homeomorph.refl (CappedCylinder (U : Set P)) ∧
  (∀s x,
    (hT s x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    (hT s x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
  (∀s x,
    ((hT s).symm x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    ((hT s).symm x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P)))) ∧
  (∀s x,x∉T.active → hT s x=x ∧ (hT s).symm x=x) ∧
  ∀s x,H (hT s x,1)=0 ↔ H (x,(s:ℝ))=0
  ) ∧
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
  ) :=
  actual_suspension_choice_isotopy

theorem actual_suspension_choice_nonpositive_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U : Set P) × ℝ → ℝ) (εS εT : ℝ)
    (S : GeneralComparisonSuspension U H εS) (T : GeneralComparisonSuspension U H εT),
    (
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
  ) :=
  actual_suspension_choice_nonpositive

#print axioms actual_suspension_partial_slice
#print axioms actual_suspension_choice_isotopy
#print axioms actual_suspension_choice_nonpositive
#print axioms actual_suspension_partial_slice_literal
#print axioms actual_suspension_choice_isotopy_literal
#print axioms actual_suspension_choice_nonpositive_literal
end Poincare4D.ActualSuspensionChoiceIsotopy
