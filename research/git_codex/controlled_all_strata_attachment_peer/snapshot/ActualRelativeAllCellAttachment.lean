import ControlledAllPasting
import ActualDeepUpperTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledAllStrataAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open HCAllStrataCriticalValueContract NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- A genuine relative single-critical-value attachment from the original F.
It includes every original interior and end cell, constructs the new controlled
local maps and their finite pasting, and uses the existing actual ambient flow
on the SAME A. The stated deep set is the fixed quantitative original g-cut
c-b, with b produced by the original rounding, not an artificially empty cut.
The original adjunction and its full lower/cell point formulas are retained.
This does not assert iterated decomposition, cancellation, product or DET. -/
theorem exists_actual_relative_all_cell_attachment
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P),
      ∃e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
        (∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val) ∧
        (∀x, g x.val≤c-A.b → (e x).val=x.val) ∧
        (∀y, g y.val≤c-A.b → (e.symm y).val=y.val) ∧
        (∀x, ((e x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((e x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀y, ((e.symm y).val∈range (bottom (U:Set P)) ↔ y.val∈range (bottom (U:Set P))) ∧
          ((e.symm y).val∈range (top (U:Set P)) ↔ y.val∈range (top (U:Set P)))) ∧
        (∀x, g x≤c-A.b → E x=x ∧ E.symm x=x) ∧
        ∃a : A.cut.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
          (∀z, (a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val) ∧
          (∀x : A.cut.lowerSet, (a (A.cut.lowerCopy x)).val=
            (e ⟨x.val,Or.inl x.property⟩).val) ∧
          (∀x : A.cut.lowerSet, g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val) ∧
          (∀q : A.cut.cells, (a (A.cut.cellCopy q)).val=
            (e ⟨A.cut.allCellMap q,Or.inr ⟨q,rfl⟩⟩).val) ∧
          (∀z, ((a z).val∈range (bottom (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q)) ∧
            ((a z).val∈range (top (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q))) := by
  obtain ⟨ρ,hρ,hρη,A,S,E,-,hdeep,-,-,-,e0,he0,-,he0ends,he0iends⟩ :=
    exists_actual_joint_upper_transport_fixing_deep F hends c hc η hη hg hsub hbottom htop
  let e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _) :=
    (controlledAllStrataPastingHomeomorph A).trans e0
  have hevalue (x) : (e x).val=E (controlledAllStrataPastingHomeomorph A x).val :=
    he0 (controlledAllStrataPastingHomeomorph A x)
  have hefix (x) (hx : g x.val≤c-A.b) : (e x).val=x.val := by
    calc (e x).val = E (controlledAllStrataPastingHomeomorph A x).val := hevalue x
         _ = E x.val := congrArg E (controlledAllStrataPastingHomeomorph_deep_fixed A x hx)
         _ = x.val := (hdeep x.val hx).1
  have heifix (y) (hy : g y.val≤c-A.b) : (e.symm y).val=y.val := by
    let x : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) :=
      ⟨y.val,Or.inl (by change g y.val≤c-A.cut.δ; rw [A.cut_eq]; linarith [A.positive])⟩
    have hh : e x=y := Subtype.ext (hefix x hy)
    calc (e.symm y).val = (e.symm (e x)).val := congrArg (fun z => (e.symm z).val) hh.symm
         _ = x.val := congrArg Subtype.val (e.symm_apply_apply x)
         _ = y.val := rfl
  have heends (x) := And.intro
    ((he0ends (controlledAllStrataPastingHomeomorph A x)).1.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).1)
    ((he0ends (controlledAllStrataPastingHomeomorph A x)).2.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).2)
  have heiends (y) := And.intro
    ((controlledAllStrataPastingHomeomorph_symm_ends_iff A (e0.symm y)).1.trans (he0iends y).1)
    ((controlledAllStrataPastingHomeomorph_symm_ends_iff A (e0.symm y)).2.trans (he0iends y).2)
  let a := (A.cut.unionHomeomorph hg.continuous).trans e
  have halower (x : A.cut.lowerSet) :
      (a (A.cut.lowerCopy x)).val=(e ⟨x.val,Or.inl x.property⟩).val := by
    exact congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_lower hg.continuous x))
  refine ⟨ρ,hρ,hρη,A,E,e,hevalue,hefix,heifix,heends,heiends,hdeep,a,(fun _ => rfl),halower,?_,?_,?_⟩
  · intro x hx
    rw [halower]
    exact hefix ⟨x.val,Or.inl x.property⟩ hx
  · intro q
    exact congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_cell hg.continuous q))
  · intro z
    exact ⟨(heends (A.cut.unionHomeomorph hg.continuous z)).1.trans
      (A.cut.unionHomeomorph_trace hg.continuous (range (bottom (U:Set P))) z),
      (heends (A.cut.unionHomeomorph hg.continuous z)).2.trans
      (A.cut.unionHomeomorph_trace hg.continuous (range (top (U:Set P))) z)⟩

end Poincare4D.ControlledAllStrataAttachment
