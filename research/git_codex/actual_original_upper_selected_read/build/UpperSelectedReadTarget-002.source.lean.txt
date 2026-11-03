import OriginalSelectedCellCollapseMain
import ActualRelativeAllCellAttachment

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalUpperSelectedRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open HCAllStrataCriticalValueContract NativeComparisonTransport ControlledAllStrataAttachment
open ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε t : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

def upperDiscarded (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    Set ({x : CappedCylinder (U:Set P) | g x≤t}:Set _) :=
  a '' discardedStrata T p

def upperSelectedPoint (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : StandardHandle 2 3) : ({x : CappedCylinder (U:Set P) | g x≤t}:Set _) :=
  a (selectedPoint T p h₂ q)

/-- Actual ENTIRE upper read and chart; transported discarded lower is not
silently identified with the literal original sublevel. -/
def upperSelectedReadSpecification (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(({x : CappedCylinder (U:Set P) | g x≤t}:Set _),OnePoint OpenCore)) : Prop :=
  (∃Q : Opens ({x : CappedCylinder (U:Set P) | g x≤t}:Set _),
    ∃e : OpenCore × ClosedCell 3 ≃ₜ Q,
      (Q : Set _)=(upperDiscarded T a p)ᶜ ∧
      ∀w,(e w).val=upperSelectedPoint T a p h₂ (interiorHandle w)) ∧
  (∀y,R y=OnePoint.infty ↔ y∈upperDiscarded T a p) ∧
  (∀q : ClosedCell 2,∀b : ClosedCell 3,
    R (upperSelectedPoint T a p h₂ (q,b))=closedDiskRead q) ∧
  (∀q : OpenCore,R ⁻¹' {(q : OnePoint OpenCore)}=
    range (fun b : ClosedCell 3=>upperSelectedPoint T a p h₂ (closedCore q,b))) ∧
  ∀x : T.lowerSet,R (a (T.lowerCopy x))=OnePoint.infty

def upperSelectedReadTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ε t : ℝ) (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (_hg : Continuous g) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2),
    ∃R : C(({x : CappedCylinder (U:Set P) | g x≤t}:Set _),OnePoint OpenCore),
      upperSelectedReadSpecification T a p h₂ R

/-- The actual three-stratum lower shell is regular, supplied from critical-value isolation. -/
def lowerBandRegularity (F : JointFamily U g f₀ f₁ u v N) {ρ : ℝ}
    (A : JointRoundings F c ρ) : Prop :=
  (∀x,g x∈Icc (c-A.b) (c-A.b/4)→¬IsCriticalPointAt nativeModel g x) ∧
  (∀x:P,f₀ x∈Icc (c-A.b) (c-A.b/4)→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) ∧
  (∀x:U,f₁ x∈Icc (c-A.b) (c-A.b/4)→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)

/-- Full original upper producer, with EVERY old witness/point/end/deep
field retained verbatim before appending the new SAME-A.cut read. -/
def originalUpperSelectedReadTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_hc : c∈allCriticalValues F) (η : ℝ) (_hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (_hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (_htop : ∀x : U, g (top (U:Set P) x)=f₁ x),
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
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q))) ∧
          lowerBandRegularity F A ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty

end Poincare4D.ActualOriginalUpperSelectedRead
#print axioms Poincare4D.ActualOriginalUpperSelectedRead.upperSelectedReadTarget
#print axioms Poincare4D.ActualOriginalUpperSelectedRead.originalUpperSelectedReadTarget
