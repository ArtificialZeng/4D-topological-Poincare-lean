import OriginalTwoCoreRelativeReadMain
import AllStrataAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSelectedCellCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Literal normalized disk parameter read. This is NOT an assigned homology coefficient. -/
def closedDiskRead (u : ClosedCell 2) : OnePoint OpenCore :=
  if h : ‖u.val‖<1 then
    (⟨u.val,by simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using h⟩ : OpenCore)
  else OnePoint.infty

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- Canonical index equality cast; no new cell or physical chart is selected. -/
def handleIndexHomeomorph (k : ℕ) (h : k=2) :
    StandardHandle 2 3 ≃ₜ StandardHandle k (5-k) := by
  subst k
  exact Homeomorph.refl _

def selectedCellParameters (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    StandardHandle 2 3 ≃ₜ cellSpace F c (.inl p) := by
  change StandardHandle 2 3 ≃ₜ StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)
  exact handleIndexHomeomorph (F.interior.k p.val) h₂

def selectedPoint (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : StandardHandle 2 3) : T.adjunction :=
  T.cellCopy ⟨.inl p,selectedCellParameters F p h₂ q⟩

/-- The entire original lower AND every other entire original cell. -/
def discardedStrata (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Set T.adjunction :=
  range T.lowerCopy ∪ {z | ∃j : Index F c,j≠.inl p ∧
    ∃q : cellSpace F c j,T.cellCopy ⟨j,q⟩=z}

def selectedCellCollapseProperty (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) : Prop :=
  ∃Q : Opens T.adjunction, ∃e : OpenCore × ClosedCell 3 ≃ₜ Q,
    (Q : Set T.adjunction)=(discardedStrata T p)ᶜ ∧
    (∀w,(e w).val=selectedPoint T p h₂ (interiorHandle w)) ∧
    ∃R : C(T.adjunction,OnePoint OpenCore),
      (∀z,R z=OnePoint.infty ↔ z∈discardedStrata T p) ∧
      (∀a : ClosedCell 2,∀b : ClosedCell 3,
        R (selectedPoint T p h₂ (a,b))=closedDiskRead a) ∧
      ∀a : OpenCore,R ⁻¹' {(a : OnePoint OpenCore)}=
        range (fun b : ClosedCell 3=>selectedPoint T p h₂ (closedCore a,b))

def selectedCellCollapseTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) (T : CutFamily F c ε)
    (_hg : Continuous g) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2),selectedCellCollapseProperty T p h₂

/-- Original F consumer constructs the actual common-cut family internally;
no successful CutFamily collapse is an original hypothesis. -/
def originalSelectedCellCollapseTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) (_hε : 0<ε) (_hg : Continuous g),
    ∃T : CutFamily F c ε,∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,
      ∀h₂ : F.interior.k p.val=2,selectedCellCollapseProperty T p h₂

end Poincare4D.ActualOriginalSelectedCellCollapse
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellCollapseTarget
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.originalSelectedCellCollapseTarget
