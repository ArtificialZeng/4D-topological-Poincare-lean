import AllStrataCellFaceCollarMain

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelLowerCollar
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ActualAllStrataCellFaceCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- Actual quotient scalar: one on the lower copy, literal negative radius
on each complete original cell. Compatibility is exactly onFace=radius1. -/
def adjunctionRadius (T : CutFamily F c ε) : T.adjunction→ℝ :=
  Quot.lift (Sum.elim (fun q : T.cells => cellRadius F c q.1 q.2) (fun _ : T.lowerSet => 1))
    (by
      rintro x y ⟨q,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (onFace_iff_radius F c q.val.1 q.val.2).mp q.property
      · exact ((onFace_iff_radius F c q.val.1 q.val.2).mp q.property).symm)

def lowerNeighborhood (T : CutFamily F c ε) : Set T.adjunction :=
  {z | (1:ℝ)/2 < adjunctionRadius T z}

def lowerNeighborhoodPoint (T : CutFamily F c ε) (x : T.lowerSet) : lowerNeighborhood T :=
  ⟨T.lowerCopy x,by change (1:ℝ)/2<1;norm_num⟩

def cellNeighborhoodPoint (T : CutFamily F c ε) (j : Index F c)
    (q : cellCollar F c j) : lowerNeighborhood T :=
  ⟨T.cellCopy ⟨j,q.val⟩,q.property⟩

/-- No homotopy, open-lower, excision or basis outcome is an input. The
entire lower+collars neighborhood and original cell trajectories are required. -/
def colevelLowerCollarTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ε : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε),
    Continuous (adjunctionRadius T) ∧ IsOpen (lowerNeighborhood T) ∧
    range T.lowerCopy ⊆ lowerNeighborhood T ∧
    (∀j : Index F c,∀q : cellSpace F c j,
      T.cellCopy ⟨j,q⟩∈lowerNeighborhood T ↔ (1:ℝ)/2<cellRadius F c j q) ∧
    ∃H : C(unitInterval × lowerNeighborhood T,lowerNeighborhood T),
      (∀z,H (0,z)=z) ∧
      (∀(t : unitInterval) x,H (t,lowerNeighborhoodPoint T x)=lowerNeighborhoodPoint T x) ∧
      (∀z,(H (1,z)).val∈range T.lowerCopy) ∧
      (∀(t : unitInterval) (j : Index F c) (q : cellCollar F c j),
        (H (t,cellNeighborhoodPoint T j q)).val=
          T.cellCopy ⟨j,(actualCellCollarHomotopy F c j (t,q)).val⟩)

#print axioms adjunctionRadius
#print axioms colevelLowerCollarTarget
end Poincare4D.ActualColevelLowerCollar
