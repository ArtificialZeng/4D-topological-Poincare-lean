import OriginalNativeReadZeroMain

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataCellFaceCollar
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open HCCommonEndCutContract
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}

def cellRadius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (j : Index F c)→cellSpace F c j→ℝ
  | .inl p,q => ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖
  | .inr (.inl p),q => ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.bottom.k p.val)))‖
  | .inr (.inr p),q => ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.top.k p.val)))‖

abbrev cellCollar (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c) :=
  {q : cellSpace F c j // (1:ℝ)/2 < cellRadius F c j q}

/-- Literal negative-vector formula; every original positive disk and inward
physical-time coordinate is retained at every parameter. -/
def cellCollarFormula (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (j : Index F c)→ℝ→cellSpace F c j→cellSpace F c j→Prop
  | .inl p,t,x,y =>
      (y.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) =
        ((1-t)+t/cellRadius F c (.inl p) x) • (x.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) ∧
      y.2=x.2
  | .inr (.inl p),t,x,y =>
      (y.1.1 : EuclideanSpace ℝ (Fin (F.bottom.k p.val))) =
        ((1-t)+t/cellRadius F c (.inr (.inl p)) x) • (x.1.1 : EuclideanSpace ℝ (Fin (F.bottom.k p.val))) ∧
      y.1.2=x.1.2 ∧ y.2=x.2
  | .inr (.inr p),t,x,y =>
      (y.1.1 : EuclideanSpace ℝ (Fin (F.top.k p.val))) =
        ((1-t)+t/cellRadius F c (.inr (.inr p)) x) • (x.1.1 : EuclideanSpace ℝ (Fin (F.top.k p.val))) ∧
      y.1.2=x.1.2 ∧ y.2=x.2

def actualCellFaceCollarTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (j : Index F c),
    IsOpen {q : cellSpace F c j | (1:ℝ)/2 < cellRadius F c j q} ∧
    (∀q : cellSpace F c j,onFace F c j q→(1:ℝ)/2 < cellRadius F c j q) ∧
    ∃H : C(unitInterval × cellCollar F c j,cellCollar F c j),
      (∀q,H (0,q)=q) ∧
      (∀q,onFace F c j (H (1,q)).val) ∧
      (∀(t : unitInterval) q,onFace F c j q.val→H (t,q)=q) ∧
      (∀(t : unitInterval) q,cellCollarFormula F c j (t:ℝ) q.val (H (t,q)).val) ∧
      (∀(t : unitInterval) q,cellRadius F c j (H (t,q)).val=
        (1-(t:ℝ))*cellRadius F c j q.val+(t:ℝ))

#print axioms cellRadius
#print axioms cellCollarFormula
#print axioms actualCellFaceCollarTarget
end Poincare4D.ActualAllStrataCellFaceCollar
