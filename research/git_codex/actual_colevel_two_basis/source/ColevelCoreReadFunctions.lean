import ColevelTwoBasisTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualAllStrataLocalTwoPair ActualOriginalTwoCoreRelativeRead
open ActualOriginalCellularReadNormalization ActualOriginalSelectedCellCollapse
open ActualOriginalUpperSelectedRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- The negative-dimension cast and whole-handle cast are the SAME literal
source parameter map; equality elimination changes no physical witness. -/
theorem coreIndexCast_eq_handleIndexCast (k : ℕ) (h : k=2) (q : ClosedCell 2) :
    ((closedCellIndexHomeomorph k h q,closedCellCenter (5-k)) : StandardHandle k (5-k))=
      handleIndexHomeomorph k h (q,closedCellCenter 3) := by
  subst k
  rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

omit [T2Space P] in
theorem allUpperCore2_selected_point (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : ClosedCell 2) :
    allUpperCore2 F A a ⟨.inl p,h₂⟩ q=
      upperSelectedPoint A.cut a p h₂ (q,closedCellCenter 3) := by
  change a (A.cut.cellCopy ⟨.inl p,allCellCore2 F c (.inl p) h₂ q⟩)=
    a (A.cut.cellCopy ⟨.inl p,selectedCellParameters F p h₂ (q,closedCellCenter 3)⟩)
  apply congrArg a
  apply congrArg A.cut.cellCopy
  apply congrArg (fun z : cellSpace F c (.inl p) => (⟨.inl p,z⟩ : A.cut.cells))
  exact coreIndexCast_eq_handleIndexCast (F.interior.k p.val) h₂ q

theorem allUpperCore2_same_read_function (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous).comp
      (allUpperCore2 F A a ⟨.inl p,h₂⟩)=closedDiskReadMap := by
  apply ContinuousMap.ext
  intro q
  change actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous
    (allUpperCore2 F A a ⟨.inl p,h₂⟩ q)=closedDiskRead q
  rw [allUpperCore2_selected_point]
  exact actualUpperSelectedRead_closed_cell A.cut a p h₂ C.smooth.continuous q (closedCellCenter 3)

/-- Every entire OTHER original cell, including either physical-end stratum,
is actually discarded by this SAME interior selected read. -/
theorem allUpperCore2_other_read_infty (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (j : AllTwo F c) (hj : j.val≠.inl p) (q : ClosedCell 2) :
    actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous
      (allUpperCore2 F A a j q)=OnePoint.infty := by
  apply (actualUpperSelectedRead_infty_iff A.cut a p h₂ C.smooth.continuous _).mpr
  refine ⟨A.cut.cellCopy ⟨j.val,allCellCore2 F c j.val j.property q⟩,Or.inr ?_,rfl⟩
  exact ⟨j.val,hj,allCellCore2 F c j.val j.property q,rfl⟩

#print axioms allUpperCore2_same_read_function
#print axioms allUpperCore2_other_read_infty
end Poincare4D.ActualColevelTwoBasis
