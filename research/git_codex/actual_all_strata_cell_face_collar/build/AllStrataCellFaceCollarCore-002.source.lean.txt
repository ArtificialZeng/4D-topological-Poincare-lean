import CellFaceCollarGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

def cellNegativeDimension (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c→ℕ
  | .inl p => F.interior.k p.val
  | .inr (.inl p) => F.bottom.k p.val
  | .inr (.inr p) => F.top.k p.val

def cellOtherParameters (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c→Type
  | .inl p => ClosedCell (5-F.interior.k p.val)
  | .inr (.inl p) => ClosedCell (4-F.bottom.k p.val) × unitInterval
  | .inr (.inr p) => ClosedCell (4-F.top.k p.val) × unitInterval

instance cellOtherTopology (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (j : Index F c)→TopologicalSpace (cellOtherParameters F c j)
  | .inl p => inferInstanceAs (TopologicalSpace (ClosedCell (5-F.interior.k p.val)))
  | .inr (.inl p) => inferInstanceAs
      (TopologicalSpace (ClosedCell (4-F.bottom.k p.val) × unitInterval))
  | .inr (.inr p) => inferInstanceAs
      (TopologicalSpace (ClosedCell (4-F.top.k p.val) × unitInterval))

/-- Only product association changes: no original parameter is changed. -/
def cellProductHomeomorph (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (j : Index F c)→cellSpace F c j ≃ₜ
      ClosedCell (cellNegativeDimension F c j) × cellOtherParameters F c j
  | .inl _ => Homeomorph.refl _
  | .inr (.inl _) => Homeomorph.prodAssoc _ _ _
  | .inr (.inr _) => Homeomorph.prodAssoc _ _ _

theorem cellProductHomeomorph_radius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (q : cellSpace F c j) :
    cellRadius F c j q=‖(cellProductHomeomorph F c j q).1.val‖ := by
  rcases j with p | (p | p) <;> rfl

theorem onFace_iff_radius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (q : cellSpace F c j) :
    onFace F c j q ↔ cellRadius F c j q=1 := by
  rcases j with p | (p | p) <;> rfl

theorem continuous_cellRadius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) : Continuous (cellRadius F c j) := by
  have hh := (continuous_subtype_val.comp (cellProductHomeomorph F c j).continuous.fst).norm
  exact hh.congr (fun q => (cellProductHomeomorph_radius F c j q).symm)

def cellCollarHomeomorph (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) : cellCollar F c j ≃ₜ
      productCollar (cellNegativeDimension F c j) (cellOtherParameters F c j) :=
  (cellProductHomeomorph F c j).subtype (fun q => by rw [cellProductHomeomorph_radius])

theorem cellCollarHomeomorph_radius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (q : cellCollar F c j) :
    cellRadius F c j q.val=‖(cellCollarHomeomorph F c j q).val.1.val‖ :=
  cellProductHomeomorph_radius F c j q.val

/-- The real product collar deformation transported by literal association. -/
def actualCellCollarHomotopy (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) : C(unitInterval × cellCollar F c j,cellCollar F c j) :=
  let e:=cellCollarHomeomorph F c j
  ⟨fun z => e.symm (productCollarStep _ (z.1,e z.2)),
    e.symm.continuous.comp ((continuous_productCollarStep _ _).comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩

theorem actualCellCollarHomotopy_radius (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (t : unitInterval) (q : cellCollar F c j) :
    cellRadius F c j (actualCellCollarHomotopy F c j (t,q)).val=
      (1-(t:ℝ))*cellRadius F c j q.val+(t:ℝ) := by
  rw [cellCollarHomeomorph_radius]
  change ‖(cellCollarHomeomorph F c j
    ((cellCollarHomeomorph F c j).symm (productCollarStep _ (t,cellCollarHomeomorph F c j q)))).val.1.val‖=_
  rw [Homeomorph.apply_symm_apply,productCollarStep_radius,←cellCollarHomeomorph_radius]

theorem actualCellCollarHomotopy_zero (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (q : cellCollar F c j) : actualCellCollarHomotopy F c j (0,q)=q := by
  change (cellCollarHomeomorph F c j).symm
    (productCollarStep _ (0,cellCollarHomeomorph F c j q))=q
  rw [productCollarStep_zero,Homeomorph.symm_apply_apply]

theorem actualCellCollarHomotopy_face (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (t : unitInterval) (q : cellCollar F c j)
    (hq : onFace F c j q.val) : actualCellCollarHomotopy F c j (t,q)=q := by
  have hr:= (onFace_iff_radius F c j q.val).mp hq
  rw [cellCollarHomeomorph_radius] at hr
  change (cellCollarHomeomorph F c j).symm
    (productCollarStep _ (t,cellCollarHomeomorph F c j q))=q
  rw [productCollarStep_face _ t _ hr,Homeomorph.symm_apply_apply]

theorem actualCellCollarHomotopy_formula (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (t : unitInterval) (q : cellCollar F c j) :
    cellCollarFormula F c j (t:ℝ) q.val (actualCellCollarHomotopy F c j (t,q)).val := by
  rcases j with p | (p | p)
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem actualCellFaceCollarTarget_holds : actualCellFaceCollarTarget := by
  intro P _ _ U g f₀ f₁ u v c N F j
  refine ⟨isOpen_lt continuous_const (continuous_cellRadius F c j),?_,
    actualCellCollarHomotopy F c j,actualCellCollarHomotopy_zero F c j,?_,
    actualCellCollarHomotopy_face F c j,actualCellCollarHomotopy_formula F c j,
    actualCellCollarHomotopy_radius F c j⟩
  · intro q hq
    rw [(onFace_iff_radius F c j q).mp hq]
    norm_num
  · intro q
    apply (onFace_iff_radius F c j _).mpr
    rw [actualCellCollarHomotopy_radius]
    simp

#print axioms actualCellFaceCollarTarget_holds
end Poincare4D.ActualAllStrataCellFaceCollar
