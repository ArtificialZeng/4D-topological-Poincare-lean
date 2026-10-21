import ActualQuarterDiskSquare
import ActualLiteralCellFrontier
import ActualCubeBoundaryExtension

/-! A genuine closed-cube model of the original literal target cell, with an
exact ambient-frontier restriction.  No desired marked product is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualQuarterCylinderCube
open Complex Set Metric Topology
open Poincare4D.ActualQuarterLiftRectangle
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening

def cylinderProduct : (windowInterval × QuarterDisk) ≃ₜ quarterCylinder where
  toFun q := ⟨(q.1.val, q.2.val), q.1.property, q.2.property⟩
  invFun q := (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- The literal clock is the last source coordinate; the two first source
coordinates parametrize the actual complex quarter disk. -/
def cylinderCube : Cube ≃ₜ quarterCylinder :=
  (Homeomorph.prodComm Square J).trans
    ((Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut.windowUnitHomeomorph.prodCongr
      squareDiskHomeomorph).trans cylinderProduct)

theorem cylinderCube_val (q : Cube) :
    (cylinderCube q : ℝ × ℂ) =
      (thF' + q.2.val / 2, (squareDiskHomeomorph q.1 : ℂ)) := rfl

theorem cylinderCube_floor (q : Cube) :
    (cylinderCube q : ℝ × ℂ).1 = thF' ↔ q.2.val = 0 := by
  rw [cylinderCube_val]
  constructor <;> intro h <;> dsimp at * <;> linarith

theorem cylinderCube_ceiling (q : Cube) :
    (cylinderCube q : ℝ × ℂ).1 = 2 * Real.pi + 1 / 4 ↔ q.2.val = 1 := by
  rw [cylinderCube_val]
  unfold thF'
  constructor <;> intro h <;> dsimp at * <;> linarith

abbrev cubeBoundary : Set Cube := Poincare4D.ActualCubeBoundaryExtension.boundary

theorem cylinderCube_boundary_iff (q : Cube) :
    (cylinderCube q : ℝ × ℂ) ∈ frontier quarterCylinder ↔ q ∈ cubeBoundary := by
  rw [Poincare4D.ActualLiteralCellFrontier.frontier_quarterCylinder]
  simp only [(cylinderCube q).property, true_and,
    cylinderCube_floor, cylinderCube_ceiling]
  change (_ ∨ _ ∨ ‖(squareDiskHomeomorph q.1 : ℂ)‖ = 8 ∨
    (squareDiskHomeomorph q.1 : ℂ).re = 0 ∨
    (squareDiskHomeomorph q.1 : ℂ).im = 0) ↔ _
  rw [squareDisk_outer, squareDisk_re_zero, squareDisk_im_zero]
  change (_ ∨ _ ∨ (_ ∨ _) ∨ _ ∨ _) ↔
    (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _)
  tauto

/-- This is the original cell, not a set defined as the range of a fitted map. -/
def cellCube (s : Bool) : Cube ≃ₜ cell s false false :=
  cylinderCube.trans (flattenBoth s).symm

theorem cellCube_flatten (s : Bool) (q : Cube) :
    flattenBoth s (cellCube s q) = cylinderCube q := by
  exact (flattenBoth s).apply_symm_apply _

theorem cellCube_g (s : Bool) (q : Cube) :
    Poincare4D.ActualLiteralCellFrontier.g (cellCube s q : ℝ × ℂ) =
      (cylinderCube q : ℝ × ℂ) := by
  have h := congrArg Subtype.val (cellCube_flatten s q)
  exact h

theorem cellCube_frontier_iff (s : Bool) (q : Cube) :
    (cellCube s q : ℝ × ℂ) ∈ frontier (cell s false false) ↔
      q ∈ cubeBoundary := by
  have he : frontier (cell s false false) =
      Poincare4D.ActualLiteralCellFrontier.g ⁻¹' frontier quarterCylinder := by
    rw [Poincare4D.ActualLiteralCellFrontier.cell_eq_preimage_quarterCylinder s,
      ← Poincare4D.ActualLiteralCellFrontier.g.preimage_frontier]
  rw [he]
  change Poincare4D.ActualLiteralCellFrontier.g (cellCube s q : ℝ × ℂ) ∈
    frontier quarterCylinder ↔ _
  rw [cellCube_g, cylinderCube_boundary_iff]

/-- The actual ambient frontier is identified with the exact six-face cube
boundary used by the already proved three-dimensional extension theorem. -/
def cubeFrontierHomeomorph (s : Bool) : cubeBoundary ≃ₜ frontier (cell s false false) where
  toFun q := ⟨(cellCube s q.val : ℝ × ℂ), (cellCube_frontier_iff s q.val).mpr q.property⟩
  invFun z := ⟨(cellCube s).symm ⟨z.val,
    (Poincare4D.ActualLiteralCellFrontier.isClosed_cell s).frontier_subset z.property⟩, by
      apply (cellCube_frontier_iff s _).mp
      simpa only [Homeomorph.apply_symm_apply] using z.property⟩
  left_inv q := by
    apply Subtype.ext
    exact (cellCube s).symm_apply_apply q.val
  right_inv z := by
    apply Subtype.ext
    change ((cellCube s) ((cellCube s).symm ⟨z.val,
      (Poincare4D.ActualLiteralCellFrontier.isClosed_cell s).frontier_subset z.property⟩) : ℝ × ℂ) = z.val
    exact congrArg Subtype.val ((cellCube s).apply_symm_apply _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((cellCube s).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (cellCube s).symm.continuous.comp
    exact continuous_subtype_val.subtype_mk _

theorem cubeFrontierHomeomorph_val (s : Bool) (q : cubeBoundary) :
    (cubeFrontierHomeomorph s q : ℝ × ℂ) = (cellCube s q.val : ℝ × ℂ) := rfl

end Poincare4D.ActualQuarterCylinderCube
