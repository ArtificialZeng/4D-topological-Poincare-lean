import TargetQuarterBoundaryInjective
import TargetQuarterSourceBoundary
import ActualQuarterCylinderCube

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualQuarterLiftRectangle
open Poincare4D.ActualQuarterCylinderCube

/-- The original seven marked faces give an actual frontier homeomorphism. -/
def quarterBoundaryHomeomorph (s : Bool) :
    quarterBoundary ≃ₜ frontier (cell s false false) := by
  letI : CompactSpace (sphere (0 : Poincare4D.ActualCubeBoundaryExtension.V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace Poincare4D.ActualCubeBoundaryExtension.boundary :=
    Poincare4D.ActualCubeBoundaryExtension.boundarySphere.symm.compactSpace
  letI : CompactSpace quarterBoundary := sourceCubeBoundaryHomeomorph.compactSpace
  exact (quarterBoundaryFrontierMap s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (quarterBoundaryFrontierMap s)
      ⟨quarterBoundaryFrontierMap_injective s,quarterBoundaryFrontierMap_surjective s⟩)

theorem quarterBoundaryHomeomorph_val (s : Bool) (p : quarterBoundary) :
    (quarterBoundaryHomeomorph s p).val = quarterBoundaryValue s p.val := rfl

/-- The actual prescribed boundary map, expressed in the two genuine cube models. -/
def markedCubeBoundary (s : Bool) :
    Poincare4D.ActualCubeBoundaryExtension.boundary ≃ₜ
      Poincare4D.ActualCubeBoundaryExtension.boundary :=
  sourceCubeBoundaryHomeomorph.trans
    ((quarterBoundaryHomeomorph s).trans (cubeFrontierHomeomorph s).symm)

def quarterCellProduct (s : Bool) :
    (quarterLift × unitInterval) ≃ₜ cell s false false :=
  sourcePrismHomeomorph.symm.trans
    ((Poincare4D.ActualCubeBoundaryExtension.extend (markedCubeBoundary s)).trans (cellCube s))

/-- The three-dimensional extension has exactly the actually constructed
seven-face boundary values, not an arbitrary replacement boundary map. -/
theorem quarterCellProduct_boundary (s : Bool) (p : quarterBoundary) :
    (quarterCellProduct s p.val : ℝ × ℂ) = quarterBoundaryValue s p.val := by
  let q := sourceCubeBoundaryHomeomorph.symm p
  have hq : sourcePrismHomeomorph.symm p.val = q.val := rfl
  change (cellCube s (Poincare4D.ActualCubeBoundaryExtension.extend
    (markedCubeBoundary s) (sourcePrismHomeomorph.symm p.val)) : ℝ × ℂ) = _
  rw [hq,Poincare4D.ActualCubeBoundaryExtension.extend_boundary]
  have hb : cubeFrontierHomeomorph s (markedCubeBoundary s q) = quarterBoundaryHomeomorph s p := by
    change cubeFrontierHomeomorph s ((cubeFrontierHomeomorph s).symm
      (quarterBoundaryHomeomorph s (sourceCubeBoundaryHomeomorph q))) = _
    rw [Homeomorph.apply_symm_apply]
    change quarterBoundaryHomeomorph s (sourceCubeBoundaryHomeomorph
      (sourceCubeBoundaryHomeomorph.symm p)) = _
    rw [Homeomorph.apply_symm_apply]
  exact congrArg Subtype.val hb

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
