import TargetQuarterMarkedBoundary

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualLiteralCellFrontier

theorem quarterCellProduct_frontier_iff (s : Bool) (p : quarterLift × unitInterval) :
    (quarterCellProduct s p : ℝ × ℂ) ∈ frontier (cell s false false) ↔ p ∈ quarterBoundary := by
  constructor
  · intro hz
    let z : frontier (cell s false false) := ⟨(quarterCellProduct s p : ℝ × ℂ),hz⟩
    let q := (quarterBoundaryHomeomorph s).symm z
    have hq : quarterBoundaryValue s q.val = (quarterCellProduct s p : ℝ × ℂ) :=
      congrArg Subtype.val ((quarterBoundaryHomeomorph s).apply_symm_apply z)
    have he : quarterCellProduct s q.val = quarterCellProduct s p :=
      Subtype.ext ((quarterCellProduct_boundary s q).trans hq)
    have hp := (quarterCellProduct s).injective he
    rw [← hp]
    exact q.property
  · intro hp
    rw [quarterCellProduct_boundary s ⟨p,hp⟩]
    exact quarterBoundaryValue_mem_frontier s ⟨p,hp⟩

theorem quarterCellProduct_floor (s : Bool) (w : quarterLift) :
    (quarterCellProduct s (w,0) : ℝ × ℂ) = quarterFloor s w :=
  (quarterCellProduct_boundary s ⟨(w,0),Or.inl rfl⟩).trans (quarterBoundaryValue_floor s w)

theorem quarterCellProduct_ceiling (s : Bool) (w : quarterLift) :
    (quarterCellProduct s (w,1) : ℝ × ℂ) = quarterCeiling s w :=
  (quarterCellProduct_boundary s ⟨(w,1),Or.inr (Or.inl rfl)⟩).trans (quarterBoundaryValue_ceiling s w)

theorem quarterCellProduct_outer (s : Bool) (w : quarterLift) (hw : ‖(w : ℂ)‖ = 1/40)
    (t : unitInterval) :
    (quarterCellProduct s (w,t) : ℝ × ℂ) = (thF'+t.val/2,(quarterFloor s w).2) := by
  rw [quarterCellProduct_boundary s ⟨(w,t),Or.inr (Or.inr (Or.inl hw))⟩,
    quarterBoundaryValue_outer s ⟨w,hw⟩ t]
  rfl

theorem quarterCellProduct_real_cut_iff (s : Bool) (p : quarterLift × unitInterval) :
    (quarterCellProduct s p).val.2.re = 0 ↔ (p.1 : ℂ).re = 0 ∨ (p.1 : ℂ).re = 1/2 := by
  constructor
  · intro hr
    have hfront : (quarterCellProduct s p : ℝ × ℂ) ∈ frontier (cell s false false) :=
      (frontier_cell s _).mpr ⟨(quarterCellProduct s p).property,
        Or.inr (Or.inr (Or.inr (Or.inl hr)))⟩
    have hp := (quarterCellProduct_frontier_iff s p).mp hfront
    apply (quarterBoundaryValue_real_cut_iff s ⟨p,hp⟩).mp
    rw [← quarterCellProduct_boundary s ⟨p,hp⟩]
    exact hr
  · intro hr
    have hp : p ∈ quarterBoundary := by
      rcases hr with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rw [quarterCellProduct_boundary s ⟨p,hp⟩]
    exact (quarterBoundaryValue_real_cut_iff s ⟨p,hp⟩).mpr hr

theorem quarterCellProduct_imag_cut_iff (s : Bool) (p : quarterLift × unitInterval) :
    (quarterCellProduct s p).val.2.im = 0 ↔ (p.1 : ℂ).im = 0 ∨ (p.1 : ℂ).im = -(1/2) := by
  constructor
  · intro hi
    have hfront : (quarterCellProduct s p : ℝ × ℂ) ∈ frontier (cell s false false) :=
      (frontier_cell s _).mpr ⟨(quarterCellProduct s p).property,
        Or.inr (Or.inr (Or.inr (Or.inr hi)))⟩
    have hp := (quarterCellProduct_frontier_iff s p).mp hfront
    apply (quarterBoundaryValue_imag_cut_iff s ⟨p,hp⟩).mp
    rw [← quarterCellProduct_boundary s ⟨p,hp⟩]
    exact hi
  · intro hi
    have hp : p ∈ quarterBoundary := by
      rcases hi with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [quarterCellProduct_boundary s ⟨p,hp⟩]
    exact (quarterBoundaryValue_imag_cut_iff s ⟨p,hp⟩).mpr hi

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
