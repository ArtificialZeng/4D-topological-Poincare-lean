import TargetQuarterBoundaryFrontier
import TargetOuterCylinderEndPreimages
import TargetImaginaryCutEndPreimages

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages
open Poincare4D.ActualPuncturedTorusQuadrant

theorem quarterFloor_injective (s : Bool) : Function.Injective (quarterFloor s) := by
  intro w v h
  exact quarterMap_injective ((floorSurfHomeo (xor s true)).symm.injective (Subtype.ext h))

theorem quarterCeiling_injective (s : Bool) : Function.Injective (quarterCeiling s) := by
  intro w v h
  have he : mirror (quarterFloor s (quarterSwapHomeomorph w)) =
      mirror (quarterFloor s (quarterSwapHomeomorph v)) := by
    change windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ) =
      windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap v)) : ℝ × ℂ) at h
    simpa [quarter_ceiling_eq_mirror_floor,quarterFloor] using h
  exact quarterSwapHomeomorph.injective (quarterFloor_injective s (mirrorHomeomorph.injective he))

theorem quarterBoundaryValue_mem_floor_iff (s : Bool) (p : quarterBoundary) :
    quarterBoundaryValue s p.val ∈ floorSurf (xor s true) ↔ p.val.2 = 0 := by
  rcases p with ⟨⟨w,t⟩,hp⟩
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    rw [quarterBoundaryValue_floor]
    exact ⟨fun _ => rfl,fun _ => ((floorSurfHomeo (xor s true)).symm (quarterMap w)).property⟩
  · subst t
    rw [quarterBoundaryValue_ceiling]
    constructor
    · intro hf
      have hc : quarterCeiling s w ∈ windowR s '' floorSurf (xor s true) :=
        ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ),
          ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w))).property,rfl⟩
      exact False.elim (floor_not_ceiling_in_cell s (quarter_ceiling_mem_same_cell s w) hf hc)
    · intro h
      norm_num at h
  · rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t]
    exact quarterOuterCylinder_mem_floor_iff s ⟨w,hn⟩ t
  · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t]
    exact outerCutProduct_mem_floor_iff s ⟨w,hr⟩ t
  · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t]
    exact imaginaryOuterCutProduct_mem_floor_iff s ⟨w,hi⟩ t
  · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t]
    exact innerCutProduct_mem_floor_iff s ⟨w,hr⟩ t
  · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t]
    exact imaginaryInnerCutProduct_mem_floor_iff s ⟨w,hi⟩ t

theorem quarterBoundaryValue_mem_ceiling_iff (s : Bool) (p : quarterBoundary) :
    quarterBoundaryValue s p.val ∈ windowR s '' floorSurf (xor s true) ↔ p.val.2 = 1 := by
  rcases p with ⟨⟨w,t⟩,hp⟩
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    rw [quarterBoundaryValue_floor]
    constructor
    · intro hc
      have hf := ((floorSurfHomeo (xor s true)).symm (quarterMap w)).property
      have hz : quarterFloor s w ∈ cell s false false :=
        ⟨floorSurf_subset_targetWindowCoord s hf,quarterMap_mem_floorDomain s w⟩
      exact False.elim (floor_not_ceiling_in_cell s hz hf hc)
    · intro h
      norm_num at h
  · subst t
    rw [quarterBoundaryValue_ceiling]
    exact ⟨fun _ => rfl,fun _ =>
      ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ),
        ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w))).property,rfl⟩⟩
  · rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t]
    exact quarterOuterCylinder_mem_ceiling_iff s ⟨w,hn⟩ t
  · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t]
    exact outerCutProduct_mem_ceiling_iff s ⟨w,hr⟩ t
  · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t]
    exact imaginaryOuterCutProduct_mem_ceiling_iff s ⟨w,hi⟩ t
  · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t]
    exact innerCutProduct_mem_ceiling_iff s ⟨w,hr⟩ t
  · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t]
    exact imaginaryInnerCutProduct_mem_ceiling_iff s ⟨w,hi⟩ t

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
