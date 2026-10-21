import TargetQuarterBoundarySurjective
import TargetQuarterBoundaryCutPreimages
import TargetQuarterBoundaryOuterPreimage
import TargetQuarterBoundaryEndPreimages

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
open Poincare4D.ActualPuncturedTorusQuadrant

theorem realOuter_ne_realInner (s : Bool) (z : realOuterCut s) (y : realInnerCut s) :
    z.val.val ≠ y.val := by
  intro h
  have ho := z.property.2
  have hi := y.property.2.2
  rw [h] at ho
  norm_num [grooveRadius] at ho hi
  linarith

theorem imagOuter_ne_imagInner (s : Bool) (z : imagOuterCut s) (y : imagInnerCut s) :
    z.val.val ≠ y.val := by
  intro h
  have ho := z.property.2
  have hi := y.property.2.2
  rw [h] at ho
  norm_num [grooveRadius] at ho hi
  linarith

/-- The seven actual marked faces have no additional identifications. -/
theorem quarterBoundaryFrontierMap_injective (s : Bool) :
    Function.Injective (quarterBoundaryFrontierMap s) := by
  intro p q h
  have he : quarterBoundaryValue s p.val = quarterBoundaryValue s q.val := congrArg Subtype.val h
  rcases p with ⟨⟨w,t⟩,hp⟩
  rcases q with ⟨⟨v,u⟩,hq⟩
  change quarterBoundaryValue s (w,t) = quarterBoundaryValue s (v,u) at he
  apply Subtype.ext
  change (w,t) = (v,u)
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    have hvf : quarterBoundaryValue s (v,u) ∈ floorSurf (xor s true) := by
      rw [← he,quarterBoundaryValue_floor]
      exact ((floorSurfHomeo (xor s true)).symm (quarterMap w)).property
    have hu := (quarterBoundaryValue_mem_floor_iff s ⟨(v,u),hq⟩).mp hvf
    change u = 0 at hu
    subst u
    rw [quarterBoundaryValue_floor,quarterBoundaryValue_floor] at he
    exact Prod.ext (quarterFloor_injective s he) rfl
  · subst t
    have hvc : quarterBoundaryValue s (v,u) ∈ windowR s '' floorSurf (xor s true) := by
      rw [← he,quarterBoundaryValue_ceiling]
      exact ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ),
        ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w))).property,rfl⟩
    have hu := (quarterBoundaryValue_mem_ceiling_iff s ⟨(v,u),hq⟩).mp hvc
    change u = 1 at hu
    subst u
    rw [quarterBoundaryValue_ceiling,quarterBoundaryValue_ceiling] at he
    exact Prod.ext (quarterCeiling_injective s he) rfl
  · have hvn : ‖(v : ℂ)‖ = 1/40 := by
      apply (quarterBoundaryValue_outer_iff s ⟨(v,u),hq⟩).mp
      rw [← he,quarterBoundaryValue_outer s ⟨w,hn⟩ t]
      exact outerArcBase_norm s ⟨w,hn⟩
    rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t,quarterBoundaryValue_outer s ⟨v,hvn⟩ u] at he
    have hh : quarterOuterCylinder s (⟨w,hn⟩,t) = quarterOuterCylinder s (⟨v,hvn⟩,u) := Subtype.ext he
    have hpq := quarterOuterCylinder_injective s hh
    exact congrArg (fun p : outerLiftArc × unitInterval => (p.1.val,p.2)) hpq
  · have hvc : (v : ℂ).re = 0 ∨ (v : ℂ).re = 1/2 := by
      apply (quarterBoundaryValue_real_cut_iff s ⟨(v,u),hq⟩).mp
      rw [← he,quarterBoundaryValue_realOuter s ⟨w,hr⟩ t]
      exact (outerCutProduct s (⟨w,hr⟩,t)).property.1
    rcases hvc with hvr | hvr
    · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t,quarterBoundaryValue_realOuter s ⟨v,hvr⟩ u] at he
      have hh : outerCutProduct s (⟨w,hr⟩,t) = outerCutProduct s (⟨v,hvr⟩,u) :=
        Subtype.ext (Subtype.ext he)
      exact congrArg (fun p : leftLiftEdge × unitInterval => (p.1.val,p.2)) ((outerCutProduct s).injective hh)
    · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t,quarterBoundaryValue_realInner s ⟨v,hvr⟩ u] at he
      exact False.elim (realOuter_ne_realInner s _ _ he)
  · have hvc : (v : ℂ).im = 0 ∨ (v : ℂ).im = -(1/2) := by
      apply (quarterBoundaryValue_imag_cut_iff s ⟨(v,u),hq⟩).mp
      rw [← he,quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t]
      exact (imaginaryOuterCutProduct s (⟨w,hi⟩,t)).property.1
    rcases hvc with hvi | hvi
    · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t,quarterBoundaryValue_imagOuter s ⟨v,hvi⟩ u] at he
      have hh : imaginaryOuterCutProduct s (⟨w,hi⟩,t) = imaginaryOuterCutProduct s (⟨v,hvi⟩,u) :=
        Subtype.ext (Subtype.ext he)
      exact congrArg (fun p : imagOuterLiftEdge × unitInterval => (p.1.val,p.2)) ((imaginaryOuterCutProduct s).injective hh)
    · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t,quarterBoundaryValue_imagInner s ⟨v,hvi⟩ u] at he
      exact False.elim (imagOuter_ne_imagInner s _ _ he)
  · have hvc : (v : ℂ).re = 0 ∨ (v : ℂ).re = 1/2 := by
      apply (quarterBoundaryValue_real_cut_iff s ⟨(v,u),hq⟩).mp
      rw [← he,quarterBoundaryValue_realInner s ⟨w,hr⟩ t]
      exact (innerCutProduct s (⟨w,hr⟩,t)).property.2.1
    rcases hvc with hvr | hvr
    · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t,quarterBoundaryValue_realOuter s ⟨v,hvr⟩ u] at he
      exact False.elim (realOuter_ne_realInner s _ _ he.symm)
    · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t,quarterBoundaryValue_realInner s ⟨v,hvr⟩ u] at he
      have hh : innerCutProduct s (⟨w,hr⟩,t) = innerCutProduct s (⟨v,hvr⟩,u) := Subtype.ext he
      exact congrArg (fun p : innerLiftEdge × unitInterval => (p.1.val,p.2)) ((innerCutProduct s).injective hh)
  · have hvc : (v : ℂ).im = 0 ∨ (v : ℂ).im = -(1/2) := by
      apply (quarterBoundaryValue_imag_cut_iff s ⟨(v,u),hq⟩).mp
      rw [← he,quarterBoundaryValue_imagInner s ⟨w,hi⟩ t]
      exact (imaginaryInnerCutProduct s (⟨w,hi⟩,t)).property.2.1
    rcases hvc with hvi | hvi
    · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t,quarterBoundaryValue_imagOuter s ⟨v,hvi⟩ u] at he
      exact False.elim (imagOuter_ne_imagInner s _ _ he.symm)
    · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t,quarterBoundaryValue_imagInner s ⟨v,hvi⟩ u] at he
      have hh : imaginaryInnerCutProduct s (⟨w,hi⟩,t) = imaginaryInnerCutProduct s (⟨v,hvi⟩,u) := Subtype.ext he
      exact congrArg (fun p : imagInnerLiftEdge × unitInterval => (p.1.val,p.2)) ((imaginaryInnerCutProduct s).injective hh)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
