import TargetQuarterBoundaryFrontier
import TargetQuarterOuterCylinderImage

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
open Poincare4D.ActualLiteralCellFrontier

theorem exists_quarterFloor_of_mem (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ floorFace s false false) : ∃ w : quarterLift, quarterFloor s w = z := by
  let f : floorSurf (xor s true) := ⟨z,hz.2⟩
  let m : torSurf := floorSurfHomeo (xor s true) f
  have hm : m ∈ floorDomain s false false := by
    change ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ) ∈ quadrant false false
    dsimp [m]
    rw [Homeomorph.symm_apply_apply]
    exact hz.1.2
  obtain ⟨v,hv,he⟩ := (mem_floorDomain_iff_exists_quarter_lift s m).mp hm
  let w : quarterLift := ⟨v,hv⟩
  have hw : quarterMap w = m := Subtype.ext he
  refine ⟨w,?_⟩
  change ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) = z
  rw [hw]
  dsimp [m]
  rw [Homeomorph.symm_apply_apply]

theorem exists_quarterCeiling_of_mem (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ ceilingFace s false false) : ∃ w : quarterLift, quarterCeiling s w = z := by
  have hmcell := mirror_mem_positive_cell s hz.1
  have hlabel := (full_ceiling_iff s hz.1.1).mp hz.2
  have hmfl : mirror z ∈ floorSurf (xor s true) := by
    apply (full_floor_iff s (xor s true) hmcell.1).mpr
    rcases hlabel with hθ | hB
    · left
      change 4*Real.pi-z.1 = thF'
      rw [hθ]
      unfold thF'
      ring
    · right
      simpa only [aRim,bRim,mirror_im,archARadius_mirror] using hB
  obtain ⟨u,hu⟩ := exists_quarterFloor_of_mem s ⟨hmcell,hmfl⟩
  refine ⟨quarterSwapHomeomorph u,?_⟩
  change windowR s ((floorSurfHomeo (xor s true)).symm
    (rhoSurf s (quarterMap (quarterSwapHomeomorph u))) : ℝ × ℂ) = z
  rw [quarter_ceiling_eq_mirror_floor]
  have huu : quarterSwapHomeomorph (quarterSwapHomeomorph u) = u := by
    apply Subtype.ext
    exact swapLift_involutive (u : ℂ)
  rw [huu]
  change mirror (quarterFloor s u) = z
  rw [hu,mirror_mirror]

/-- Surjectivity onto the genuine original frontier, including both components
of each cut; no desired boundary image certificate is an input. -/
theorem quarterBoundaryFrontierMap_surjective (s : Bool) :
    Function.Surjective (quarterBoundaryFrontierMap s) := by
  intro z
  obtain ⟨hz,hface⟩ := (frontier_cell s z.val).mp z.property
  rcases hface with hf | hc | hn | hr | hi
  · obtain ⟨w,hw⟩ := exists_quarterFloor_of_mem s ⟨hz,hf⟩
    refine ⟨⟨(w,0),Or.inl rfl⟩,Subtype.ext ?_⟩
    change quarterBoundaryValue s (w,0) = z.val
    rw [quarterBoundaryValue_floor,hw]
  · obtain ⟨w,hw⟩ := exists_quarterCeiling_of_mem s ⟨hz,hc⟩
    refine ⟨⟨(w,1),Or.inr (Or.inl rfl)⟩,Subtype.ext ?_⟩
    change quarterBoundaryValue s (w,1) = z.val
    rw [quarterBoundaryValue_ceiling,hw]
  · obtain ⟨⟨w,t⟩,hwt⟩ := quarterOuterFaceMap_surjective s ⟨z.val,hz,hn⟩
    refine ⟨⟨(w.val,t),Or.inr (Or.inr (Or.inl w.property))⟩,Subtype.ext ?_⟩
    change quarterBoundaryValue s (w.val,t) = z.val
    rw [quarterBoundaryValue_outer]
    exact congrArg (fun y : outerFace s false false => y.val) hwt
  · have hb := ((targetWindowCoord_iff_two_grooves s z.val).mp hz.1).2.2.2
    have hsq : grooveRadius^2 ≤ (archBRadius z.val-1)^2 := by
      change grooveRadius^2 ≤ (archBRadius z.val-1)^2+z.val.2.re^2 at hb
      simpa only [hr,zero_pow (by norm_num : 2 ≠ 0),add_zero] using hb
    rcases (square_outside_unit _).mp hsq with hin | hout
    · let y : realInnerCut s := ⟨z.val,hz,hr,hin⟩
      let p := (innerCutProduct s).symm y
      refine ⟨⟨(p.1.val,p.2),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p.1.property)))))⟩,
        Subtype.ext ?_⟩
      change quarterBoundaryValue s (p.1.val,p.2) = z.val
      rw [quarterBoundaryValue_realInner]
      exact congrArg Subtype.val ((innerCutProduct s).apply_symm_apply y)
    · let y : realOuterCut s := ⟨⟨z.val,hz⟩,hr,hout⟩
      let p := (outerCutProduct s).symm y
      refine ⟨⟨(p.1.val,p.2),Or.inr (Or.inr (Or.inr (Or.inl p.1.property)))⟩,Subtype.ext ?_⟩
      change quarterBoundaryValue s (p.1.val,p.2) = z.val
      rw [quarterBoundaryValue_realOuter]
      exact congrArg (fun y : realOuterCut s => y.val.val) ((outerCutProduct s).apply_symm_apply y)
  · have ha := ((targetWindowCoord_iff_two_grooves s z.val).mp hz.1).2.2.1
    have hsq : grooveRadius^2 ≤ (archARadius z.val-1)^2 := by
      change grooveRadius^2 ≤ (archARadius z.val-1)^2+z.val.2.im^2 at ha
      simpa only [hi,zero_pow (by norm_num : 2 ≠ 0),add_zero] using ha
    rcases (square_outside_unit _).mp hsq with hin | hout
    · let y : imagInnerCut s := ⟨z.val,hz,hi,hin⟩
      let p := (imaginaryInnerCutProduct s).symm y
      refine ⟨⟨(p.1.val,p.2),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p.1.property)))))⟩,
        Subtype.ext ?_⟩
      change quarterBoundaryValue s (p.1.val,p.2) = z.val
      rw [quarterBoundaryValue_imagInner]
      exact congrArg Subtype.val ((imaginaryInnerCutProduct s).apply_symm_apply y)
    · let y : imagOuterCut s := ⟨⟨z.val,hz⟩,hi,hout⟩
      let p := (imaginaryOuterCutProduct s).symm y
      refine ⟨⟨(p.1.val,p.2),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p.1.property))))⟩,
        Subtype.ext ?_⟩
      change quarterBoundaryValue s (p.1.val,p.2) = z.val
      rw [quarterBoundaryValue_imagOuter]
      exact congrArg (fun y : imagOuterCut s => y.val.val) ((imaginaryOuterCutProduct s).apply_symm_apply y)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
