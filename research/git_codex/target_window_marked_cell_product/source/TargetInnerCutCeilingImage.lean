import TargetInnerCutCeilingArc
import TargetOuterCutCeilingImage

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualPuncturedTorusQuadrant

def innerCeilingBoundary (s : Bool) : Set (realInnerCut s) :=
  {z | z.val.1=innerRoof ∨ bRim z.val}

theorem innerCeilingArc_val (s : Bool) (w : innerLiftEdge) :
    (innerCeilingArc s w).val=windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := rfl

theorem innerCeilingArc_mem_boundary (s : Bool) (w : innerLiftEdge) :
    innerCeilingArc s w ∈ innerCeilingBoundary s := by
  apply (full_ceiling_iff s (innerCeilingArc s w).property.1.1).mp
  exact ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ),
    ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val))).property,rfl⟩

theorem innerCeilingArc_injective (s : Bool) : Function.Injective (innerCeilingArc s) := by
  intro w v h
  have he := congrArg Subtype.val h
  rw [innerCeilingArc_val,innerCeilingArc_val,
    quarter_ceiling_eq_mirror_floor,quarter_ceiling_eq_mirror_floor] at he
  have hf := mirrorHomeomorph.injective he
  have hg := congrArg (floorSurfHomeo (xor s true)) (Subtype.ext hf)
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at hg
  exact Subtype.ext (quarterSwapHomeomorph.injective (quarterMap_injective hg))

theorem range_innerCeilingArc (s : Bool) : Set.range (innerCeilingArc s)=innerCeilingBoundary s := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩; exact innerCeilingArc_mem_boundary s w
  · intro hz
    let x := mirror z.val
    have hx : x ∈ targetWindowCoord s := mirror_mem_target s z.property.1.1
    have hxf : x ∈ floorSurf (xor s true) := by
      apply (full_floor_iff s (xor s true) hx).mpr
      rcases hz with h | h
      · left
        change 4*Real.pi-z.val.1=thF'
        rw [h]
        unfold innerRoof thF'
        ring
      · right
        simpa [x,aRim,bRim] using h
    have hxq : x ∈ quadrant false false := by
      have hq := z.property.1.2
      simpa only [x,quadrant,Set.mem_ofPred_eq,sgn,Bool.false_eq_true,ite_false,one_mul,
        mirror_re,mirror_im] using And.intro hq.2 hq.1
    have hxi : x.2.im=0 := (mirror_im z.val).trans z.property.2.1
    have hxR : archARadius x ≤ 1-grooveRadius := by
      simpa only [x,archARadius_mirror] using z.property.2.2
    obtain ⟨w,hw,hwi,he⟩ := positive_real_inner_floor_has_minus_half_lift (xor s true) hxf hxq hxi hxR
    let q : quarterLift := ⟨w,hw⟩
    let v : innerLiftEdge := ⟨quarterSwapHomeomorph q,by
      change (swapLift w).re=1/2
      rw [swapLift_re,hwi]
      ring⟩
    have hf : floorSurfHomeo (xor s true) ⟨x,hxf⟩=quarterMap q := Subtype.ext he
    have hfi : ((floorSurfHomeo (xor s true)).symm (quarterMap q) : ℝ × ℂ)=x := by
      rw [← hf,Homeomorph.symm_apply_apply]
    refine ⟨v,?_⟩
    apply Subtype.ext
    rw [innerCeilingArc_val,quarter_ceiling_eq_mirror_floor]
    change mirror ((floorSurfHomeo (xor s true)).symm
      (quarterMap (quarterSwapHomeomorph (quarterSwapHomeomorph q))) : ℝ × ℂ)=z.val
    have hqq : quarterSwapHomeomorph (quarterSwapHomeomorph q)=q := by
      apply Subtype.ext
      exact swapLift_involutive w
    rw [hqq,hfi]
    exact mirror_mirror z.val

/-- Exact complete old ceiling arc, including both inner B rim and flat top. -/
def innerCeilingBoundaryHomeomorph (s : Bool) : innerLiftEdge ≃ₜ innerCeilingBoundary s := by
  letI : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  have hl : IsClosed innerLiftEdge := isClosed_eq
    (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  letI : CompactSpace innerLiftEdge := isCompact_iff_compactSpace.mp hl.isCompact
  let f : C(innerLiftEdge,innerCeilingBoundary s) :=
    ⟨fun w => ⟨innerCeilingArc s w,innerCeilingArc_mem_boundary s w⟩,
      (innerCeilingArc s).continuous.subtype_mk _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w v h
      exact innerCeilingArc_injective s (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨w,hw⟩ := (range_innerCeilingArc s).symm ▸ hz
      exact ⟨w,Subtype.ext hw⟩
  exact f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
