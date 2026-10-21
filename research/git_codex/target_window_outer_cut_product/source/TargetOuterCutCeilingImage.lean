import TargetOuterCutCeilingArc

/-! The exact image of the original ceiling edge in the literal real outer cut. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

def outerCeilingBoundary (s : Bool) : Set (realOuterCut s) :=
  {z | z.val.val.1=2*Real.pi+1/4 ∨ bRim z.val.val}

theorem leftCeilingArc_val (s : Bool) (w : leftLiftEdge) :
    (leftCeilingArc s w).val.val = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := rfl

theorem mirror_mem_target (s : Bool) {z : ℝ × ℂ} (hz : z ∈ targetWindowCoord s) :
    mirror z ∈ targetWindowCoord s := by
  obtain ⟨hw,hn,ha,hb⟩ := (targetWindowCoord_iff_two_grooves s z).mp hz
  apply (targetWindowCoord_iff_two_grooves s _).mpr
  exact ⟨(mirror_window_iff z).mpr hw,by simpa using hn,
    (aOutside_mirror z).mpr hb,(bOutside_mirror z).mpr ha⟩

theorem leftCeilingArc_mem_boundary (s : Bool) (w : leftLiftEdge) :
    leftCeilingArc s w ∈ outerCeilingBoundary s := by
  apply (full_ceiling_iff s (leftCeilingArc s w).val.property.1).mp
  exact ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ),
    ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val))).property,rfl⟩

theorem leftCeilingArc_injective (s : Bool) : Function.Injective (leftCeilingArc s) := by
  intro w v h
  have he := congrArg (fun z : realOuterCut s => z.val.val) h
  rw [leftCeilingArc_val,leftCeilingArc_val,
    quarter_ceiling_eq_mirror_floor,quarter_ceiling_eq_mirror_floor] at he
  have hf := mirrorHomeomorph.injective he
  have hg := congrArg (floorSurfHomeo (xor s true)) (Subtype.ext hf)
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at hg
  exact Subtype.ext (quarterSwapHomeomorph.injective (quarterMap_injective hg))

theorem range_leftCeilingArc (s : Bool) : Set.range (leftCeilingArc s) = outerCeilingBoundary s := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩; exact leftCeilingArc_mem_boundary s w
  · intro hz
    let x := mirror z.val.val
    have hx : x ∈ targetWindowCoord s := mirror_mem_target s z.val.property.1
    have hxf : x ∈ floorSurf (xor s true) := by
      apply (full_floor_iff s (xor s true) hx).mpr
      rcases hz with h | h
      · left
        change 4*Real.pi-z.val.val.1=thF'
        rw [h]
        unfold thF'
        ring
      · right
        simpa [x,aRim,bRim] using h
    have hxq : x ∈ quadrant false false := by
      have hq := z.val.property.2
      simpa only [x,quadrant,Set.mem_ofPred_eq,sgn,Bool.false_eq_true,ite_false,one_mul,
        mirror_re,mirror_im] using And.intro hq.2 hq.1
    have hxi : x.2.im=0 := by exact (mirror_im z.val.val).trans z.property.1
    have hxR : 1+grooveRadius ≤ archARadius x := by simpa only [x,archARadius_mirror] using z.property.2
    obtain ⟨w,hw,hwi,he⟩ := positive_real_outer_floor_has_bottom_lift (xor s true) hxf hxq hxi hxR
    let q : quarterLift := ⟨w,hw⟩
    let v : leftLiftEdge := ⟨quarterSwapHomeomorph q,by
      change (swapLift w).re=0
      rw [swapLift_re,hwi]
      simp⟩
    have hf : floorSurfHomeo (xor s true) ⟨x,hxf⟩=quarterMap q := Subtype.ext he
    have hfi : ((floorSurfHomeo (xor s true)).symm (quarterMap q) : ℝ × ℂ)=x := by
      rw [← hf,Homeomorph.symm_apply_apply]
    refine ⟨v,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [leftCeilingArc_val,quarter_ceiling_eq_mirror_floor]
    change mirror ((floorSurfHomeo (xor s true)).symm
      (quarterMap (quarterSwapHomeomorph (quarterSwapHomeomorph q))) : ℝ × ℂ)=z.val.val
    have hqq : quarterSwapHomeomorph (quarterSwapHomeomorph q)=q := by
      apply Subtype.ext
      exact swapLift_involutive w
    rw [hqq,hfi]
    exact mirror_mirror z.val.val

/-- The whole original ceiling is a true embedded arc with its exact curved/top-flat image. -/
def leftCeilingBoundaryHomeomorph (s : Bool) : leftLiftEdge ≃ₜ outerCeilingBoundary s := by
  have : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  have hl : IsClosed leftLiftEdge := isClosed_eq
    (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have : CompactSpace leftLiftEdge := isCompact_iff_compactSpace.mp hl.isCompact
  let f : C(leftLiftEdge,outerCeilingBoundary s) :=
    ⟨fun w => ⟨leftCeilingArc s w,leftCeilingArc_mem_boundary s w⟩,
      (leftCeilingArc s).continuous.subtype_mk _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w v h
      exact leftCeilingArc_injective s (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨w,hw⟩ := (range_leftCeilingArc s).symm ▸ hz
      exact ⟨w,Subtype.ext hw⟩
  exact f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
