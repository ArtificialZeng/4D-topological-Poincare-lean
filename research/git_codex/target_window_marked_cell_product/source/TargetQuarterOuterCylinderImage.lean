import TargetQuarterOuterCylinder

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant

def quarterOuterFaceMap (s : Bool) : C(outerLiftArc × unitInterval,outerFace s false false) where
  toFun p := ⟨(quarterOuterCylinder s p).val,(quarterOuterCylinder s p).property,outerArcBase_norm s p.1⟩
  continuous_toFun := (continuous_subtype_val.comp (quarterOuterCylinder s).continuous).subtype_mk _

theorem quarterOuterFaceMap_injective (s : Bool) : Function.Injective (quarterOuterFaceMap s) := by
  intro p q h
  have he : (quarterOuterCylinder s p : ℝ × ℂ) = (quarterOuterCylinder s q : ℝ × ℂ) :=
    congrArg (fun z : outerFace s false false => z.val) h
  exact quarterOuterCylinder_injective s (Subtype.ext he)

/-- Every actual positive outer-cylinder point has its original source lift. -/
theorem quarterOuterFaceMap_surjective (s : Bool) : Function.Surjective (quarterOuterFaceMap s) := by
  intro z
  let q : ℂ := z.val.2
  have hqn : ‖q‖ = 8 := z.property.2
  have hqpos : 0 ≤ q.re ∧ 0 ≤ q.im := by
    simpa [q,quadrant,sgn] using z.property.1.2
  have hring : q ∈ ringQ := ⟨hqpos.1,hqpos.2,by rw [hqn]; norm_num,hqn.le⟩
  have hpage : q ∈ pageQ := by
    rw [pageQ_eq]
    exact Or.inl (Or.inl hring)
  let w : quarterLift := ⟨quadLift q,liftQ_subset_quarterLift (mapsTo_quadLift hpage)⟩
  let v : outerLiftArc := ⟨w,by
    change ‖quadLift q‖ = 1/40
    rw [quadLift_ring hring,norm_ringLift,hqn]
    norm_num⟩
  have hq0 : q ≠ 0 := by
    intro he
    rw [he,norm_zero] at hqn
    norm_num at hqn
  have hb : outerArcBase s v = q := by
    rw [outerArcBase_formula]
    change ringLift (quadLift q) = q
    rw [quadLift_ring hring]
    exact ringLift_ringLift hq0
  have hθ := z.property.1.1.1
  change thF' ≤ z.val.1 ∧ z.val.1 ≤ 2*Real.pi+1/4 at hθ
  let t : unitInterval := ⟨2*(z.val.1-thF'),by
    constructor
    · linarith [hθ.1]
    · unfold thF' at *
      linarith [hθ.2]⟩
  refine ⟨(v,t),?_⟩
  apply Subtype.ext
  change (thF'+t.val/2,outerArcBase s v) = z.val
  apply Prod.ext
  · dsimp [t]
    ring
  · exact hb

/-- The literal original outer cylinder, with a genuine inverse and no image certificate. -/
def quarterOuterCylinderHomeomorph (s : Bool) :
    (outerLiftArc × unitInterval) ≃ₜ outerFace s false false := by
  have : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  have hc : IsClosed outerLiftArc := isClosed_eq (by fun_prop) continuous_const
  have : CompactSpace outerLiftArc := isCompact_iff_compactSpace.mp hc.isCompact
  exact (quarterOuterFaceMap s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (quarterOuterFaceMap s)
      ⟨quarterOuterFaceMap_injective s,quarterOuterFaceMap_surjective s⟩)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
