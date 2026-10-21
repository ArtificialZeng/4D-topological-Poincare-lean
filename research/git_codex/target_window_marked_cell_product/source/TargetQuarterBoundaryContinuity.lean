import TargetQuarterBoundaryValue

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualPuncturedTorusQuadrant

/-- Continuity follows from the seven genuine closed marked faces and their
proved pointwise compatibility, including all three central edges. -/
theorem continuousOn_quarterBoundaryValue (s : Bool) :
    ContinuousOn (quarterBoundaryValue s) quarterBoundary := by
  let S0 : Set (quarterLift × unitInterval) := {p | p.2 = 0}
  let S1 : Set (quarterLift × unitInterval) := {p | p.2 = 1}
  let S2 : Set (quarterLift × unitInterval) := {p | ‖(p.1 : ℂ)‖ = 1/40}
  let S3 : Set (quarterLift × unitInterval) := {p | (p.1 : ℂ).re = 0}
  let S4 : Set (quarterLift × unitInterval) := {p | (p.1 : ℂ).im = 0}
  let S5 : Set (quarterLift × unitInterval) := {p | (p.1 : ℂ).re = 1/2}
  let S6 : Set (quarterLift × unitInterval) := {p | (p.1 : ℂ).im = -(1/2)}
  have hS0 : IsClosed S0 := isClosed_eq continuous_snd continuous_const
  have hS1 : IsClosed S1 := isClosed_eq continuous_snd continuous_const
  have hS2 : IsClosed S2 := isClosed_eq (by fun_prop) continuous_const
  have hS3 : IsClosed S3 := isClosed_eq (by fun_prop) continuous_const
  have hS4 : IsClosed S4 := isClosed_eq (by fun_prop) continuous_const
  have hS5 : IsClosed S5 := isClosed_eq (by fun_prop) continuous_const
  have hS6 : IsClosed S6 := isClosed_eq (by fun_prop) continuous_const
  have h0 : ContinuousOn (quarterBoundaryValue s) S0 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S0 => quarterBoundaryValue s p.val)
    have he : (fun p : S0 => quarterBoundaryValue s p.val) =
        (fun p => quarterFloor s p.val.1) := by
      funext p
      rcases p with ⟨⟨w,t⟩,hp⟩
      change t = 0 at hp
      subst t
      exact quarterBoundaryValue_floor s w
    rw [he]
    fun_prop
  have h1 : ContinuousOn (quarterBoundaryValue s) S1 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S1 => quarterBoundaryValue s p.val)
    have he : (fun p : S1 => quarterBoundaryValue s p.val) =
        (fun p => quarterCeiling s p.val.1) := by
      funext p
      rcases p with ⟨⟨w,t⟩,hp⟩
      change t = 1 at hp
      subst t
      exact quarterBoundaryValue_ceiling s w
    rw [he]
    fun_prop
  have h2 : ContinuousOn (quarterBoundaryValue s) S2 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S2 => quarterBoundaryValue s p.val)
    have he : (fun p : S2 => quarterBoundaryValue s p.val) =
        (fun p => (quarterOuterCylinder s (⟨p.val.1,p.property⟩,p.val.2)).val) := by
      funext p
      exact quarterBoundaryValue_outer s ⟨p.val.1,p.property⟩ p.val.2
    rw [he]
    apply continuous_subtype_val.comp
    apply (quarterOuterCylinder s).continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  have h3 : ContinuousOn (quarterBoundaryValue s) S3 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S3 => quarterBoundaryValue s p.val)
    have he : (fun p : S3 => quarterBoundaryValue s p.val) =
        (fun p => (outerCutProduct s (⟨p.val.1,p.property⟩,p.val.2)).val.val) := by
      funext p
      exact quarterBoundaryValue_realOuter s ⟨p.val.1,p.property⟩ p.val.2
    rw [he]
    apply continuous_subtype_val.comp
    apply continuous_subtype_val.comp
    apply (outerCutProduct s).continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  have h4 : ContinuousOn (quarterBoundaryValue s) S4 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S4 => quarterBoundaryValue s p.val)
    have he : (fun p : S4 => quarterBoundaryValue s p.val) =
        (fun p => (imaginaryOuterCutProduct s (⟨p.val.1,p.property⟩,p.val.2)).val.val) := by
      funext p
      exact quarterBoundaryValue_imagOuter s ⟨p.val.1,p.property⟩ p.val.2
    rw [he]
    apply continuous_subtype_val.comp
    apply continuous_subtype_val.comp
    apply (imaginaryOuterCutProduct s).continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  have h5 : ContinuousOn (quarterBoundaryValue s) S5 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S5 => quarterBoundaryValue s p.val)
    have he : (fun p : S5 => quarterBoundaryValue s p.val) =
        (fun p => (innerCutProduct s (⟨p.val.1,p.property⟩,p.val.2)).val) := by
      funext p
      exact quarterBoundaryValue_realInner s ⟨p.val.1,p.property⟩ p.val.2
    rw [he]
    apply continuous_subtype_val.comp
    apply (innerCutProduct s).continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  have h6 : ContinuousOn (quarterBoundaryValue s) S6 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : S6 => quarterBoundaryValue s p.val)
    have he : (fun p : S6 => quarterBoundaryValue s p.val) =
        (fun p => (imaginaryInnerCutProduct s (⟨p.val.1,p.property⟩,p.val.2)).val) := by
      funext p
      exact quarterBoundaryValue_imagInner s ⟨p.val.1,p.property⟩ p.val.2
    rw [he]
    apply continuous_subtype_val.comp
    apply (imaginaryInnerCutProduct s).continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  have hc := (((((h0.union_of_isClosed h1 hS0 hS1).union_of_isClosed h2
    (hS0.union hS1) hS2).union_of_isClosed h3 ((hS0.union hS1).union hS2) hS3).union_of_isClosed
    h4 (((hS0.union hS1).union hS2).union hS3) hS4).union_of_isClosed h5
    ((((hS0.union hS1).union hS2).union hS3).union hS4) hS5).union_of_isClosed h6
    (((((hS0.union hS1).union hS2).union hS3).union hS4).union hS5) hS6
  apply hc.mono
  intro p hp
  change p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1/40 ∨ (p.1 : ℂ).re = 0 ∨
    (p.1 : ℂ).im = 0 ∨ (p.1 : ℂ).re = 1/2 ∨ (p.1 : ℂ).im = -(1/2) at hp
  change ((((((p.2 = 0 ∨ p.2 = 1) ∨ ‖(p.1 : ℂ)‖ = 1/40) ∨ (p.1 : ℂ).re = 0) ∨
    (p.1 : ℂ).im = 0) ∨ (p.1 : ℂ).re = 1/2) ∨ (p.1 : ℂ).im = -(1/2))
  tauto

def quarterBoundaryMap (s : Bool) : C(quarterBoundary,ℝ × ℂ) :=
  ⟨fun p => quarterBoundaryValue s p.val,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_quarterBoundaryValue s)⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
