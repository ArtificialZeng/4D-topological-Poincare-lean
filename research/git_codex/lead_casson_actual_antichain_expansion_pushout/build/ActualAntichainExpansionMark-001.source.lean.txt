import ActualAntichainExpansionCover
import ActualSelectedShellSharedPort

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree)
open ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open ActualDesignDatum (InnerBoundaryParameters wholeInnerBoundaryParameter parameterGauge_involutive)
open ActualDesignOpenCharts (toPair)
open ActualDepthDesign (stdPath injective_stdPath)

variable {T : LevelTree} (E : AntichainExpansion T)

def rightMark : C(InnerBoundaryParameters,E.newShell) :=
  multiChildOuterMark T (E.depth+1) E.vertex E.incomingSign

theorem rightMark_read (p : InnerBoundaryParameters) :
    (E.rightMark p).val =
      stdPath T (E.depth+1) E.vertex
        (parameterGauge true E.incomingSign (wholeInnerBoundaryParameter p)) :=
  multiChildOuterMark_read T (E.depth+1) E.vertex E.incomingSign p

private def rawMark (p : InnerBoundaryParameters) : E.chartGuard :=
  ⟨toPair (wholeInnerBoundaryParameter p),
    E.rawClosedTwo_subset_guard (mem_sphere_zero_iff_norm.mp p.2.property).le⟩

theorem rightMark_mem_frontier (p : InnerBoundaryParameters) :
    (E.rightMark p).val ∈ frontier E.tube := by
  have h : E.collarChart (E.rawMark p) = (E.rightMark p).val := by
    rw [E.collarChart_read (E.rawMark p) (wholeInnerBoundaryParameter p) rfl,E.rightMark_read]
  rw [← h,E.mem_frontier_iff]
  exact mem_sphere_zero_iff_norm.mp p.2.property

theorem rightMark_mem_old (p : InnerBoundaryParameters) : (E.rightMark p).val ∈ E.oldShell := by
  have h := E.rightMark_mem_frontier p
  rw [← E.overlap_eq] at h
  exact h.1

def leftMark : C(InnerBoundaryParameters,E.oldShell) :=
  ⟨fun p => ⟨(E.rightMark p).val,E.rightMark_mem_old p⟩,
    (continuous_subtype_val.comp E.rightMark.continuous).subtype_mk _⟩

def markedTotal : C(InnerBoundaryParameters,E.total) :=
  E.newIntoTotal.comp E.rightMark

theorem markInOverlap (W : E.RadialWindow) (p : InnerBoundaryParameters) :
    E.markedTotal p ∈ E.leftOpen W ∩ E.rightOpen W :=
  ⟨E.old_mem_leftOpen W (E.rightMark_mem_old p),E.new_mem_rightOpen W (E.rightMark p).property⟩

def markIntoOverlap (W : E.RadialWindow) :
    C(InnerBoundaryParameters,↥(E.leftOpen W ∩ E.rightOpen W : Set _)) :=
  ⟨fun p => ⟨E.markedTotal p,E.markInOverlap W p⟩,
    E.markedTotal.continuous.subtype_mk _⟩

/-- The literal incoming angular/normal mark is a homeomorphism onto the
physical common frontier. -/
def sharedRimHomeomorph : InnerBoundaryParameters ≃ₜ frontier E.tube := by
  let f : InnerBoundaryParameters → frontier E.tube :=
    fun p => ⟨(E.rightMark p).val,E.rightMark_mem_frontier p⟩
  have hc : Continuous f := (continuous_subtype_val.comp E.rightMark.continuous).subtype_mk _
  have hi : Injective f := by
    intro p q h
    have he := congrArg Subtype.val h
    change (E.rightMark p).val = (E.rightMark q).val at he
    rw [E.rightMark_read,E.rightMark_read] at he
    have hp := injective_stdPath T (E.depth+1) E.vertex he
    have hparam := congrArg (parameterGauge true E.incomingSign) hp
    rw [parameterGauge_involutive,parameterGauge_involutive] at hparam
    exact Prod.ext (congrArg (fun a : Parameters => a.1) hparam)
      (Subtype.ext (congrArg (fun a : Parameters => (a.2 : ℂ)) hparam))
  have hs : Surjective f := by
    intro x
    have hTube : x.val ∈ E.tube := (le_of_eq E.tube_closed.closure_eq : closure E.tube ⊆ E.tube)
      x.property.1
    obtain ⟨p,hp⟩ := E.tube_subset_collarChart_range hTube
    have hr : E.collarChart p ∈ frontier E.tube := by rw [hp]; exact x.property
    have h₂ := (E.mem_frontier_iff p).mp hr
    let q : InnerBoundaryParameters := (p.val.1,⟨p.val.2,mem_sphere_zero_iff_norm.mpr h₂⟩)
    refine ⟨q,Subtype.ext ?_⟩
    change (E.rightMark q).val = x.val
    rw [E.rightMark_read,← E.collarChart_read p (wholeInnerBoundaryParameter q) rfl,hp]
  exact hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩)

theorem sharedRimHomeomorph_read (p : InnerBoundaryParameters) :
    (E.sharedRimHomeomorph p).val = (E.rightMark p).val :=
  rfl

end Poincare4D.ActualFrontier.AntichainExpansion
