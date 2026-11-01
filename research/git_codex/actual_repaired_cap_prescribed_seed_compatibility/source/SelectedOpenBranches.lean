import SelectedSelfPairs
import SelectedSelfCellRoom
import CompactTwoBranchExclusion
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualDoublePointNormalForm ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {S C : Set ℂ} {Q : FiniteMixedPlumbingFamily f g S C}

def selectedNormalForm (SF : FiniteSelfPlumbingFamily f g S C Q)
    (i : selectedRepresentatives SF) :
    DoublePointNormalForm f f i.val.val.1 i.val.val.2 (f i.val.val.1) :=
  rebaseSelfNormalForm ((SF.localData (selectedPhysicalEquiv SF i)).localData.plumbing.normalForm)
    (selected_physical_labels SF i).2.1 (selected_physical_labels SF i).2.2
    (selected_physical_labels SF i).1.symm

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem selectedNormalForm_chart (SF : FiniteSelfPlumbingFamily f g S C Q)
    (i : selectedRepresentatives SF) :
    (selectedNormalForm SF i).chart=
      ((SF.localData (selectedPhysicalEquiv SF i)).localData.plumbing.normalForm).chart :=
  rebaseSelfNormalForm_chart _ _ _ _

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem selectedNormalForm_radius (SF : FiniteSelfPlumbingFamily f g S C Q)
    (i : selectedRepresentatives SF) :
    (selectedNormalForm SF i).radius=
      ((SF.localData (selectedPhysicalEquiv SF i)).localData.plumbing.normalForm).radius :=
  rebaseSelfNormalForm_radius _ _ _ _

/-- Actual open two-branch data inside the SAME selected closed physical cell. -/
structure SelectedOpenBranches (SF : FiniteSelfPlumbingFamily f g S C Q)
    (i : selectedRepresentatives SF) where
  target : Set X
  target_open : IsOpen target
  target_center : f i.val.val.1∈target
  target_chart : target⊆(selectedNormalForm SF i).chart.source
  target_old_cell : target⊆selfCell (SF.localData (selectedPhysicalEquiv SF i))
  target_old_neighborhood : target⊆(SF.localData (selectedPhysicalEquiv SF i)).localData.neighborhood
  left : Set ℂ
  right : Set ℂ
  left_open : IsOpen left
  right_open : IsOpen right
  left_center : i.val.val.1∈left
  right_center : i.val.val.2∈right
  disjoint : Disjoint left right
  left_target : MapsTo f left target
  right_target : MapsTo f right target
  left_domain : ∀ z∈left,z-i.val.val.1∈ball (0:ℂ) (selectedNormalForm SF i).radius
  right_domain : ∀ z∈right,z-i.val.val.2∈ball (0:ℂ) (selectedNormalForm SF i).radius
  left_axis : ∀ z∈left,(selectedNormalForm SF i).chart (f z)=(z-i.val.val.1,0)
  right_axis : ∀ z∈right,(selectedNormalForm SF i).chart (f z)=(0,z-i.val.val.2)
  no_hidden : ∀ z∈S,f z∈target ↔ z∈left ∨ z∈right

theorem selected_open_branches_holds (SF : FiniteSelfPlumbingFamily f g S C Q)
    (hf : Continuous f) (hS : IsCompact S) (hn : selfTriples f S=∅)
    (i : selectedRepresentatives SF) : Nonempty (SelectedOpenBranches SF i) := by
  let q := selectedPhysicalEquiv SF i
  obtain ⟨U,hU,hqU,hcell,hneigh⟩ := selected_self_cell_open_room f S
    (SF.leftPoint q) (SF.rightPoint q) q.val (SF.localData q)
  have hcenter : f i.val.val.1∈U := by
    rw [←(selected_physical_labels SF i).1]
    exact hqU
  obtain ⟨V,L,R,hVo,hVc,hVU,hVchart,hLo,hRo,hLc,hRc,hLR,hLT,hRT,hLd,hRd,hLa,hRa,hNo⟩ :=
    compact_two_branch_exclusion f hf S hS hn i.val.val i.val.property
      (selectedNormalForm SF i) U hU hcenter
  exact ⟨{
    target := V
    target_open := hVo
    target_center := hVc
    target_chart := hVchart
    target_old_cell := hVU.trans hcell
    target_old_neighborhood := hVU.trans hneigh
    left := L
    right := R
    left_open := hLo
    right_open := hRo
    left_center := hLc
    right_center := hRc
    disjoint := hLR
    left_target := hLT
    right_target := hRT
    left_domain := hLd
    right_domain := hRd
    left_axis := hLa
    right_axis := hRa
    no_hidden := hNo }⟩
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
