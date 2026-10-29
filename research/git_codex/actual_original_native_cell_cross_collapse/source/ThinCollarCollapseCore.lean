import CollarCrossFormulaCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalPlumbingNormalLoop ActualOriginalAnnularNormalTransition
open ActualOriginalResidualPlumbingOverlap ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]



theorem produce_thin_collar_collapse (B : CollarBundle X) (V : Set X)
    (hV : IsOpen V) (hCore : range (bundleCore B)⊆V) : Nonempty (ThinCollarCollapse B V) := by
  obtain ⟨R,hw⟩ := dominant_controlled_shrink B V hV hCore
  let c := R.collar
  have hn := collar_native_cross_formula B c hw
  have hp := collar_physical_cross_formula B c hw
  have hCont : Continuous (fun q : I × CollarParameters c.room.eps c.room.eta =>
      extendedCrossCollapse B q.1 (bundleMap B c.room.eps c.room.eta q.2)) := by
    have he : (fun q : I × CollarParameters c.room.eps c.room.eta =>
        extendedCrossCollapse B q.1 (bundleMap B c.room.eps c.room.eta q.2))=
        (fun q => bundleMap B c.room.eps c.room.eta (normalScale q.1 q.2)) := by
      funext q;exact hp q.1 q.2
    rw [he]
    exact c.embedding.continuous.comp (collar_normal_scale_continuous _ _)
  exact ⟨{
    shrink := R,wedge := hw,source := collar_chart_source B c
    target_all_time := fun t p => by
      rw [hn t p];exact B.P.plumbing.normalForm.chart.map_source (collar_chart_source B c (normalScale t p))
    native_formula := hn,physical_formula := hp,joint_continuous := hCont
    cell_iff := c.cell_iff,interior_iff := collar_interior_cut B c,frontier_iff := c.frontier_iff
    positive_outside := fun p ht hc => not_lt_of_ge ((c.cell_iff p).mp hc) ht }⟩

theorem thinCollarCollapseTarget_holds : thinCollarCollapseTarget := by
  intro X _ _ _ _ B V hV hCore
  exact produce_thin_collar_collapse B V hV hCore

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.thinCollarCollapseTarget_holds
