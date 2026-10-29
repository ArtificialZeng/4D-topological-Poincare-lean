import DominantCollarControlCore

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



lemma collar_native_cross_formula (B : CollarBundle X)
    (c : TwoSidedAttachingCollar B.P B.selected.annular B.selected.foot
      B.selected.product B.selected.cell B.selected.overlap)
    (hw : ∀ p,B.P.plumbing.normalForm.chart (bundleMap B c.room.eps c.room.eta p)∈dominantWedge B.side)
    (t : I) (p : CollarParameters c.room.eps c.room.eta) :
    crossHomotopy ((t:ℝ),B.P.plumbing.normalForm.chart (bundleMap B c.room.eps c.room.eta p))=
      B.P.plumbing.normalForm.chart (bundleMap B c.room.eps c.room.eta (normalScale t p)) := by
  have hp := hw p
  rw [show bundleMap B c.room.eps c.room.eta=actualCollarMap B.selected.product c.room.eps c.room.eta from rfl,
    c.chart_identity] at hp
  rw [show bundleMap B c.room.eps c.room.eta=actualCollarMap B.selected.product c.room.eps c.room.eta from rfl,
    c.chart_identity,c.chart_identity]
  rcases (Bool.eq_false_or_eq_true B.side).symm with hb | hb
  · have hp' : 2*‖centerNormal B.selected.foot p.2.2.val‖≤
        ‖((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ)‖ := by
      exact le_of_lt (by simpa [dominantWedge,outputNormalization,hb] using hp)
    simp only [outputNormalization,hb,Bool.false_eq_true,ite_false]
    change crossHomotopy ((t:ℝ),
      (((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),centerNormal B.selected.foot p.2.2.val))=
      (((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),centerNormal B.selected.foot ((1-(t:ℝ)) • p.2.2.val))
    rw [map_smul]
    exact cross_left_homotopy t hp'

  · have hp' : 2*‖centerNormal B.selected.foot p.2.2.val‖≤
        ‖((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ)‖ := by
      exact le_of_lt (by simpa [dominantWedge,outputNormalization,hb] using hp)
    simp only [outputNormalization,hb,ite_true]
    change crossHomotopy ((t:ℝ),
      (centerNormal B.selected.foot p.2.2.val,((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ)))=
      (centerNormal B.selected.foot ((1-(t:ℝ)) • p.2.2.val),((B.P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ))
    rw [map_smul]
    exact cross_right_homotopy t hp'


lemma collar_physical_cross_formula (B : CollarBundle X)
    (c : TwoSidedAttachingCollar B.P B.selected.annular B.selected.foot
      B.selected.product B.selected.cell B.selected.overlap)
    (hw : ∀ p,B.P.plumbing.normalForm.chart (bundleMap B c.room.eps c.room.eta p)∈dominantWedge B.side)
    (t : I) (p : CollarParameters c.room.eps c.room.eta) :
    extendedCrossCollapse B t (bundleMap B c.room.eps c.room.eta p)=
      bundleMap B c.room.eps c.room.eta (normalScale t p) := by
  unfold extendedCrossCollapse
  rw [collar_native_cross_formula B c hw t p]
  exact B.P.plumbing.normalForm.chart.left_inv (collar_chart_source B c (normalScale t p))

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.collar_physical_cross_formula
