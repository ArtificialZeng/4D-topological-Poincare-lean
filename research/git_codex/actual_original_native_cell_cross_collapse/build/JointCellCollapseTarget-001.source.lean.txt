import NativeCrossCollapseMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The old actual native closed-cell models, all three physical kinds. -/
structure JointCellModels {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) where
  toModel : ∀ j : JointIndex cap g S C,
    (jointCells J.mixed J.capSelf J.opposingSelf j) ≃ₜ (closedPolydisk (cellRadius J j))
  value : ∀ j z,(toModel j z).val=cellChart J j z.val

/-- Actual continuous closed-cell strong deformation onto the WHOLE original
image intersection. All source/chart/radius choices are the supplied old ones. -/
structure JointCellCollapse {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) where
  models : JointCellModels J
  homotopy : ∀ j : JointIndex cap g S C,
    I × (jointCells J.mixed J.capSelf J.opposingSelf j) →
      (jointCells J.mixed J.capSelf J.opposingSelf j)
  continuous : ∀ j,Continuous (homotopy j)
  chart_formula : ∀ j t z,
    cellChart J j (homotopy j (t,z)).val=
      crossHomotopy ((t:ℝ),cellChart J j z.val)
  zero : ∀ j z,homotopy j (0,z)=z
  fixed : ∀ j t z,z.val∈(cap '' S)∪(g '' C) → homotopy j (t,z)=z
  endpoint_original : ∀ j z,(homotopy j (1,z)).val∈(cap '' S)∪(g '' C)
  endpoint_range : ∀ j,range (fun z => (homotopy j (1,z)).val)=
    (((cap '' S)∪(g '' C))∩jointCells J.mixed J.capSelf J.opposingSelf j)

def jointCellCollapseTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),
    WholeSourceRecognition J → Nonempty (JointCellCollapse J)

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.jointCellCollapseTarget
