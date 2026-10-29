import OriginalTubeWindowForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def openPolydisk (r : ℝ) : Set (ℂ × ℂ) := ball (0:ℂ) r ×ˢ ball (0:ℂ) r

def cellChartSource {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    JointIndex cap g S C → Set X :=
  Sum.elim (fun p => (J.mixed.localData p).plumbing.normalForm.chart.source)
    (Sum.elim (fun q => (J.capSelf.localData q).localData.plumbing.normalForm.chart.source)
      (fun q => (J.opposingSelf.localData q).localData.plumbing.normalForm.chart.source))

def allCapOpenFoot {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    JointIndex cap g S C → Set ℂ :=
  Sum.elim (fun p => capOpenFoot J (Sum.inl p))
    (Sum.elim (fun q => capOpenFoot J (Sum.inr q)) (fun _ => ∅))

def allOpposingOpenFoot {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    JointIndex cap g S C → Set ℂ :=
  Sum.elim (fun p => opposingOpenFoot J (Sum.inl p))
    (Sum.elim (fun _ => ∅) (fun q => opposingOpenFoot J (Sum.inr q)))

/-- Actual AMBIENT interiors, SAME charts/radii and WHOLE-original-source
preimages. Both self branches and empty absent-family cases remain explicit. -/
structure JointCellInteriors {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) where
  toModel : ∀ j, {z : X // z∈interior (jointCells J.mixed J.capSelf J.opposingSelf j)} ≃ₜ
    {v : ℂ × ℂ // v∈openPolydisk (cellRadius J j)}
  toModel_apply : ∀ j z, (toModel j z).val=cellChart J j z.val
  interior_chart : ∀ j, interior (jointCells J.mixed J.capSelf J.opposingSelf j)=
    cellChartSource J j ∩ cellChart J j ⁻¹' openPolydisk (cellRadius J j)
  closure_cell : ∀ j, closure (interior (jointCells J.mixed J.capSelf J.opposingSelf j))=
    jointCells J.mixed J.capSelf J.opposingSelf j
  cap_preimage : ∀ j, S∩cap ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j)=allCapOpenFoot J j
  opposing_preimage : ∀ j, C∩g ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j)=allOpposingOpenFoot J j
  cap_feet_union : (⋃ j,allCapOpenFoot J j)=capOpenFeet J
  opposing_feet_union : (⋃ j,allOpposingOpenFoot J j)=opposingOpenFeet J

def jointCellInteriorTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),
    WholeSourceRecognition J → Nonempty (JointCellInteriors J)

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget
