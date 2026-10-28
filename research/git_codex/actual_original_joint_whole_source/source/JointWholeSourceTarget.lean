import OriginalJointPlumbingForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointWholeSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalFiniteSelfPlumbing
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalJointPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def cellChart {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → (X → ℂ × ℂ) :=
  Sum.elim (fun p => (J.mixed.localData p).plumbing.normalForm.chart)
    (Sum.elim (fun q => (J.capSelf.localData q).localData.plumbing.normalForm.chart)
      (fun q => (J.opposingSelf.localData q).localData.plumbing.normalForm.chart))

def cellRadius {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → ℝ :=
  Sum.elim (fun p => (J.mixed.localData p).plumbing.radius)
    (Sum.elim (fun q => (J.capSelf.localData q).localData.plumbing.radius)
      (fun q => (J.opposingSelf.localData q).localData.plumbing.radius))

def allCapFeet {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → Set ℂ :=
  Sum.elim (fun p => closedBall p.val.1 (J.mixed.localData p).plumbing.radius)
    (Sum.elim (fun q => selfFootprints (J.capSelf.localData q)) (fun _ => ∅))

def allOpposingFeet {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → Set ℂ :=
  Sum.elim (fun p => closedBall p.val.2 (J.mixed.localData p).plumbing.radius)
    (Sum.elim (fun _ => ∅) (fun q => selfFootprints (J.opposingSelf.localData q)))

/-- Literal WHOLE-original-two-disk union, not just two selected germs.
Both source preimages are marked, with empty opposite-sheet preimage at self cells. -/
def WholeSourceRecognition {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : Prop :=
  ∀ i, cellChart J i '' (((cap '' S)∪(g '' C))∩
    jointCells J.mixed J.capSelf J.opposingSelf i)=
      leftCore (cellRadius J i)∪rightCore (cellRadius J i) ∧
    S∩cap ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i=allCapFeet J i ∧
    C∩g ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i=allOpposingFeet J i

def capSelfImagesAvoidOpposingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (_J : JointFinitePlumbing cap g S C),
      Disjoint (ActualImmersionSelfPairs.doublePointImages cap S) (g '' C)

/-- Shrink only actual cap-self models, keep mixed/opposing records literally.
WHOLE-union/source formulas are conclusions, not original success inputs. -/
def jointWholeSourceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X), ContMDiff IPlane JFour ∞ cap → ContMDiff IPlane JFour ∞ g →
    ∀ (S C : Set ℂ), IsCompact C → ∀ J : JointFinitePlumbing cap g S C,
    ∃ J' : JointFinitePlumbing cap g S C,
      J'.mixed=J.mixed ∧ J'.opposingSelf=J.opposingSelf ∧
      (∀ q, J'.capSelf.leftPoint q=J.capSelf.leftPoint q ∧
        J'.capSelf.rightPoint q=J.capSelf.rightPoint q ∧
        HEq (J'.capSelf.localData q).localData.plumbing.normalForm
          (J.capSelf.localData q).localData.plumbing.normalForm ∧
        (J'.capSelf.localData q).localData.plumbing.radius<
          (J.capSelf.localData q).localData.plumbing.radius ∧
        (J'.capSelf.localData q).localData.neighborhood⊆
          (J.capSelf.localData q).localData.neighborhood∩(g '' C)ᶜ ∧
        selfCell (J'.capSelf.localData q)⊆selfCell (J.capSelf.localData q)) ∧
      (∀ q, Disjoint (J'.capSelf.localData q).localData.neighborhood (g '' C)) ∧
      WholeSourceRecognition J'

end Poincare4D.ActualOriginalJointWholeSource
#print axioms Poincare4D.ActualOriginalJointWholeSource.jointWholeSourceTarget
