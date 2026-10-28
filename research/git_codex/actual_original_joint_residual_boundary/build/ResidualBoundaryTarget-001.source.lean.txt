import OriginalJointResidualForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualBoundary
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def capBoundaryFoot {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    (MixedPairs cap g S C⊕SelfCenters cap S) → Set ℂ :=
  Sum.elim (fun p => sphere p.val.1 (J.mixed.localData p).plumbing.radius)
    (fun q => sphere (J.capSelf.leftPoint q) (J.capSelf.localData q).localData.plumbing.radius∪
      sphere (J.capSelf.rightPoint q) (J.capSelf.localData q).localData.plumbing.radius)

def opposingBoundaryFoot {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    (MixedPairs cap g S C⊕SelfCenters g C) → Set ℂ :=
  Sum.elim (fun p => sphere p.val.2 (J.mixed.localData p).plumbing.radius)
    (fun q => sphere (J.opposingSelf.leftPoint q) (J.opposingSelf.localData q).localData.plumbing.radius∪
      sphere (J.opposingSelf.rightPoint q) (J.opposingSelf.localData q).localData.plumbing.radius)

def allCapBoundary {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    JointIndex cap g S C → Set ℂ :=
  Sum.elim (fun p => capBoundaryFoot J (Sum.inl p))
    (Sum.elim (fun q => capBoundaryFoot J (Sum.inr q)) (fun _ => ∅))

def allOpposingBoundary {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    JointIndex cap g S C → Set ℂ :=
  Sum.elim (fun p => opposingBoundaryFoot J (Sum.inl p))
    (Sum.elim (fun _ => ∅) (fun q => opposingBoundaryFoot J (Sum.inr q)))

def leftBoundary (r : ℝ) : Set (ℂ × ℂ) := {z | z.1∈sphere (0:ℂ) r ∧ z.2=0}
def rightBoundary (r : ℝ) : Set (ℂ × ℂ) := {z | z.2∈sphere (0:ℂ) r ∧ z.1=0}

def ResidualSourceBoundary {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : Prop :=
  ∀ i, capResidual J∩cap ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i=allCapBoundary J i ∧
    opposingResidual J∩g ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i=allOpposingBoundary J i

/-- POINTWISE original source-circle marking in the SAME native chart, retaining
both branches and their order. This is not a merely setwise circle recognition. -/
def NativeBoundaryMarking {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : Prop :=
  (∀ p, (∀ z∈sphere p.val.1 (J.mixed.localData p).plumbing.radius,
      cellChart J (Sum.inl p) (cap z)=(z-p.val.1,0)) ∧
    (∀ z∈sphere p.val.2 (J.mixed.localData p).plumbing.radius,
      cellChart J (Sum.inl p) (g z)=(0,z-p.val.2))) ∧
  (∀ q, (∀ z∈sphere (J.capSelf.leftPoint q) (J.capSelf.localData q).localData.plumbing.radius,
      cellChart J (Sum.inr (Sum.inl q)) (cap z)=(z-J.capSelf.leftPoint q,0)) ∧
    (∀ z∈sphere (J.capSelf.rightPoint q) (J.capSelf.localData q).localData.plumbing.radius,
      cellChart J (Sum.inr (Sum.inl q)) (cap z)=(0,z-J.capSelf.rightPoint q))) ∧
  (∀ q, (∀ z∈sphere (J.opposingSelf.leftPoint q) (J.opposingSelf.localData q).localData.plumbing.radius,
      cellChart J (Sum.inr (Sum.inr q)) (g z)=(z-J.opposingSelf.leftPoint q,0)) ∧
    (∀ z∈sphere (J.opposingSelf.rightPoint q) (J.opposingSelf.localData q).localData.plumbing.radius,
      cellChart J (Sum.inr (Sum.inr q)) (g z)=(0,z-J.opposingSelf.rightPoint q)))

def ResidualModelBoundary {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : Prop :=
  (∀ i, cellChart J i '' (((cap '' capResidual J)∪(g '' opposingResidual J))∩
    jointCells J.mixed J.capSelf J.opposingSelf i)=
      leftBoundary (cellRadius J i)∪rightBoundary (cellRadius J i)) ∧ NativeBoundaryMarking J

def residualSourceBoundaryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),
    WholeSourceRecognition J → ResidualSourceBoundary J

def residualModelBoundaryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),
    WholeSourceRecognition J → ResidualModelBoundary J

end Poincare4D.ActualOriginalResidualBoundary
#print axioms Poincare4D.ActualOriginalResidualBoundary.residualModelBoundaryTarget
