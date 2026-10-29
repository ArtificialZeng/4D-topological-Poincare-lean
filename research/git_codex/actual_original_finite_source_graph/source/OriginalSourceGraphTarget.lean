import OriginalMarkedGluingForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood ActualOriginalPatchGluing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ}

abbrev SourceSum (S C : Set ℂ) := S ⊕ C

def sourceEval (cap g : ℂ → X) (p : SourceSum S C) : X :=
  Sum.elim (fun z => cap z.val) (fun z => g z.val) p

def sourceImage (cap g : ℂ → X) (S C : Set ℂ) : Set X := cap '' S ∪ g '' C

def sourceLeft (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → SourceSum S C :=
  Sum.elim (fun p => Sum.inl ⟨p.val.1,p.property.1⟩)
    (Sum.elim (fun q => Sum.inl ⟨J.capSelf.leftPoint q,J.capSelf.left_mem q⟩)
      (fun q => Sum.inr ⟨J.opposingSelf.leftPoint q,J.opposingSelf.left_mem q⟩))

def sourceRight (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → SourceSum S C :=
  Sum.elim (fun p => Sum.inr ⟨p.val.2,p.property.2.1⟩)
    (Sum.elim (fun q => Sum.inl ⟨J.capSelf.rightPoint q,J.capSelf.right_mem q⟩)
      (fun q => Sum.inr ⟨J.opposingSelf.rightPoint q,J.opposingSelf.right_mem q⟩))

/-- ONLY explicit original mixed/self endpoint pairs, not the evaluation kernel. -/
def SourceEdge (J : JointFinitePlumbing cap g S C) (p q : SourceSum S C) : Prop :=
  ∃ j : JointIndex cap g S C,p=sourceLeft J j ∧ q=sourceRight J j

def sourceSetoid (J : JointFinitePlumbing cap g S C) : Setoid (SourceSum S C) :=
  Relation.EqvGen.setoid (SourceEdge J)

abbrev SourceQuotient (J : JointFinitePlumbing cap g S C) := Quotient (sourceSetoid J)

structure FiniteOriginalSourceGraph (J : JointFinitePlumbing cap g S C) where
  generators_finite : Finite (JointIndex cap g S C)
  endpoint_value : ∀ j,sourceEval cap g (sourceLeft J j)=sourceEval cap g (sourceRight J j)
  relation_iff : ∀ p q,sourceSetoid J p q ↔ sourceEval cap g p=sourceEval cap g q

def originalSourceGraphTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),
    Nonempty (FiniteOriginalSourceGraph J)

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.originalSourceGraphTarget
