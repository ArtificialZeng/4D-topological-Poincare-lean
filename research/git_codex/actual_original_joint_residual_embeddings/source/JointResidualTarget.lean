import OriginalJointWholeSourceForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointResidual
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def capOpenFoot {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    (MixedPairs cap g S C⊕SelfCenters cap S) → Set ℂ :=
  Sum.elim (fun p => ball p.val.1 (J.mixed.localData p).plumbing.radius)
    (fun q => ball (J.capSelf.leftPoint q) (J.capSelf.localData q).localData.plumbing.radius∪
      ball (J.capSelf.rightPoint q) (J.capSelf.localData q).localData.plumbing.radius)

def opposingOpenFoot {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    (MixedPairs cap g S C⊕SelfCenters g C) → Set ℂ :=
  Sum.elim (fun p => ball p.val.2 (J.mixed.localData p).plumbing.radius)
    (fun q => ball (J.opposingSelf.leftPoint q) (J.opposingSelf.localData q).localData.plumbing.radius∪
      ball (J.opposingSelf.rightPoint q) (J.opposingSelf.localData q).localData.plumbing.radius)

def capOpenFeet {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) : Set ℂ :=
  ⋃ i, capOpenFoot J i

def opposingOpenFeet {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) : Set ℂ :=
  ⋃ i, opposingOpenFoot J i

def capResidual {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) : Set ℂ :=
  S\capOpenFeet J

def opposingResidual {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) : Set ℂ :=
  C\opposingOpenFeet J

/-- SAME actual residual restrictions, compactness/closed embeddings/disjointness
and full source boundary retention. No normal bundle/framing/neighbor recognition. -/
def ResidualEmbedded {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) : Prop :=
  IsCompact (capResidual J) ∧ IsCompact (opposingResidual J) ∧
  Topology.IsClosedEmbedding (fun z : capResidual J => cap z.val) ∧
  Topology.IsClosedEmbedding (fun z : opposingResidual J => g z.val) ∧
  Disjoint (cap '' capResidual J) (g '' opposingResidual J) ∧
  S\interior S⊆capResidual J ∧ C\interior C⊆opposingResidual J

def residualInjectiveDisjointTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),
    InjOn cap (capResidual J) ∧ InjOn g (opposingResidual J) ∧
    Disjoint (cap '' capResidual J) (g '' opposingResidual J)

def residualEmbeddedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X), ContMDiff IPlane JFour ∞ cap → ContMDiff IPlane JFour ∞ g →
    ∀ (S C : Set ℂ), IsCompact S → IsCompact C →
    ∀ J : JointFinitePlumbing cap g S C, ResidualEmbedded J

end Poincare4D.ActualOriginalJointResidual
#print axioms Poincare4D.ActualOriginalJointResidual.residualEmbeddedTarget
