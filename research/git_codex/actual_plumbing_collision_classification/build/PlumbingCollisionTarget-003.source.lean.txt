import PlumbingPastingFinalConsumers
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCollisionClassification
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Original finite plumbing relation, defined independently of H equality. -/
def originalPlumbingStep (G : CompatiblePlumbingData d S P) (p q : ℂ × ℂ) : Prop :=
  ∃ i : P.representatives,
    p.1-i.val.val.1∈ball (0:ℂ) G.delta ∧
    q.1-i.val.val.2∈ball (0:ℂ) G.delta ∧
    (q.1-i.val.val.2,q.2)=
      plumbingTransition (G.jets.left i).change (G.jets.right i).change
        (p.1-i.val.val.1,p.2)

def actualPlumbingCollisionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P),
    ∃ O : Set ℂ, IsOpen O ∧ S⊆O ∧ O⊆G.Omega ∧
    ∃ r : ℝ,0<r ∧ r<G.rho ∧
      ∀ p∈O ×ˢ ball (0:ℂ) r,∀ q∈O ×ˢ ball (0:ℂ) r,
        (G.H p=G.H q ↔ p=q ∨ originalPlumbingStep G p q ∨ originalPlumbingStep G q p)

end Poincare4D.ActualPlumbingCollisionClassification
