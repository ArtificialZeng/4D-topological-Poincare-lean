import PlumbingCollisionTarget
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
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

abbrev CompactParameters (S : Set ℂ) (r : ℝ) := S ×ˢ closedBall (0:ℂ) (r/2)
def prescribedPlumbingSetoid (G : CompatiblePlumbingData d S P) (r : ℝ) :
    Setoid (CompactParameters S r) :=
  Relation.EqvGen.setoid (fun p q : CompactParameters S r=>originalPlumbingStep G p.val q.val)
abbrev PrescribedPlumbingQuotient (G : CompatiblePlumbingData d S P) (r : ℝ) :=
  Quotient (prescribedPlumbingSetoid G r)

/-- Quotient result for the literal prescribed relation and SAME actual H. -/
def actualPlumbingQuotientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P),
    ∃ r : ℝ,0<r ∧ r<G.rho ∧
      (∀ p q : CompactParameters S r,
        (prescribedPlumbingSetoid G r).r p q ↔ G.H p.val=G.H q.val) ∧
      ∃ e : PrescribedPlumbingQuotient G r → X,IsClosedEmbedding e ∧
        (∀ p : CompactParameters S r,e (Quotient.mk _ p)=G.H p.val) ∧
        (∀ p : CompactParameters S r,p.val.2=0 → e (Quotient.mk _ p)=d p.val.1)

end Poincare4D.ActualPlumbingCollisionClassification
