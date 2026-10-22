import SameHPlumbingMain
import PlumbingCollisionMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedGlobalCollisionNextSpec
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

/-- Actual nonlinear relation, independent of equality under H. All three
partial-coordinate domain tests are retained explicitly. -/
def prescribedPlumbingStep (Tn : PrescribedThickening d S O u)
    (P : IsolatedDoublePointPacket d S) {δ ρ : ℝ}
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (p q : Ambient) : Prop :=
  ∃ i:P.representatives,
    (p.1-i.val.val.1,p.2)∈(J i).left.target ∧
    (q.1-i.val.val.2,q.2)∈(J i).right.target ∧
    plumbingTransition (J i).left_jet.change (J i).right_jet.change
      ((J i).left.symm (p.1-i.val.val.1,p.2))∈(J i).right.source ∧
    (q.1-i.val.val.2,q.2)=conjugatedTransition (J i).left (J i).right
      (J i).left_jet.change (J i).right_jet.change (p.1-i.val.val.1,p.2)

/-- RAW successor specification, NOT yet proved in this scope. It shrinks around
the original compact zero section while retaining H, u and every actual pair. -/
def sameHPrescribedGlobalCollisionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (_hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (O : Set ℂ) (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (_hcenters : ∀ i:P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ δ ρ : ℝ,0<δ ∧ 0<ρ ∧ ρ<Tn.radius ∧
      (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
        sourceClosedBall i.val.val.2 δ⊆interior S) ∧
      ∃ J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ,
      ∃ Ω:Set ℂ,IsOpen Ω ∧ S⊆Ω ∧ Ω⊆Tn.omega ∧
      ∃ r:ℝ,0<r ∧ r<ρ ∧
        ∀ p∈Ω ×ˢ ball (0:ℂ) r,∀ q∈Ω ×ˢ ball (0:ℂ) r,
          (Tn.H p=Tn.H q ↔ p=q ∨
            prescribedPlumbingStep Tn P J p q ∨ prescribedPlumbingStep Tn P J q p)

#print axioms prescribedPlumbingStep
#print axioms sameHPrescribedGlobalCollisionTarget
end Poincare4D.ActualPrescribedGlobalCollisionNextSpec
