import SelectedTriangularConsumer
import PrescribedCollisionCompact

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedSignedGlobalCollision
open ActualSelectedTriangularNormalization ActualRelativeGermFinite
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy ActualPrescribedGlobalCollisions

/-- Actual original-centered closed core. -/
def centeredCore (c:ℂ) (ε:ℝ) (p:ℂ × ℂ) : Prop :=
  (p.1-c,p.2)∈branchCore ε

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Geometric finite generators in the unchanged original source coordinates.
No equality under the thickening occurs in this definition. -/
def signedCoreStep (P:IsolatedDoublePointPacket d S)
    (σ:P.representatives→Bool) (ε:ℝ) (p q:ℂ × ℂ) : Prop :=
  ∃i:P.representatives,centeredCore i.val.val.1 ε p ∧
    centeredCore i.val.val.2 ε q ∧
    (q.1-i.val.val.2,q.2)=KinkyPlumbing.signedSwap (σ i) (p.1-i.val.val.1,p.2)

/-- The genuinely produced smaller product is proved to map inside the old
thickening domain. It is not assumed invariant under C. -/
def globalSignedOutput (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) (C:Diff)
    (σ:P.representatives→Bool) (ε:ℝ) : Prop :=
  ∃Ω:Set ℂ,IsOpen Ω ∧ S⊆Ω ∧ Ω⊆Tn.omega ∧
  ∃r:ℝ,0<r ∧ r<ε ∧ r<Tn.radius ∧
    MapsTo C (Ω ×ˢ ball (0:ℂ) r) (Tn.omega ×ˢ ball (0:ℂ) Tn.radius) ∧
    (∀p∈Ω ×ˢ ball (0:ℂ) r,∀q∈Ω ×ˢ ball (0:ℂ) r,
      Tn.H (C p)=Tn.H (C q) ↔ p=q ∨ signedCoreStep P σ ε p q ∨ signedCoreStep P σ ε q p) ∧
    (∀p q:Ω ×ˢ ball (0:ℂ) r,
      Relation.EqvGen (fun a b:Ω ×ˢ ball (0:ℂ) r=>signedCoreStep P σ ε a.val b.val) p q ↔
        Tn.H (C p.val)=Tn.H (C q.val))

/-- Original selected Tn/P/J input only; all changes and the localization are outputs. -/
def selectedSignedGlobalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [PreconnectedSpace S]
    (_hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S) →
    ∀ (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
      (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∃ a b η:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<η ∧
    ∃ N : ∀ k:BranchLabel P,
      BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) S a b,
    ∃ Z : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    ∃ s ε:ℝ,0<s ∧ s≤a ∧ s≤b ∧ s≤η ∧ 0<ε ∧ ε<s ∧
    ∃ M : ∀ k:BranchLabel P,
      SourceNormalization (selectedChange Tn P J k) (branchRoom s s) ε,
    ∃ A : FiniteAssembly (fun k=>translated (branchCenter k) (M k))
      (fun k=>shift (branchCenter k) '' branchRoom s s)
      (fun k=>shift (branchCenter k) '' (M k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k t,t∈Icc (0:ℝ) 1 → ∀ p,p∈(M k).V →
      secondStageMap Tn Z.K A.K t (shift (branchCenter k) p)=
        branchMap P k (triangularPath (selectedChange Tn P J k) t p)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)∈(P.normal_form i).chart.target ∧
      (KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2,p.1)∈(P.normal_form i).chart.target) ∧
    (∀ i p,p∈branchCore ε → ∀ q,q∈branchCore ε →
      (secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 q) ↔
          q=KinkyPlumbing.signedSwap (decide (normalDet (J i).left_jet.change<0)) p)) ∧
    globalSignedOutput Tn P (secondStageChange Z.K A.K 1)
      (fun i=>decide (normalDet (J i).left_jet.change<0)) ε

end Poincare4D.ActualSelectedSignedGlobalCollision
