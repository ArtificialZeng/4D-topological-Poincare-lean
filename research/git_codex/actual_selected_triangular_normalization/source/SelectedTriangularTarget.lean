import FiniteGermConsumer
import FiniteRooms
import SignedPlumbingTransition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedTriangularNormalization
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

def selectedChange (Tn : PrescribedThickening d S O u)
    (P : IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (k : BranchLabel P) : TriangularChange :=
  if k.2 then (J k.1).right_jet.change else (J k.1).left_jet.change

/-- Stage two starts at the actual first-stage endpoint K1. -/
def secondStageChange (K L : ℝ→Diff) (t:ℝ) : Diff := (L t).trans (K 1)

def secondStageMap (Tn : PrescribedThickening d S O u) (K L : ℝ→Diff)
    (t:ℝ) : (ℂ × ℂ)→X := Tn.H ∘ secondStageChange K L t

/-- Sign-free actual original consumer. Both genuine determinant reflections
are retained independently; no ambient orientation or equal-sign success is
silently inferred from rank. The input J and Tn are the SAME selected upstream
witnesses. Every global change and supported normalization is produced here. -/
def selectedTriangularNormalizationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S) →
    ∀ J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ,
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
        H0 (P.normal_form i) (p.1,reflection (J i).left_jet.change p.2)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) (p.1,reflection (J i).right_jet.change p.2)) ∧
    (∀ i p,p∈branchCore ε →
      (p.1,reflection (J i).left_jet.change p.2)∈(P.normal_form i).chart.target ∧
      (reflection (J i).right_jet.change p.2,p.1)∈(P.normal_form i).chart.target) ∧
    (∀ i p,p∈branchCore ε → ∀ q,q∈branchCore ε →
      (secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 q) ↔
          q=(reflection (J i).left_jet.change p.2,reflection (J i).right_jet.change p.1)))

end Poincare4D.ActualSelectedTriangularNormalization
