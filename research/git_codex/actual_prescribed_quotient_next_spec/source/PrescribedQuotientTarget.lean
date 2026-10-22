import PrescribedGlobalCollisionMain
import Mathlib.Topology.Constructions

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedQuotientNextSpec
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

/-- Entire actual open product domain, not a compact core or disjoint-room coproduct. -/
abbrev OpenParameters (Ω : Set ℂ) (r : ℝ) := Ω ×ˢ ball (0:ℂ) r

/-- Generated ONLY by the actual original nonlinear plumbing transitions.
Equality under H is a theorem about this relation, never its definition. -/
def nonlinearPlumbingSetoid (Tn : PrescribedThickening d S O u)
    (P : IsolatedDoublePointPacket d S) {δ ρ : ℝ}
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω : Set ℂ) (r : ℝ) : Setoid (OpenParameters Ω r) :=
  Relation.EqvGen.setoid (fun p q : OpenParameters Ω r =>
    prescribedPlumbingStep Tn P J p.val q.val)

abbrev NonlinearPlumbingQuotient (Tn : PrescribedThickening d S O u)
    (P : IsolatedDoublePointPacket d S) {δ ρ : ℝ}
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω : Set ℂ) (r : ℝ) := Quotient (nonlinearPlumbingSetoid Tn P J Ω r)

/-- Actual finite nonlinear quotient realization of the SAME given prescribed H.
The output is the full open image, with every original parameter retained.
There is no signed-standardness, global injection of H, or attaching-pair claim. -/
def sameHPrescribedOpenQuotientTarget : Prop :=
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
        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ Tn.H (OpenParameters Ω r) ∧
        (∀ p q : OpenParameters Ω r,
          (nonlinearPlumbingSetoid Tn P J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val) ∧
        IsOpen (Tn.H '' OpenParameters Ω r) ∧
        d '' S ⊆ Tn.H '' OpenParameters Ω r ∧
        ∃ E : NonlinearPlumbingQuotient Tn P J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r),
          (∀ p : OpenParameters Ω r,(E (Quotient.mk _ p)).val=Tn.H p.val) ∧
          (∀ y : Tn.H '' OpenParameters Ω r,∀ p : OpenParameters Ω r,
            Tn.H p.val=y.val → E.symm y=Quotient.mk _ p) ∧
          (∀ p : OpenParameters Ω r,p.val.2=0 → (E (Quotient.mk _ p)).val=d p.val.1) ∧
          (∀ p q : OpenParameters Ω r,p.val.1∈frontier S →
            (Quotient.mk (nonlinearPlumbingSetoid Tn P J Ω r) p=Quotient.mk _ q ↔ p=q))

end Poincare4D.ActualPrescribedQuotientNextSpec
