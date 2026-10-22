import GermCoordinateTransport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

def branchRoom (δ ρ : ℝ) : Set Ambient := ball (0:ℂ) δ ×ˢ ball (0:ℂ) ρ
def branchCore (ε : ℝ) : Set Ambient := closedBall (0:ℂ) ε ×ˢ closedBall (0:ℂ) ε

/-- Supported extension of the genuine nonlinear branch germ. The isotopy lives
in source coordinates; its endpoint matches only a produced smaller full core.
The whole original physical frontier is fixed after translation by center. -/
structure BranchGermExtension
    (C : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞)
    (center : ℂ) (S : Set ℂ) (δ ρ : ℝ) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_delta : epsilon < δ
  epsilon_rho : epsilon < ρ
  D : ℝ → (Ambient ≃ₘ[ℝ] Ambient)
  smooth : ContDiff ℝ ∞ (fun q : ℝ × Ambient => D q.1 q.2)
  smooth_inv : ContDiff ℝ ∞ (fun q : ℝ × Ambient => (D q.1).symm q.2)
  initial : D 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞
  matching : ∀ p∈branchCore epsilon,D 1 p=C p
  inverse_matching : ∀ p∈branchCore epsilon,(D 1).symm (C p)=p
  axis : ∀ t z,D t (z,0)=(z,0) ∧ (D t).symm (z,0)=(z,0)
  Q : Set Ambient
  compact_Q : IsCompact Q
  support_sub : Q ⊆ branchRoom δ ρ
  outside : ∀ t p,p∉Q → D t p=p ∧ (D t).symm p=p
  preserves : ∀ t,MapsTo (D t) (branchRoom δ ρ) (branchRoom δ ρ) ∧
    MapsTo (D t).symm (branchRoom δ ρ) (branchRoom δ ρ)
  frontier_fixed : ∀ t z,z∈frontier S → ∀ w:ℂ,
    D t (z-center,w)=(z-center,w) ∧ (D t).symm (z-center,w)=(z-center,w)

/-- No desired extension is an input. The original finite prescribed plumbing
producer first supplies J; the relative germ theorem then extends its literal
left/right maps. H and its native prescribed jets are never replaced. -/
def sameHPrescribedBranchExtensionsTarget : Prop :=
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
      ∀ i:P.representatives,
        ∃ L : BranchGermExtension (J i).left i.val.val.1 S δ ρ,
        ∃ R : BranchGermExtension (J i).right i.val.val.2 S δ ρ,
          (∀ p∈branchCore L.epsilon,
            centeredH Tn.H i.val.val.1 (L.D 1 p)=
              H0 (P.normal_form i) ((J i).left_jet.change.Lambda p)) ∧
          (∀ p∈branchCore R.epsilon,
            centeredH Tn.H i.val.val.2 (R.D 1 p)=
              H1 (P.normal_form i) ((J i).right_jet.change.Lambda p))

end Poincare4D.ActualRelativeGermPlumbing
