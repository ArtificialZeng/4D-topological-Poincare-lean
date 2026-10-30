import AnnularJetMain
import SameGInjectiveLocalChart
import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularCompactSupportedIsotopy
open Set Function Metric Topology
open scoped ContDiff Manifold
open ActualAnnularNormalJetIsotopy ActualUniformZeroFamilyRoom

/-- Genuine supported COORDINATE ambient isotopy tracking the actual initial
fibre jet to the full native map on a whole closed normal core. -/
structure AnnularCompactSupportedData (f : ℂ × ℂ → ℂ × ℂ)
    (O : Set ℂ) (rho : ℝ) (S : Set ℂ) (V : Set (ℂ × ℂ)) where
  sigma : ℝ
  sigma_pos : 0<sigma
  sigma_lt : sigma<rho
  source : Set (ℂ × ℂ)
  source_open : IsOpen source
  core_in_source : S ×ˢ closedBall (0:ℂ) sigma ⊆ source
  source_old : source ⊆ O ×ˢ ball (0:ℂ) rho
  Phi : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ))
  joint_forward : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Phi q.1 q.2)
  joint_inverse : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Phi q.1).symm q.2)
  initial : Phi 0=Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞
  tracking : ∀ t∈Icc (0:ℝ) 1,∀ p∈source,
    Phi t (fibreNormalJet f p)=annularJetFamily f (t,p)
  endpoint : ∀ p∈S ×ˢ closedBall (0:ℂ) sigma,
    Phi 1 (fibreNormalJet f p)=f p
  fixed_zero : ∀ (t : ℝ) (z : ℂ),Phi t (z,0)=(z,0)
  inverse_fixed_zero : ∀ (t : ℝ) (z : ℂ),(Phi t).symm (z,0)=(z,0)
  support : Set (ℂ × ℂ)
  support_compact : IsCompact support
  support_in_V : support ⊆ V
  outside_support : ∀ t : ℝ,EqOn (Phi t) id supportᶜ ∧ EqOn (Phi t).symm id supportᶜ

def annularCompactSupportedTarget : Prop :=
  ∀ (f : ℂ × ℂ → ℂ × ℂ) (O : Set ℂ) (rho : ℝ)
    (S : Set ℂ) (V : Set (ℂ × ℂ)),
    IsOpen O → 0<rho →
    ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho) →
    (∀ z∈O,f (z,0)=(z,0)) →
    (∀ z∈O,(fderiv ℝ f (z,0)).IsInvertible) →
    IsCompact S → S⊆O → IsOpen V →
    (fun z : ℂ => (z,(0:ℂ))) '' S⊆V →
    Nonempty (AnnularCompactSupportedData f O rho S V)

end Poincare4D.ActualAnnularCompactSupportedIsotopy
#print axioms Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget
