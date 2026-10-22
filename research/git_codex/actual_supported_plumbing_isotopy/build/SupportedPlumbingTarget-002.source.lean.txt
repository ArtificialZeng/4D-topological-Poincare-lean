import TriangularPath
import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
abbrev Ambient := ℂ × ℂ

def closedPolydisk (ε : ℝ) : Set Ambient :=
  Metric.closedBall 0 ε ×ˢ Metric.closedBall 0 ε

def supportedPathTarget : Prop :=
  ∀ (C : TriangularChange) (K U : Set Ambient), IsCompact K → IsOpen U →
  (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, triangularPath C t x ∈ U) →
  ∃ V : Set Ambient, IsOpen V ∧ K ⊆ V ∧
  ∃ Φ : ℝ → (Ambient ≃ₘ[ℝ] Ambient),
    ContDiff ℝ ∞ (fun p : ℝ × Ambient => Φ p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × Ambient => (Φ p.1).symm p.2) ∧
    Φ 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ V, Φ t (C.Lambda x) = triangularPath C t x) ∧
    (∀ t u, Φ t (u,0) = (u,0) ∧ (Φ t).symm (u,0) = (u,0)) ∧
    ∃ Q : Set Ambient, IsCompact Q ∧ Q ⊆ U ∧ ∀ t,
      EqOn (Φ t) id Qᶜ ∧ EqOn (Φ t).symm id Qᶜ

/-- Concrete supported source normalization, retaining the actual conjugation witness. -/
structure SourceNormalization (C : TriangularChange) (R : Set Ambient) (ε : ℝ) where
  V : Set Ambient
  open_V : IsOpen V
  core_sub : closedPolydisk ε ⊆ V
  V_sub : V ⊆ R
  Phi : ℝ → (Ambient ≃ₘ[ℝ] Ambient)
  Psi : ℝ → (Ambient ≃ₘ[ℝ] Ambient)
  conjugation : ∀ t p, Psi t p = C.Lambda.symm (Phi t (C.Lambda p))
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Ambient => Psi p.1 p.2)
  smooth_inv : ContDiff ℝ ∞ (fun p : ℝ × Ambient => (Psi p.1).symm p.2)
  initial_eq : Psi 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞
  matching : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ V,
    Psi t p = C.Lambda.symm (triangularPath C t p)
  axis : ∀ t u, Psi t (u,0) = (u,0) ∧ (Psi t).symm (u,0) = (u,0)
  Q : Set Ambient
  compact_Q : IsCompact Q
  Q_sub : Q ⊆ R
  outside : ∀ t, EqOn (Psi t) id Qᶜ ∧ EqOn (Psi t).symm id Qᶜ
  preserves : ∀ t, MapsTo (Psi t) R R ∧ MapsTo (Psi t).symm R R

def sourceRoomTarget : Prop :=
  ∀ (C : TriangularChange) (R : Set Ambient), IsOpen R → (0:Ambient) ∈ R →
    ∃ ε > 0, Nonempty (SourceNormalization C R ε)
end Poincare4D.ActualSupportedPlumbingIsotopy
