import UniformNativeRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUniformZeroFamilyRoom
open Set Function Metric Topology
open scoped ContDiff

def augmentedZeroFamily (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (q : ℝ × (ℂ × ℂ)) : ℝ × (ℂ × ℂ) := (q.1, Psi q)

/-- A single actual whole-product room for every time in an open neighborhood
of the compact time interval. No embedding hypothesis is an input. -/
structure UniformZeroFamilyRoom (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (O : Set ℂ) (oldRadius : ℝ) (S : Set ℂ) (V : Set (ℂ × ℂ)) where
  base : Set ℂ
  base_open : IsOpen base
  source_contains : S ⊆ base
  base_old : base ⊆ O
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < oldRadius
  time : Set ℝ
  time_open : IsOpen time
  time_contains : Icc (0:ℝ) 1 ⊆ time
  joint_smooth : ContDiffOn ℝ ∞ Psi (time ×ˢ (base ×ˢ ball (0:ℂ) radius))
  zero : ∀ t ∈ time, ∀ z ∈ base, Psi (t,(z,0)) = (z,0)
  derivative_invertible : ∀ t ∈ time, ∀ p ∈ base ×ˢ ball (0:ℂ) radius,
    (fderiv ℝ (fun q => Psi (t,q)) p).IsInvertible
  local_homeomorph : ∀ t ∈ time, IsLocalHomeomorphOn
    (fun p => Psi (t,p)) (base ×ˢ ball (0:ℂ) radius)
  open_embedding : ∀ t ∈ time, IsOpenEmbedding
    (fun p : base ×ˢ ball (0:ℂ) radius => Psi (t,p.val))
  augmented_injective : InjOn (augmentedZeroFamily Psi)
    (time ×ˢ (base ×ˢ ball (0:ℂ) radius))
  image_in : ∀ t ∈ time, MapsTo (fun p => Psi (t,p))
    (base ×ˢ ball (0:ℂ) radius) V

def uniformZeroFamilyRoomTarget : Prop :=
  ∀ (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (O : Set ℂ) (rho : ℝ)
    (S : Set ℂ) (V : Set (ℂ × ℂ)),
    IsOpen O → 0 < rho →
    ContDiffOn ℝ ∞ Psi (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) →
    (∀ (t : ℝ), ∀ z ∈ O, Psi (t,(z,0)) = (z,0)) →
    (∀ (t : ℝ), ∀ z ∈ O, (fderiv ℝ (fun p => Psi (t,p)) (z,0)).IsInvertible) →
    IsCompact S → S ⊆ O → IsOpen V →
    (fun z : ℂ => (z,(0:ℂ))) '' S ⊆ V →
    Nonempty (UniformZeroFamilyRoom Psi O rho S V)

end Poincare4D.ActualUniformZeroFamilyRoom
#print axioms Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget
