import NativeNormalInterpolationMain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology unitInterval
open scoped ContDiff

def augmentedInterpolation (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ)
    (q : ℝ × (ℂ × ℂ)) : ℝ × (ℂ × ℂ) := (q.1,nativeInterpolation Phi center q)

/-- One actual source/normal product for the WHOLE time interval. No pointwise
radius/existence hypothesis is smuggled into the output. -/
structure UniformNativeLinearization (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ)
    (O : Set ℂ) (oldRadius : ℝ) (S : Set ℂ) (V : Set (ℂ × ℂ)) where
  base : Set ℂ
  base_open : IsOpen base
  source_contains : S⊆base
  base_old : base⊆O
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<oldRadius
  time : Set ℝ
  time_open : IsOpen time
  time_contains : Icc (0:ℝ) 1⊆time
  joint_smooth : ContDiffOn ℝ ∞ (nativeInterpolation Phi center) (time ×ˢ (base ×ˢ ball (0:ℂ) radius))
  zero : ∀ t∈time,∀ z∈base,nativeInterpolation Phi center (t,(z,0))=nativeAxis center z
  complete_jet : ∀ t∈time,∀ z∈base,
    fderiv ℝ (fun p => nativeInterpolation Phi center (t,p)) (z,0)=fderiv ℝ Phi (z,0)
  derivative_invertible : ∀ t∈time,∀ p∈base ×ˢ ball (0:ℂ) radius,
    (fderiv ℝ (fun q => nativeInterpolation Phi center (t,q)) p).IsInvertible
  local_homeomorph : ∀ t∈time,IsLocalHomeomorphOn
    (fun p => nativeInterpolation Phi center (t,p)) (base ×ˢ ball (0:ℂ) radius)
  open_embedding : ∀ t∈time,IsOpenEmbedding
    (fun p : base ×ˢ ball (0:ℂ) radius => nativeInterpolation Phi center (t,p.val))
  augmented_injective : InjOn (augmentedInterpolation Phi center) (time ×ˢ (base ×ˢ ball (0:ℂ) radius))
  image_in : ∀ t∈time,MapsTo (fun p => nativeInterpolation Phi center (t,p))
    (base ×ˢ ball (0:ℂ) radius) V

def uniformNativeLinearizationTarget : Prop :=
  ∀ (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ) (O : Set ℂ) (rho : ℝ) (S : Set ℂ) (V : Set (ℂ × ℂ)),
    IsOpen O → 0<rho → ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho) →
    (∀ z∈O,Phi (z,0)=nativeAxis center z) →
    (∀ z∈O,(fderiv ℝ Phi (z,0)).IsInvertible) →
    IsCompact S → S⊆O → IsOpen V → nativeAxis center '' S⊆V →
    Nonempty (UniformNativeLinearization Phi center O rho S V)

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.uniformNativeLinearizationTarget
