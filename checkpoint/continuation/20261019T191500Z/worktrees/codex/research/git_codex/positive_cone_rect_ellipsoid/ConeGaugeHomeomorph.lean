import GaugeContinuity
import GaugeEndpoints

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeGauge
variable {m : ℕ}

/-- The raw positive-cone radial isotopy. It is not compactly supported.
The original formula interpolates the anisotropic ray scale linearly. -/
def gaugeHomeomorph (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (s : unitInterval) : Cone m ≃ₜ Cone m where
  toFun := forward r₀ h r₁ s
  invFun := backward r₀ h r₁ s
  left_inv := backward_forward r₀ h r₁ hr₀ hh hr₁ s
  right_inv := forward_backward r₀ h r₁ hr₀ hh hr₁ s
  continuous_toFun := (continuous_forward r₀ h r₁ hr₀ hh hr₁).comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_backward r₀ h r₁ hr₀ hh hr₁).comp
    (continuous_const.prodMk continuous_id)

@[simp] theorem gaugeHomeomorph_apply (r₀ h r₁ : ℝ)
    (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) (s : unitInterval) (w : Cone m) :
    gaugeHomeomorph r₀ h r₁ hr₀ hh hr₁ s w=forward r₀ h r₁ s w := rfl

@[simp] theorem gaugeHomeomorph_symm_apply (r₀ h r₁ : ℝ)
    (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) (s : unitInterval) (w : Cone m) :
    (gaugeHomeomorph r₀ h r₁ hr₀ hh hr₁ s).symm w=backward r₀ h r₁ s w := rfl

@[simp] theorem gaugeHomeomorph_zero (r₀ h r₁ : ℝ)
    (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) :
    gaugeHomeomorph (m:=m) r₀ h r₁ hr₀ hh hr₁ 0=Homeomorph.refl (Cone m) := by
  apply Homeomorph.ext
  exact forward_zero_time r₀ h r₁

theorem gaugeHomeomorph_one_image (r₀ h r₁ : ℝ)
    (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) :
    gaugeHomeomorph r₀ h r₁ hr₀ hh hr₁ 1 '' rectangle (m:=m) r₀ h=ellipsoid r₁ := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (forward_one_mem_iff r₀ h r₁ hr₀ hh hr₁ v).mpr hv
  · intro hw
    refine ⟨backward r₀ h r₁ 1 w,?_,?_⟩
    · apply (forward_one_mem_iff r₀ h r₁ hr₀ hh hr₁ _).mp
      rwa [forward_backward r₀ h r₁ hr₀ hh hr₁]
    · exact forward_backward r₀ h r₁ hr₀ hh hr₁ 1 w

#print axioms gaugeHomeomorph
#print axioms continuous_forward
#print axioms continuous_backward
#print axioms gaugeHomeomorph_one_image
end Poincare4D.PositiveConeGauge
