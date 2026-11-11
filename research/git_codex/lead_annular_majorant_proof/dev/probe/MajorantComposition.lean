import LayerPasting
import MajorantTransport
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set
open Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel

theorem majorant_comp {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (r₁ : X → Y) (r₂ : Y → Z) (hc₁ : Continuous r₁) (hc₂ : Continuous r₂)
    (A : Set X) (h₁ : MajorantNearHomeomorphismRel r₁ A)
    (h₂ : MajorantNearHomeomorphismRel r₂ (r₁ '' A)) :
    MajorantNearHomeomorphismRel (r₂ ∘ r₁) A := by
  intro η hη hp
  obtain ⟨δ,hδ,hδp,hctrl⟩ := continuous_error_control r₁ hc₁ r₂ hc₂
    (fun x => η x / 2) (hη.div_const 2) (fun x => div_pos (hp x) (by norm_num))
  obtain ⟨e₁,he₁,hfix₁⟩ := h₁ δ hδ hδp
  obtain ⟨e₂,he₂,hfix₂⟩ := h₂ (fun y => η (e₁.symm y) / 2)
    ((hη.comp e₁.symm.continuous).div_const 2) (fun y => div_pos (hp _) (by norm_num))
  refine ⟨e₁.trans e₂,fun x => ?_,fun x hx => ?_⟩
  · have h1 := hctrl x (e₁ x) (he₁ x)
    have h2 := he₂ (e₁ x)
    simp only [Homeomorph.symm_apply_apply] at h2
    change dist (r₂ (r₁ x)) (e₂ (e₁ x)) < η x
    exact lt_of_le_of_lt (dist_triangle _ (r₂ (e₁ x)) _) (by linarith)
  · change e₂ (e₁ x) = r₂ (r₁ x)
    rw [hfix₁ x hx,hfix₂ _ ⟨x,hx,rfl⟩]
end Poincare4D.AnnularLayers
