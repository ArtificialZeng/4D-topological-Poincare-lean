import IdealTheorem81ReductionR2Target
import MajorantTransport
import AnnularSaturation
import IdealAmbientCore
noncomputable section
set_option autoImplicit false
open Set
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
namespace Review
-- Exact fixed set on Annular, without changing the frozen target.
theorem fixed_set (x : Annular) :
    (x : Ambient) ∉ coreU ↔ 3 ≤ ‖(x : Ambient).2.2‖ := by
  have hx := x.property
  change (¬ ((-1 < (x : Ambient).2.1 ∧ (x : Ambient).2.1 < 2) ∧
    ‖(x : Ambient).2.2‖ < 3)) ↔ _
  constructor
  · intro h
    by_contra hn
    exact h ⟨⟨by linarith [hx.1], by linarith [hx.2.1]⟩, lt_of_not_ge hn⟩
  · intro h hc
    exact (not_lt_of_ge h) hc.2

theorem protected_fixed (x : Annular) (hx : chart x ∈ protectedCollar) :
    (x : Ambient) ∉ coreU := by
  apply (fixed_set x).2
  change (7 / 2 : ℝ) ≤ ‖(x : Ambient).2.2‖ at hx
  linarith

theorem relative_weaken {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {q : X → Y} {A B : Set X} (hq : MajorantNearHomeomorphismRel q A) (hBA : B ⊆ A) :
    MajorantNearHomeomorphismRel q B := by
  intro η hη hp
  obtain ⟨h, he, hf⟩ := hq η hη hp
  exact ⟨h, he, fun x hx => hf x (hBA hx)⟩

-- G4 needs neither local compactness nor properness.
theorem compose {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (f : X → Y) (g : Y → Z) (hf : Continuous f) (hg : Continuous g) (A : Set X)
    (h₁ : MajorantNearHomeomorphismRel f A)
    (h₂ : MajorantNearHomeomorphismRel g (f '' A)) :
    MajorantNearHomeomorphismRel (g ∘ f) A := by
  intro η hη hp
  obtain ⟨δ, hδ, hpδ, hc⟩ := continuous_error_control f hf g hg
    (fun x => η x / 2) (hη.div_const 2) (fun x => div_pos (hp x) (by norm_num))
  obtain ⟨e₁, he₁, hfix₁⟩ := h₁ δ hδ hpδ
  obtain ⟨e₂, he₂, hfix₂⟩ := h₂ (fun y => η (e₁.symm y) / 2)
    ((hη.comp e₁.symm.continuous).div_const 2) (fun y => div_pos (hp (e₁.symm y)) (by norm_num))
  refine ⟨e₁.trans e₂, fun x => ?_, fun x hx => ?_⟩
  · change dist (g (f x)) (e₂ (e₁ x)) < η x
    have hfirst := hc x (e₁ x) (he₁ x)
    have hsecond := he₂ (e₁ x)
    simp only [e₁.symm_apply_apply] at hsecond
    exact (dist_triangle _ (g (e₁ x)) _).trans_lt (by linarith)
  · change e₂ (e₁ x) = g (f x)
    rw [hfix₁ x hx]
    exact hfix₂ (f x) ⟨x, hx, rfl⟩
#print axioms Review.compose
end Review
