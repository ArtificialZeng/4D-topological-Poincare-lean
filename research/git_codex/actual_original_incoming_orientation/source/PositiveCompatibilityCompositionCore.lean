import JunctionJunctionPositiveTarget
import PhysicalPositiveCompatibilityCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)

/-- Compose actual positive physical transitions through an actual middle chart.
The caller proves middle-chart coverage at every real overlap, never assuming a final atlas cover. -/
theorem positiveCompatOn_trans_of_intermediate
    {S₁ S₂ S₃ : Set Ambient} {X : Type*} (f : S₁ → X) (g : S₂ → X) (h : S₃ → X)
    (hO₁ : IsOpen {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g})
    (hO₂ : IsOpen {p | ∃ hp : p ∈ S₂, g ⟨p,hp⟩ ∈ range h})
    (h₁ : positiveCompatOn f g) (h₂ : positiveCompatOn g h)
    (hMiddle : ∀ (p : S₁) (r : S₃), f p=h r → ∃ q : S₂, f p=g q ∧ g q=h r) :
    positiveCompatOn f h := by
  obtain ⟨τ₁,hτ₁,he₁,hp₁⟩ := h₁
  obtain ⟨τ₂,hτ₂,he₂,hp₂⟩ := h₂
  apply positiveCompatOn_of_pointwise (τ₂ ∘ τ₁)
  intro p r hpq
  obtain ⟨q,hpq,hqr⟩ := hMiddle p r hpq
  have hB₁ : (p : Ambient) ∈ {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g} := ⟨p.2,q,hpq.symm⟩
  have hB₂ : (q : Ambient) ∈ {q | ∃ hq : q ∈ S₂, g ⟨q,hq⟩ ∈ range h} := ⟨q.2,r,hqr.symm⟩
  have heq := he₁ p q hpq
  have hC₁ := hτ₁.contDiffAt (hO₁.mem_nhds hB₁)
  have hC₂ : ContDiffAt ℝ ∞ τ₂ (τ₁ p) := by
    rw [← heq]
    exact hτ₂.contDiffAt (hO₂.mem_nhds hB₂)
  refine ⟨hC₂.comp _ hC₁,?_,?_⟩
  · change (r : Ambient)=τ₂ (τ₁ p)
    rw [← heq]
    exact he₂ q r hqr
  · apply physical_comp_det_positive
    · exact hC₁.differentiableAt (by simp)
    · exact hC₂.differentiableAt (by simp)
    · exact hp₁ p hB₁
    · rw [← heq]
      exact hp₂ q hB₂

/-- Restrict the SAME physical transition witnesses to smaller actual source sets. -/
theorem positiveCompatOn_mono {S₁ S₂ S₁' S₂' : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X}
    (h₁ : S₁' ⊆ S₁) (h₂ : S₂' ⊆ S₂) (h : positiveCompatOn f g) :
    positiveCompatOn (fun p : S₁' => f ⟨p,h₁ p.2⟩) (fun q : S₂' => g ⟨q,h₂ q.2⟩) := by
  obtain ⟨τ,hτ,he,hp⟩ := h
  have hSub : {p | ∃ hp : p ∈ S₁', f ⟨p,h₁ hp⟩ ∈ range (fun q : S₂' => g ⟨q,h₂ q.2⟩)} ⊆
      {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g} := by
    rintro p ⟨hs,q,hq⟩
    exact ⟨h₁ hs,⟨q,h₂ q.2⟩,hq⟩
  exact ⟨τ,hτ.mono hSub,fun p q hEq => he _ _ hEq,fun p hmem => hp p (hSub hmem)⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_trans_of_intermediate
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_mono
