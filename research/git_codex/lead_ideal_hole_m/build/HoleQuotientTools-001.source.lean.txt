import StarLikeChart
import Mathlib.Topology.Maps.Basic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

def surjectiveFactor {g : A → B} (hg : Function.Surjective g) (f : A → C) : B → C :=
  fun b => f (Function.surjInv hg b)

theorem surjectiveFactor_comp {g : A → B} (hg : Function.Surjective g) (f : A → C)
    (hker : ∀ a a', g a = g a' → f a = f a') : surjectiveFactor hg f ∘ g = f := by
  funext a
  exact hker _ a (Function.surjInv_eq hg (g a))

theorem continuous_surjectiveFactor {g : A → B} (hg : IsQuotientMap g) {f : A → C}
    (hf : Continuous f) (hker : ∀ a a', g a = g a' → f a = f a') :
    Continuous (surjectiveFactor hg.surjective f) := by
  rw [hg.continuous_iff,surjectiveFactor_comp hg.surjective f hker]
  exact hf

theorem injective_surjectiveFactor {g : A → B} (hg : Function.Surjective g) (f : A → C)
    (hker : ∀ a a', f a = f a' → g a = g a') : Function.Injective (surjectiveFactor hg f) := by
  intro b b' h
  have he := hker _ _ h
  simpa only [Function.surjInv_eq] using he

/-- Upper semicontinuity descends along a closed continuous surjection. -/
theorem upperSemicontinuous_surjectiveFactor {g : A → B} (hg : Function.Surjective g)
    (hclosed : IsClosedMap g) {q : A → ℝ} (hq : UpperSemicontinuous q)
    (hker : ∀ a a', g a = g a' → q a = q a') :
    UpperSemicontinuous (surjectiveFactor hg q) := by
  have he := surjectiveFactor_comp hg q hker
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  have hs : (surjectiveFactor hg q ⁻¹' Iio c)ᶜ = g '' (q ⁻¹' Ici c) := by
    ext b
    change (¬ surjectiveFactor hg q b < c) ↔ _
    rw [not_lt]
    constructor
    · intro hc
      exact ⟨Function.surjInv hg b,hc,Function.surjInv_eq hg b⟩
    · rintro ⟨a,ha,rfl⟩
      change c ≤ q a at ha
      have hea := congrFun he a
      change surjectiveFactor hg q (g a) = q a at hea
      rw [hea]
      exact ha
  apply isClosed_compl_iff.mp
  rw [hs]
  exact hclosed _ (hq.isClosed_preimage c)

end Poincare4D.IdealDesign.HoleParam
