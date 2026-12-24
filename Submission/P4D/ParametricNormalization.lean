import Submission.P4D.Port436
import Submission.P4D.SourceReparametrization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual base-slice normalization used in Lashof's cube induction.
The ambient base-path family is supplied by the one-parameter extension step;
it is not an assumed ambient extension of an arbitrary isolated embedding. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofParametricNormalization

variable {P T X Y : Type*} [TopologicalSpace P] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Remove the already extended base path from the original family. -/
def normalize (h : C((P × T) × Y,X)) (B : T → X ≃ₜ X)
    (hBi : Continuous (fun z : T × X => (B z.1).symm z.2)) :
    C((P × T) × Y,X) :=
  ⟨fun z => (B z.1.2).symm (h z),
    hBi.comp (continuous_fst.snd.prodMk h.continuous)⟩

/-- Fiber injectivity is preserved by the actual ambient inverse. -/
theorem normalize_injective (h : C((P × T) × Y,X)) (B : T → X ≃ₜ X)
    (hBi : Continuous (fun z : T × X => (B z.1).symm z.2))
    (hi : ∀ p, Injective (fun y => h (p,y))) (p : P × T) :
    Injective (fun y => normalize h B hBi (p,y)) :=
  (B p.2).symm.injective.comp (hi p)

/-- Every point of the base slice is the same original inclusion, not merely
the original parameter vertex. The source map can be an open inclusion. -/
theorem normalize_base (h : C((P × T) × Y,X)) (B : T → X ≃ₜ X)
    (hBi : Continuous (fun z : T × X => (B z.1).symm z.2))
    (p₀ : P) (j : Y → X)
    (hB : ∀ t y, B t (j y) = h ((p₀,t),y)) (t : T) (y : Y) :
    normalize h B hBi ((p₀,t),y) = j y := by
  change (B t).symm (h ((p₀,t),y)) = j y
  rw [← hB t y, Homeomorph.symm_apply_apply]

/-- Restore the same base path after extending the normalized family. -/
def restore (B : T → X ≃ₜ X) (A : P × T → X ≃ₜ X)
    (p : P × T) : X ≃ₜ X := (A p).trans (B p.2)

theorem continuous_restore (B : T → X ≃ₜ X) (A : P × T → X ≃ₜ X)
    (hB : Continuous (fun z : T × X => B z.1 z.2))
    (hA : Continuous (fun z : (P × T) × X => A z.1 z.2)) :
    Continuous (fun z : (P × T) × X => restore B A z.1 z.2) :=
  hB.comp (continuous_fst.snd.prodMk hA)

theorem continuous_restore_symm (B : T → X ≃ₜ X) (A : P × T → X ≃ₜ X)
    (hBi : Continuous (fun z : T × X => (B z.1).symm z.2))
    (hAi : Continuous (fun z : (P × T) × X => (A z.1).symm z.2)) :
    Continuous (fun z : (P × T) × X => (restore B A z.1).symm z.2) :=
  hAi.comp (continuous_fst.prodMk
    (hBi.comp (continuous_fst.snd.prodMk continuous_snd)))

/-- Genuine parameter-preserving total homeomorphism, with an actual
continuous inverse; no continuity of an unspecified homeomorphism topology. -/
def restoreTotal (B : T → X ≃ₜ X) (A : P × T → X ≃ₜ X)
    (hB : Continuous (fun z : T × X => B z.1 z.2))
    (hBi : Continuous (fun z : T × X => (B z.1).symm z.2))
    (hA : Continuous (fun z : (P × T) × X => A z.1 z.2))
    (hAi : Continuous (fun z : (P × T) × X => (A z.1).symm z.2)) :
    ((P × T) × X) ≃ₜ ((P × T) × X) :=
  CompactIsotopySource.familyTotalHomeomorph (restore B A)
    (continuous_restore B A hB hA) (continuous_restore_symm B A hBi hAi)

/-- Restoration agrees with the original family on exactly the source where
the normalized extension agrees. This is uniform in both parameters. -/
theorem restore_agrees (h : C((P × T) × Y,X)) (B : T → X ≃ₜ X)
    (hBi : Continuous (fun z : T × X => (B z.1).symm z.2))
    (A : P × T → X ≃ₜ X) (j : Y → X) (N : Set Y)
    (hA : ∀ p y, y ∈ N → A p (j y) = normalize h B hBi (p,y)) :
    ∀ p y, y ∈ N → restore B A p (j y) = h (p,y) := by
  intro p y hy
  change B p.2 (A p (j y)) = h (p,y)
  rw [hA p y hy]
  exact (B p.2).apply_symm_apply (h (p,y))

omit [TopologicalSpace P] [TopologicalSpace T] in
/-- The two common supports suffice, without moving either support. -/
theorem restore_fixed (B : T → X ≃ₜ X) (A : P × T → X ≃ₜ X)
    (K₀ K₁ : Set X)
    (hB : ∀ t x, x ∉ K₀ → B t x = x)
    (hA : ∀ p x, x ∉ K₁ → A p x = x) :
    ∀ p x, x ∉ K₀ ∪ K₁ → restore B A p x = x := by
  intro p x hx
  change B p.2 (A p x) = x
  rw [hA p x (fun h => hx (Or.inr h))]
  exact hB p.2 x (fun h => hx (Or.inl h))

omit [TopologicalSpace P] [TopologicalSpace T] in
theorem restore_base (B : T → X ≃ₜ X) (A : P × T → X ≃ₜ X)
    (p₀ : P) (t₀ : T) (hB : B t₀ = Homeomorph.refl X)
    (hA : A (p₀,t₀) = Homeomorph.refl X) :
    restore B A (p₀,t₀) = Homeomorph.refl X := by
  ext x
  simp [restore,hB,hA]

end LashofParametricNormalization
