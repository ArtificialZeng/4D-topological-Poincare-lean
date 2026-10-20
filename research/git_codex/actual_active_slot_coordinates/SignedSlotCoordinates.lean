import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.SignedSlotCoordinates

attribute [local instance] Classical.propDecidable

variable {A S : Type*}

/-- Slots not used by the chosen independent active coordinates. -/
abbrev Inactive (f : A → S) := {j : S // j ∉ Set.range f}

/-- Read each active slot and retain every unused original slot. -/
def read (f : A → S) (x : S → ℝ) : (A → ℝ) × (Inactive f → ℝ) :=
  (fun a => x (f a), fun j => x j.1)

/-- The genuine inverse writes the unique active value or the unchanged inactive value. -/
def write (f : A → S) (y : (A → ℝ) × (Inactive f → ℝ)) : S → ℝ :=
  fun j => if h : j ∈ Set.range f then y.1 (Classical.choose h) else y.2 ⟨j,h⟩

theorem write_active (f : A → S) (hf : Injective f)
    (y : (A → ℝ) × (Inactive f → ℝ)) (a : A) :
    write f y (f a) = y.1 a := by
  have h : f a ∈ Set.range f := ⟨a,rfl⟩
  simp only [write,dite_eq_left h]
  exact congrArg y.1 (hf (Classical.choose_spec h))

theorem write_inactive (f : A → S)
    (y : (A → ℝ) × (Inactive f → ℝ)) (j : Inactive f) :
    write f y j.1 = y.2 j := by
  simp only [write,dite_eq_right j.2]

theorem write_read (f : A → S) (x : S → ℝ) : write f (read f x) = x := by
  funext j
  dsimp only [write,read]
  split_ifs with h
  · exact congrArg x (Classical.choose_spec h)
  · rfl

theorem read_write (f : A → S) (hf : Injective f)
    (y : (A → ℝ) × (Inactive f → ℝ)) : read f (write f y) = y := by
  apply Prod.ext
  · funext a
    exact write_active f hf y a
  · funext j
    exact write_inactive f y j

/-- A global coordinate split, using the proved injectivity of actual slots. -/
def split (f : A → S) (hf : Injective f) :
    (S → ℝ) ≃ₜ ((A → ℝ) × (Inactive f → ℝ)) where
  toFun := read f
  invFun := write f
  left_inv := write_read f
  right_inv := read_write f hf
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi (fun a => continuous_apply (f a))
    · exact continuous_pi (fun j => continuous_apply j.1)
  continuous_invFun := by
    apply continuous_pi
    intro j
    by_cases h : j ∈ Set.range f
    · simpa only [write,dite_eq_left h,Function.comp_def] using
        (continuous_apply (Classical.choose h)).comp continuous_fst
    · simpa only [write,dite_eq_right h,Function.comp_def] using
        (continuous_apply (⟨j,h⟩ : Inactive f)).comp continuous_snd

/-- Independent signed translations on the active factor; inactive slots are fixed. -/
def signedTranslation {B : Type*} (sign offset : A → ℝ)
    (hsign : ∀ a, sign a * sign a = 1) :
    ((A → ℝ) × (B → ℝ)) ≃ₜ ((A → ℝ) × (B → ℝ)) where
  toFun y := (fun a => sign a * y.1 a + offset a, y.2)
  invFun y := (fun a => sign a * (y.1 a - offset a), y.2)
  left_inv y := by
    apply Prod.ext
    · funext a
      change sign a * (sign a * y.1 a + offset a - offset a) = y.1 a
      calc
        _ = (sign a * sign a) * y.1 a := by ring
        _ = y.1 a := by rw [hsign]; ring
    · rfl
  right_inv y := by
    apply Prod.ext
    · funext a
      change sign a * (sign a * (y.1 a - offset a)) + offset a = y.1 a
      calc
        _ = (sign a * sign a) * (y.1 a - offset a) + offset a := by ring
        _ = y.1 a := by rw [hsign]; ring
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi (fun a =>
        (continuous_const.mul ((continuous_apply a).comp continuous_fst)).add continuous_const)
    · exact continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_pi (fun a =>
        continuous_const.mul (((continuous_apply a).comp continuous_fst).sub continuous_const))
    · exact continuous_snd

/-- Explicit global signed affine coordinates, with a continuous explicit inverse. -/
def coordinates (f : A → S) (hf : Injective f) (sign offset : A → ℝ)
    (hsign : ∀ a, sign a * sign a = 1) :
    (S → ℝ) ≃ₜ ((A → ℝ) × (Inactive f → ℝ)) :=
  (split f hf).trans (signedTranslation sign offset hsign)

@[simp] theorem coordinates_active (f : A → S) (hf : Injective f)
    (sign offset : A → ℝ) (hsign : ∀ a, sign a * sign a = 1)
    (x : S → ℝ) (a : A) :
    (coordinates f hf sign offset hsign x).1 a = sign a * x (f a) + offset a := rfl

@[simp] theorem coordinates_inactive (f : A → S) (hf : Injective f)
    (sign offset : A → ℝ) (hsign : ∀ a, sign a * sign a = 1)
    (x : S → ℝ) (j : Inactive f) :
    (coordinates f hf sign offset hsign x).2 j = x j.1 := rfl

/-- The displayed homeomorphism is affine, not merely an unspecified homeomorphism. -/
theorem coordinates_affine (f : A → S) (hf : Injective f)
    (sign offset : A → ℝ) (hsign : ∀ a, sign a * sign a = 1)
    (u : ℝ) (x y : S → ℝ) :
    coordinates f hf sign offset hsign (u • x + (1-u) • y) =
      u • coordinates f hf sign offset hsign x +
        (1-u) • coordinates f hf sign offset hsign y := by
  apply Prod.ext
  · funext a
    change sign a * (u*x (f a)+(1-u)*y (f a)) + offset a =
      u*(sign a*x (f a)+offset a)+(1-u)*(sign a*y (f a)+offset a)
    ring
  · funext j
    rfl

end Poincare4D.SignedSlotCoordinates
