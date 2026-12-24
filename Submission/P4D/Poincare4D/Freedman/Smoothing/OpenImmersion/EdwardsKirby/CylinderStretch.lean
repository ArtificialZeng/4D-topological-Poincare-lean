import Submission.P4D.Port436
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

noncomputable section

/-! The explicit piecewise-linear cylinder stretch from Edwards--Kirby §8.
Both the stretch and its inverse are constructed. The second inverse
translation in B is retained. No periodization or frontier estimate is assumed. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization.CylinderStretch
open Set Topology
open scoped ContinuousMap

def a0 : ℝ := -11 / 3
def a1 : ℝ := 13 / 3
def b1 : ℝ := 14 / 3

private def forward (t : ℝ) : ℝ :=
  if t ≤ a0 then t + 8 else if t ≤ b1 then (t + 112) / 25 else t

private def backward (s : ℝ) : ℝ :=
  if s ≤ a1 then s - 8 else if s ≤ b1 then 25 * s - 112 else s

private theorem backward_forward (t : ℝ) : backward (forward t) = t := by
  by_cases h0 : t ≤ a0
  · have h1 : t + 8 ≤ a1 := by dsimp [a0, a1] at *; linarith
    simp only [forward, ite_eq_left h0, backward, ite_eq_left h1]
    ring
  · by_cases h1 : t ≤ b1
    · have hlo : ¬(t + 112) / 25 ≤ a1 := by dsimp [a0, a1] at *; linarith
      have hhi : (t + 112) / 25 ≤ b1 := by dsimp [b1] at *; linarith
      simp only [forward, ite_eq_right h0, ite_eq_left h1, backward, ite_eq_right hlo, ite_eq_left hhi]
      ring
    · have hlo : ¬t ≤ a1 := by dsimp [a1, b1] at *; linarith
      simp only [forward, ite_eq_right h0, ite_eq_right h1, backward, ite_eq_right hlo]

private theorem forward_backward (s : ℝ) : forward (backward s) = s := by
  by_cases h0 : s ≤ a1
  · have h1 : s - 8 ≤ a0 := by dsimp [a0, a1] at *; linarith
    simp only [backward, ite_eq_left h0, forward, ite_eq_left h1]
    ring
  · by_cases h1 : s ≤ b1
    · have hlo : ¬25 * s - 112 ≤ a0 := by dsimp [a0, a1] at *; linarith
      have hhi : 25 * s - 112 ≤ b1 := by dsimp [b1] at *; linarith
      simp only [backward, ite_eq_right h0, ite_eq_left h1, forward, ite_eq_right hlo, ite_eq_left hhi]
      ring
    · have hlo : ¬s ≤ a0 := by dsimp [a0, a1, b1] at *; linarith
      simp only [backward, ite_eq_right h0, ite_eq_right h1, forward, ite_eq_right hlo]

private theorem continuous_forward : Continuous forward := by
  have hm : Continuous (fun t : ℝ => if t ≤ b1 then (t + 112) / 25 else t) :=
    Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const (by
      intro t ht
      dsimp [b1] at ht
      linarith)
  exact Continuous.if_le (by fun_prop) hm continuous_id continuous_const (by
    intro t ht
    change t + 8 = if t ≤ b1 then (t + 112) / 25 else t
    have hb : t ≤ b1 := by dsimp [a0, b1] at *; linarith
    rw [ite_eq_left hb]
    dsimp [a0] at ht
    linarith)

private theorem continuous_backward : Continuous backward := by
  have hm : Continuous (fun s : ℝ => if s ≤ b1 then 25 * s - 112 else s) :=
    Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const (by
      intro s hs
      dsimp [b1] at hs
      linarith)
  exact Continuous.if_le (by fun_prop) hm continuous_id continuous_const (by
    intro s hs
    change s - 8 = if s ≤ b1 then 25 * s - 112 else s
    have hb : s ≤ b1 := by dsimp [a1, b1] at *; linarith
    rw [ite_eq_left hb]
    dsimp [a1] at hs
    linarith)

/-- The actual PL homeomorphism, with slopes 1, 1/25, and 1. -/
def omega0 : ℝ ≃ₜ ℝ where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward
  continuous_toFun := continuous_forward
  continuous_invFun := continuous_backward

theorem omega0_low {t : ℝ} (ht : t ≤ a0) : omega0 t = t + 8 := by
  exact ite_eq_left ht

theorem omega0_middle {t : ℝ} (h0 : a0 ≤ t) (h1 : t ≤ b1) :
    omega0 t = (t + 112) / 25 := by
  change forward t = _
  by_cases ht : t ≤ a0
  · rw [forward, ite_eq_left ht]
    dsimp [a0] at *
    linarith
  · simp only [forward, ite_eq_right ht, ite_eq_left h1]

theorem omega0_high {t : ℝ} (ht : b1 ≤ t) : omega0 t = t := by
  have h0 : ¬t ≤ a0 := by dsimp [a0, b1] at *; linarith
  change forward t = t
  rw [forward, ite_eq_right h0]
  split_ifs with h1
  · dsimp [b1] at *
    linarith
  · rfl

theorem inverse_low {s : ℝ} (hs : s ≤ a1) : omega0.symm s = s - 8 := by
  exact ite_eq_left hs

theorem inverse_middle {s : ℝ} (h0 : a1 ≤ s) (h1 : s ≤ b1) :
    omega0.symm s = 25 * s - 112 := by
  change backward s = _
  by_cases hs : s ≤ a1
  · rw [backward, ite_eq_left hs]
    dsimp [a1] at *
    linarith
  · simp only [backward, ite_eq_right hs, ite_eq_left h1]

theorem inverse_high {s : ℝ} (hs : b1 ≤ s) : omega0.symm s = s := by
  have h0 : ¬s ≤ a1 := by dsimp [a1, b1] at *; linarith
  change backward s = s
  rw [backward, ite_eq_right h0]
  split_ifs with h1
  · dsimp [b1] at *
    linarith
  · rfl

private theorem forward_mem (t : Icc (-4 : ℝ) 5) : omega0 t ∈ Icc (-4 : ℝ) 5 := by
  change forward t ∈ _
  rcases t.property with ⟨ht0, ht1⟩
  unfold forward
  split_ifs <;> constructor <;> dsimp [a0, b1] at * <;> linarith

/-- The actual compact-cylinder self-map used as w in conjugation. -/
def w : C(Icc (-4 : ℝ) 5, Icc (-4 : ℝ) 5) :=
  ⟨fun t => ⟨omega0 t, forward_mem t⟩,
    (omega0.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem w_value (t : Icc (-4 : ℝ) 5) : (w t : ℝ) = omega0 t := rfl

theorem injective_w : Function.Injective w := by
  intro t s h
  apply Subtype.ext
  exact omega0.injective (congrArg Subtype.val h)

theorem w_lower : w ⟨-4, by norm_num⟩ = ⟨4, by norm_num⟩ := by
  apply Subtype.ext
  exact (omega0_low (by norm_num [a0] : (-4 : ℝ) ≤ a0)).trans (by norm_num)

theorem w_upper : w ⟨5, by norm_num⟩ = ⟨5, by norm_num⟩ := by
  apply Subtype.ext
  exact omega0_high (by norm_num [b1] : b1 ≤ (5 : ℝ))

theorem w_fixed (t : Icc (-4 : ℝ) 5) (ht : b1 ≤ (t : ℝ)) : w t = t :=
  Subtype.ext (omega0_high ht)

/-- Translation by -8 in the original cylinder height. -/
def lambda0 : ℝ ≃ₜ ℝ where
  toFun t := t - 8
  invFun t := t + 8
  left_inv t := by dsimp; ring
  right_inv t := by dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- lambda omega^{-1} lambda^{-1}, in function-composition order. -/
def barOmega0 : ℝ ≃ₜ ℝ := (lambda0.symm.trans omega0.symm).trans lambda0

/-- barOmega lambda^{-1}; the second inverse translation is essential. -/
def B0 : ℝ ≃ₜ ℝ := lambda0.symm.trans barOmega0

@[simp] theorem barOmega0_value (t : ℝ) : barOmega0 t = omega0.symm (t + 8) - 8 := rfl

theorem B0_value (t : ℝ) : B0 t = omega0.symm (t + 16) - 8 := by
  change omega0.symm ((t + 8) + 8) - 8 = _
  have ht : (t + 8) + 8 = t + 16 := by ring
  rw [ht]

theorem barOmega0_low {t : ℝ} (ht : t ≤ -11 / 3) : barOmega0 t = lambda0 t := by
  have hs : t + 8 ≤ a1 := by dsimp [a1]; linarith
  rw [barOmega0_value, inverse_low hs]
  change (t + 8 - 8) - 8 = t - 8
  ring

theorem barOmega0_high {t : ℝ} (ht : -10 / 3 ≤ t) : barOmega0 t = t := by
  have hs : b1 ≤ t + 8 := by dsimp [b1]; linarith
  rw [barOmega0_value, inverse_high hs]
  ring

theorem B0_fixed {t : ℝ} (ht : t ≤ -35 / 3) : B0 t = t := by
  have hs : t + 16 ≤ a1 := by dsimp [a1]; linarith
  rw [B0_value, inverse_low hs]
  ring

variable {X : Type*} [TopologicalSpace X]

def omega : (ℝ × X) ≃ₜ (ℝ × X) := omega0.prodCongr (Homeomorph.refl X)
def lambda : (ℝ × X) ≃ₜ (ℝ × X) := lambda0.prodCongr (Homeomorph.refl X)
def barOmega : (ℝ × X) ≃ₜ (ℝ × X) := barOmega0.prodCongr (Homeomorph.refl X)
def B : (ℝ × X) ≃ₜ (ℝ × X) := B0.prodCongr (Homeomorph.refl X)

@[simp] theorem omega_apply (p : ℝ × X) : omega p = (omega0 p.1, p.2) := rfl
@[simp] theorem lambda_apply (p : ℝ × X) : lambda p = (p.1 - 8, p.2) := rfl
@[simp] theorem barOmega_apply (p : ℝ × X) : barOmega p = (barOmega0 p.1, p.2) := rfl
@[simp] theorem B_apply (p : ℝ × X) : B p = (B0 p.1, p.2) := rfl

/-- The same actual self-map on the full compact cylinder. -/
def cylinderW : C(Icc (-4 : ℝ) 5 × X, Icc (-4 : ℝ) 5 × X) :=
  ⟨fun p => (w p.1, p.2), (w.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem injective_cylinderW : Function.Injective (cylinderW (X := X)) := by
  intro p q h
  change (w p.1, p.2) = (w q.1, q.2) at h
  exact Prod.ext (injective_w (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem cylinderW_ambient (p : Icc (-4 : ℝ) 5 × X) :
    (((cylinderW p).1 : ℝ), (cylinderW p).2) = omega ((p.1 : ℝ), p.2) := rfl

theorem cylinderW_lower (x : X) :
    cylinderW (⟨-4, by norm_num⟩, x) = (⟨4, by norm_num⟩, x) :=
  Prod.ext w_lower rfl

theorem cylinderW_upper (x : X) :
    cylinderW (⟨5, by norm_num⟩, x) = (⟨5, by norm_num⟩, x) :=
  Prod.ext w_upper rfl

theorem cylinderW_fixed (p : Icc (-4 : ℝ) 5 × X) (ht : b1 ≤ (p.1 : ℝ)) :
    cylinderW p = p := Prod.ext (w_fixed p.1 ht) rfl

theorem barOmega_composition (p : ℝ × X) :
    barOmega p = lambda (omega.symm (lambda.symm p)) := rfl

theorem B_composition (p : ℝ × X) : B p = barOmega (lambda.symm p) := rfl

theorem barOmega_low (p : ℝ × X) (ht : p.1 ≤ -11 / 3) :
    barOmega p = lambda p := Prod.ext (barOmega0_low ht) rfl

theorem barOmega_high (p : ℝ × X) (ht : -10 / 3 ≤ p.1) :
    barOmega p = p := Prod.ext (barOmega0_high ht) rfl

theorem B_fixed (p : ℝ × X) (ht : p.1 ≤ -35 / 3) :
    B p = p := Prod.ext (B0_fixed ht) rfl

end EdwardsKirbyPeriodization.CylinderStretch
