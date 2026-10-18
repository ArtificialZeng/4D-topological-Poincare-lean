import BoxShrink

/-!
# Tools for the unclasping moves: fibre shear and iterated box shrink

Freedman 1982, proof of Theorem 7.4 (p. 423): "An individual shrinking homeomorphism `h_i` will have support in
`T_i × R` and consist of a composition `h = T ∘ L`, a 'lift' followed by a 'twist'. The lift shears in the fourth
coordinate … The twist places each `T_{i+1}` in a fixed rod … and is tapered continuously … to the identity near
`∂T_i`." On the standard model `Ambient = S¹ × ℝ × ℂ` (`WhiteheadModel`) this file provides

* `fibreShear φ`: the shear of the fourth coordinate `y₃ = Im w` by a continuous function `φ` of the other three
  coordinates `(θ, y₁, y₂)` — Freedman's "lift"; explicit inverse (subtract `φ`), support `{φ ≠ 0}`;
* `boxShrinkIter k`: the `k`-fold iterate of the box shrink of `BoxShrink`, and the elementary fact that it carries
  every point of box norm `≤ r₀ < 1` into the inner half-box for `k` large (depending on `r₀` only): on
  `[1/2, 1]` the profile satisfies `1 − profile l r = (2 − l)(1 − r)`, so the distance to the boundary grows
  geometrically until the point enters the half-box, and the iterates never increase the box norm.

The circle shear ("twist") is `circleShear` of `WhiteheadModel`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### The fibre shear (Freedman's "lift") -/

/-- `(θ, y₁, w) ↦ (θ, y₁, w + i · φ (θ, y₁, Re w))`: translation of the fourth coordinate `y₃ = Im w` by a
continuous function of the other coordinates. -/
def fibreShear (φ : Real.Angle × ℝ × ℝ → ℝ) (hφ : Continuous φ) : Ambient ≃ₜ Ambient where
  toFun p := (p.1, p.2.1, p.2.2 + (φ (p.1, p.2.1, p.2.2.re) : ℂ) * Complex.I)
  invFun p := (p.1, p.2.1, p.2.2 - (φ (p.1, p.2.1, p.2.2.re) : ℂ) * Complex.I)
  left_inv p := by
    have hre : (p.2.2 + (φ (p.1, p.2.1, p.2.2.re) : ℂ) * Complex.I).re = p.2.2.re := by simp
    simp only [hre, add_sub_cancel_right]
  right_inv p := by
    have hre : (p.2.2 - (φ (p.1, p.2.1, p.2.2.re) : ℂ) * Complex.I).re = p.2.2.re := by simp
    simp only [hre, sub_add_cancel]
  continuous_toFun :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.add
      ((Complex.continuous_ofReal.comp (hφ.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (Complex.continuous_re.comp continuous_snd.snd))))).mul continuous_const)))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.sub
      ((Complex.continuous_ofReal.comp (hφ.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (Complex.continuous_re.comp continuous_snd.snd))))).mul continuous_const)))

variable (φ : Real.Angle × ℝ × ℝ → ℝ) (hφ : Continuous φ)

theorem fibreShear_apply (p : Ambient) :
    fibreShear φ hφ p = (p.1, p.2.1, p.2.2 + (φ (p.1, p.2.1, p.2.2.re) : ℂ) * Complex.I) := rfl

theorem fibreShear_fst (p : Ambient) : (fibreShear φ hφ p).1 = p.1 := rfl

theorem fibreShear_snd_fst (p : Ambient) : (fibreShear φ hφ p).2.1 = p.2.1 := rfl

theorem fibreShear_re (p : Ambient) : (fibreShear φ hφ p).2.2.re = p.2.2.re := by
  simp [fibreShear_apply]

theorem fibreShear_im (p : Ambient) : (fibreShear φ hφ p).2.2.im = p.2.2.im + φ (p.1, p.2.1, p.2.2.re) := by
  simp [fibreShear_apply]

/-- The shear is the identity where `φ` vanishes. -/
theorem fibreShear_apply_of_eq_zero {p : Ambient} (h : φ (p.1, p.2.1, p.2.2.re) = 0) : fibreShear φ hφ p = p := by
  rw [fibreShear_apply, h]
  simp

theorem norm_snd_fibreShear_le (p : Ambient) :
    ‖(fibreShear φ hφ p).2‖ ≤ ‖p.2‖ + |φ (p.1, p.2.1, p.2.2.re)| := by
  set c := φ (p.1, p.2.1, p.2.2.re)
  have h1 : ‖p.2.2 + (c : ℂ) * Complex.I‖ ≤ ‖p.2.2‖ + |c| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [fibreShear_apply]
  show ‖(p.2.1, p.2.2 + (c : ℂ) * Complex.I)‖ ≤ ‖(p.2.1, p.2.2)‖ + |c|
  simp only [Prod.norm_def]
  exact max_le (le_add_of_le_of_nonneg (le_max_left ‖p.2.1‖ ‖p.2.2‖) (abs_nonneg c))
    (h1.trans (add_le_add (le_max_right ‖p.2.1‖ ‖p.2.2‖) le_rfl))

/-- The shear preserves the solid torus of radius `r` where `‖p.2‖ + |φ| ≤ r`. -/
theorem fibreShear_mem_solidTorus {r : ℝ} {p : Ambient} (h : ‖p.2‖ + |φ (p.1, p.2.1, p.2.2.re)| ≤ r) :
    fibreShear φ hφ p ∈ solidTorus r :=
  (norm_snd_fibreShear_le φ hφ p).trans h

/-! ### Iterating the profile -/

section Profile

variable {l : ℝ}

theorem profile_nonneg (hl : 0 ≤ l) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ profile l r := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [profile_of_le_half h]; exact mul_nonneg hl hr
  · rcases le_or_gt r 1 with h2 | h2
    · rw [profile_of_mid h h2]; nlinarith
    · rw [profile_of_one_lt h2]; exact hr

/-- On `[1/2, 1]` the distance to the boundary of the box is multiplied by `2 - l`. -/
theorem one_sub_profile {r : ℝ} (h : 1 / 2 < r) (h1 : r ≤ 1) : 1 - profile l r = (2 - l) * (1 - r) := by
  rw [profile_of_mid h h1]; ring

theorem iterate_profile_nonneg (hl : 0 ≤ l) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ (profile l)^[k] r := by
  induction k with
  | zero => exact hr
  | succ k ih => rw [Function.iterate_succ_apply']; exact profile_nonneg hl ih

theorem iterate_profile_antitone (hl : 0 ≤ l) (hl1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r) {j k : ℕ} (hjk : j ≤ k) :
    (profile l)^[k] r ≤ (profile l)^[j] r := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact (profile_le_self hl1 (iterate_profile_nonneg hl hr _)).trans ih

theorem iterate_profile_le_one (hl : 0 ≤ l) (hl1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    (profile l)^[k] r ≤ 1 :=
  ((iterate_profile_antitone hl hl1 hr (Nat.zero_le k)).trans_eq rfl).trans hr1

/-- While the iterates stay above `1/2`, the distance to `1` grows geometrically. -/
theorem one_sub_iterate_profile (hl : 0 ≤ l) (hl1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ)
    (hk : ∀ j < k, 1 / 2 < (profile l)^[j] r) : 1 - (profile l)^[k] r = (2 - l) ^ k * (1 - r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', one_sub_profile (hk k (Nat.lt_succ_self k))
      (iterate_profile_le_one hl hl1 hr hr1 k), ih fun j hj => hk j (hj.trans (Nat.lt_succ_self k)), pow_succ]
    ring

/-- **Uniform entry into the half-box.** For `0 < l < 1` and `r₀ < 1` there is `k` such that `k` iterations of
the profile bring every `r ∈ [0, r₀]` to `≤ 1/2`. -/
theorem exists_iterate_profile_le_half (hl : 0 < l) (hl1 : l < 1) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ k : ℕ, ∀ r, 0 ≤ r → r ≤ r₀ → (profile l)^[k] r ≤ 1 / 2 := by
  have h2l : 1 < 2 - l := by linarith
  have hpos : 0 < 1 - r₀ := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (2 * (1 - r₀))) h2l
  refine ⟨k, fun r hr hrr₀ => ?_⟩
  have hr1 : r ≤ 1 := hrr₀.trans hr₀.le
  by_contra hcon
  -- some iterate `j ≤ k` is `≤ 1/2`, otherwise the distance to `1` would exceed `1/2` at step `k`
  by_cases hall : ∀ j < k, 1 / 2 < (profile l)^[j] r
  · have hk' : 1 / 2 < (profile l)^[k] r := lt_of_not_ge hcon
    have := one_sub_iterate_profile hl.le hl1.le hr hr1 k hall
    have hgrow : 1 / 2 < (2 - l) ^ k * (1 - r) := by
      have h1 : 1 / 2 < (2 - l) ^ k * (1 - r₀) := by
        rw [div_lt_iff₀ (by positivity)] at hk
        nlinarith
      exact h1.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    linarith
  · push Not at hall
    obtain ⟨j, hjk, hj⟩ := hall
    exact hcon ((iterate_profile_antitone hl.le hl1.le hr hjk.le).trans hj)

end Profile

/-! ### The iterated box shrink -/

section Box

variable (θ₀ : Real.Angle) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) {l : ℝ} (hl : 0 < l)
  (hl1 : l ≤ 1)

/-- The `k`-fold iterate of the box shrink. -/
def boxShrinkIter (k : ℕ) : Ambient ≃ₜ Ambient :=
  Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1)) k

include hR₁ hR₁π hR₂ hl hl1

theorem boxShrinkIter_zero : boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 0 = Homeomorph.refl Ambient := rfl

theorem boxShrinkIter_succ_apply (k : ℕ) (p : Ambient) :
    boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k + 1) p =
      boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p) := rfl

theorem boxNorm_boxShrinkIter (k : ℕ) (p : Ambient) :
    boxNorm θ₀ R₁ R₂ (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p) = (profile l)^[k] (boxNorm θ₀ R₁ R₂ p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [boxShrinkIter_succ_apply, boxNorm_boxShrink, ih, Function.iterate_succ_apply']

theorem boxShrinkIter_apply_of_one_le (k : ℕ) {p : Ambient} (h : 1 ≤ boxNorm θ₀ R₁ R₂ p) :
    boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [boxShrinkIter_succ_apply, ih, boxShrink_apply_of_one_le θ₀ hR₁ hR₁π hR₂ hl hl1 h]

/-- The iterated shrink is the identity outside the open geometric box. -/
theorem boxShrinkIter_apply_of_notMem_box (k : ℕ) {p : Ambient} (h : ¬ (‖p.1 - θ₀‖ < R₁ ∧ ‖p.2‖ < R₂)) :
    boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p = p := by
  apply boxShrinkIter_apply_of_one_le
  unfold boxNorm
  rcases not_and_or.1 h with h1 | h1
  · exact le_max_of_le_left ((one_le_div hR₁).2 (not_lt.1 h1))
  · exact le_max_of_le_right ((one_le_div hR₂).2 (not_lt.1 h1))

theorem norm_snd_boxShrinkIter_le (k : ℕ) (p : Ambient) :
    ‖(boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).2‖ ≤ ‖p.2‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [boxShrinkIter_succ_apply]; exact (norm_snd_boxShrink_le θ₀ hR₁ hR₁π hR₂ hl hl1 _).trans ih

theorem boxShrinkIter_mem_solidTorus (k : ℕ) {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p ∈ solidTorus r :=
  (norm_snd_boxShrinkIter_le θ₀ hR₁ hR₁π hR₂ hl hl1 k p).trans hp

omit hl1 in
/-- **Entering the half-box.** For `l < 1` and `r₀ < 1` some iterate of the box shrink carries every point of box
norm `≤ r₀` into the inner half-box `{boxNorm ≤ 1/2}`. -/
theorem exists_boxShrinkIter_le_half (hl1 : l < 1) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ k : ℕ, ∀ p : Ambient, boxNorm θ₀ R₁ R₂ p ≤ r₀ →
      boxNorm θ₀ R₁ R₂ (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1.le k p) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_iterate_profile_le_half hl hl1 hr₀
  exact ⟨k, fun p hp => by
    rw [boxNorm_boxShrinkIter]
    exact hk _ (boxNorm_nonneg θ₀ hR₁ p) hp⟩

end Box

end Poincare4D.BingShrinking.Whitehead

end
