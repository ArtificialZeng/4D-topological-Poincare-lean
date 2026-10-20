import ActualBoundaryPsiTorusChartPage
import ActualBoundaryPsiMoveIsotopy

/-!
# E2.5b: the first middle quadrant of the floor page and its torus cell, by Jordan–Schoenflies

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, step 2.

* `midQ = {re ≥ 0, im ≥ 0, |q| ≤ 2, |q - 1| ≥ 1/4}` is the first quadrant of the middle of the floor page; its boundary
  is five explicit pieces `mp1, …, mp5`: `[0, 3/4]`, the upper half of the collar circle about hole I, `[5/4, 2]`, the
  quarter of the circle `|q| = 2`, and `[2i, 0]`.
* `midT = {0 ≤ X ≤ 3/16, 1/2 ≤ Y ≤ 1, |w - i| ≥ 1/10}` is its torus cell (lift at the corner `i`), with boundary pieces
  `tp1, …, tp5`.
* `frontier_midQ`, `frontier_midT`: the frontiers are exactly the five pieces.
* `Pent.isLoop`: five pieces meeting cyclically only at their joints make a loop (library concatenation).
* **`exists_midChart`**: a homeomorphism `F : ℂ ≃ₜ ℂ` with `F '' midQ = midT` and `F (mp_k τ) = tp_k τ` for all five
  pieces, from the library relative Jordan–Schoenflies theorem. On the collar circle `tp2 = ` the collar chart
  (`collarIChart_mp2`), on `|q| = 2` it is the ring chart (`ringChart_mp4`), modulo the lattice.

Not claimed: the other quadrants, the band chart, the full chart, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology Filter
open Schoenflies

/-! ### Squared norms -/

theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_eq_iff_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) : ‖z‖ = r ↔ z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
  rw [← nsq, pow_left_inj₀ (norm_nonneg _) hr two_ne_zero]

/-! ### Circular arcs -/

/-- The circular arc `t ↦ c + r e^{i(α₀ + t(α₁ - α₀))}`. -/
def arcPt (c : ℂ) (r α₀ α₁ t : ℝ) : ℂ := c + (r : ℂ) * Complex.exp (((α₀ + t * (α₁ - α₀) : ℝ) : ℂ) * I)

theorem continuous_arcPt (c : ℂ) (r α₀ α₁ : ℝ) : Continuous (arcPt c r α₀ α₁) := by
  unfold arcPt; fun_prop

theorem arcPt_re (c : ℂ) (r α₀ α₁ t : ℝ) :
    (arcPt c r α₀ α₁ t).re = c.re + r * Real.cos (α₀ + t * (α₁ - α₀)) := by
  rw [arcPt, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem arcPt_im (c : ℂ) (r α₀ α₁ t : ℝ) :
    (arcPt c r α₀ α₁ t).im = c.im + r * Real.sin (α₀ + t * (α₁ - α₀)) := by
  rw [arcPt, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem arcPt_sq (c : ℂ) (r α₀ α₁ t : ℝ) :
    ((arcPt c r α₀ α₁ t).re - c.re) ^ 2 + ((arcPt c r α₀ α₁ t).im - c.im) ^ 2 = r ^ 2 := by
  rw [arcPt_re, arcPt_im]
  have := Real.sin_sq_add_cos_sq (α₀ + t * (α₁ - α₀))
  linear_combination r ^ 2 * this

theorem injOn_arcPt (c : ℂ) {r : ℝ} (hr : 0 < r) {α₀ α₁ : ℝ} (h01 : α₀ ≠ α₁) (h2 : |α₁ - α₀| < 2 * Real.pi) :
    InjOn (arcPt c r α₀ α₁) unitInterval := by
  intro s hs t ht hst
  have h2' : Complex.exp ((α₀ + s * (α₁ - α₀) : ℝ) * I) = Complex.exp ((α₀ + t * (α₁ - α₀) : ℝ) * I) := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact mul_left_cancel₀ hr' (add_left_cancel hst)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2'
  have hre : (α₀ + s * (α₁ - α₀)) = (α₀ + t * (α₁ - α₀)) + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hn0 : n = 0 := by
    have hst' : |(s - t) * (α₁ - α₀)| < 2 * Real.pi := by
      rw [abs_mul]
      have hsI : |s - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      calc |s - t| * |α₁ - α₀| ≤ 1 * |α₁ - α₀| := mul_le_mul_of_nonneg_right hsI (abs_nonneg _)
        _ < 2 * Real.pi := by linarith
    have heq : (s - t) * (α₁ - α₀) = n * (2 * Real.pi) := by linarith
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    have h3 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := heq ▸ hst'
    rw [abs_mul, abs_of_pos hp] at h3
    have hn1 : |(n : ℝ)| < 1 := (mul_lt_iff_lt_one_left hp).mp h3
    have : |n| < 1 := by exact_mod_cast hn1
    have := abs_lt.mp this
    omega
  rw [hn0] at hre
  push_cast at hre
  have hne : α₁ - α₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have : (s - t) * (α₁ - α₀) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hne

theorem mem_image_arcPt {c : ℂ} {r α₀ α₁ : ℝ} (h01 : α₀ ≠ α₁) {z : ℂ} (hz : ‖z - c‖ = r)
    (hγ : Complex.arg (z - c) ∈ Set.uIcc α₀ α₁) : z ∈ arcPt c r α₀ α₁ '' unitInterval := by
  have hne : α₁ - α₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  refine ⟨(Complex.arg (z - c) - α₀) / (α₁ - α₀), ?_, ?_⟩
  · rcases Set.mem_uIcc.mp hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : 0 < α₁ - α₀ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      exact ⟨div_nonneg (by linarith) hlt.le, by rw [div_le_one hlt]; linarith⟩
    · have hlt : α₁ - α₀ < 0 := lt_of_le_of_ne (by linarith) hne
      exact ⟨div_nonneg_of_nonpos (by linarith) hlt.le, by rw [div_le_one_of_neg hlt]; linarith⟩
  · unfold arcPt
    have : α₀ + (Complex.arg (z - c) - α₀) / (α₁ - α₀) * (α₁ - α₀) = Complex.arg (z - c) := by
      field_simp; ring
    rw [this, ← hz, Complex.norm_mul_exp_arg_mul_I]
    ring

theorem arcPt_zero (c : ℂ) (r α₀ α₁ : ℝ) : arcPt c r α₀ α₁ 0 = c + (r : ℂ) * Complex.exp ((α₀ : ℂ) * I) := by
  unfold arcPt; congr 3; push_cast; ring

theorem arcPt_one (c : ℂ) (r α₀ α₁ : ℝ) : arcPt c r α₀ α₁ 1 = c + (r : ℂ) * Complex.exp ((α₁ : ℂ) * I) := by
  unfold arcPt; congr 3; push_cast; ring

/-! ### A boundary point is not interior -/

theorem not_mem_interior_of_path {s : Set ℂ} {q : ℂ} (f : ℝ → ℂ) (hf : Continuous f) (h0 : f 0 = q)
    (hout : ∀ ε : ℝ, 0 < ε → ε < 1 → f ε ∉ s) : q ∉ interior s := by
  intro hq
  have h1 : interior s ∈ 𝓝 (f 0) := by rw [h0]; exact isOpen_interior.mem_nhds hq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds h1)
  set ε := min (δ / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hm : ε ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact hout ε hε0 hε1 (interior_subset (hball hm))

/-! ### Five pieces in cyclic order -/

/-- Five pieces in cyclic order: cyclically adjacent pieces meet only at their joint, the others not at all. -/
structure Pent (f₁ f₂ f₃ f₄ f₅ : ℝ → Plane) : Prop where
  c₁ : ContinuousOn f₁ unitInterval
  c₂ : ContinuousOn f₂ unitInterval
  c₃ : ContinuousOn f₃ unitInterval
  c₄ : ContinuousOn f₄ unitInterval
  c₅ : ContinuousOn f₅ unitInterval
  i₁ : InjOn f₁ unitInterval
  i₂ : InjOn f₂ unitInterval
  i₃ : InjOn f₃ unitInterval
  i₄ : InjOn f₄ unitInterval
  i₅ : InjOn f₅ unitInterval
  e₁₂ : f₁ 1 = f₂ 0
  e₂₃ : f₂ 1 = f₃ 0
  e₃₄ : f₃ 1 = f₄ 0
  e₄₅ : f₄ 1 = f₅ 0
  e₅₁ : f₅ 1 = f₁ 0
  m₁₂ : ∀ z ∈ f₁ '' unitInterval, z ∈ f₂ '' unitInterval → z = f₁ 1
  m₁₃ : ∀ z ∈ f₁ '' unitInterval, z ∉ f₃ '' unitInterval
  m₁₄ : ∀ z ∈ f₁ '' unitInterval, z ∉ f₄ '' unitInterval
  m₁₅ : ∀ z ∈ f₁ '' unitInterval, z ∈ f₅ '' unitInterval → z = f₁ 0
  m₂₃ : ∀ z ∈ f₂ '' unitInterval, z ∈ f₃ '' unitInterval → z = f₂ 1
  m₂₄ : ∀ z ∈ f₂ '' unitInterval, z ∉ f₄ '' unitInterval
  m₂₅ : ∀ z ∈ f₂ '' unitInterval, z ∉ f₅ '' unitInterval
  m₃₄ : ∀ z ∈ f₃ '' unitInterval, z ∈ f₄ '' unitInterval → z = f₃ 1
  m₃₅ : ∀ z ∈ f₃ '' unitInterval, z ∉ f₅ '' unitInterval
  m₄₅ : ∀ z ∈ f₄ '' unitInterval, z ∈ f₅ '' unitInterval → z = f₄ 1

/-- The loop through five pieces. -/
def chain5 (f₁ f₂ f₃ f₄ f₅ : ℝ → Plane) : ℝ → Plane :=
  concatenate (concatenate f₁ (concatenate f₂ (concatenate f₃ f₄))) f₅

theorem conc_lo {f g : ℝ → Plane} {τ : ℝ} (hτ : τ ∈ unitInterval) : concatenate f g (τ / 2) = f τ := by
  rw [concatenate_of_le (by linarith [hτ.2])]; congr 1; ring

theorem conc_hi {f g : ℝ → Plane} (hmid : f 1 = g 0) {τ : ℝ} (hτ : τ ∈ unitInterval) :
    concatenate f g ((τ + 1) / 2) = g τ := by
  rw [concatenate_upperHalf hmid ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]; congr 1; ring

namespace Pent

variable {f₁ f₂ f₃ f₄ f₅ : ℝ → Plane} (P : Pent f₁ f₂ f₃ f₄ f₅)
include P

theorem mid₂ : f₂ 1 = concatenate f₃ f₄ 0 := by rw [concatenate_zero]; exact P.e₂₃

theorem mid₁ : f₁ 1 = concatenate f₂ (concatenate f₃ f₄) 0 := by rw [concatenate_zero]; exact P.e₁₂

theorem mid₀ : concatenate f₁ (concatenate f₂ (concatenate f₃ f₄)) 1 = f₅ 0 := by
  rw [concatenate_one, concatenate_one, concatenate_one]; exact P.e₄₅

theorem image_chain5 : chain5 f₁ f₂ f₃ f₄ f₅ '' unitInterval =
    f₁ '' unitInterval ∪ (f₂ '' unitInterval ∪ (f₃ '' unitInterval ∪ f₄ '' unitInterval)) ∪ f₅ '' unitInterval := by
  unfold chain5
  rw [image_concatenate P.mid₀, image_concatenate P.mid₁, image_concatenate P.mid₂, image_concatenate P.e₃₄]

theorem isLoop : IsLoop (chain5 f₁ f₂ f₃ f₄ f₅) := by
  have cQ' := continuousOn_concatenate P.c₃ P.c₄ P.e₃₄
  have iQ' := injOn_concatenate P.i₃ P.i₄ P.e₃₄ P.m₃₄
  have imQ' := image_concatenate (f := f₃) (g := f₄) P.e₃₄
  have cQ := continuousOn_concatenate P.c₂ cQ' P.mid₂
  have iQ := injOn_concatenate P.i₂ iQ' P.mid₂ (by
    intro z hz hz'
    rw [imQ'] at hz'
    rcases hz' with h | h
    · rw [P.m₂₃ z hz h]
    · exact absurd h (P.m₂₄ z hz))
  have imQ := image_concatenate (f := f₂) (g := concatenate f₃ f₄) P.mid₂
  have cP := continuousOn_concatenate P.c₁ cQ P.mid₁
  have iP := injOn_concatenate P.i₁ iQ P.mid₁ (by
    intro z hz hz'
    rw [imQ, imQ'] at hz'
    rcases hz' with h | h | h
    · rw [P.m₁₂ z hz h]
    · exact absurd h (P.m₁₃ z hz)
    · exact absurd h (P.m₁₄ z hz))
  have imP := image_concatenate (f := f₁) (g := concatenate f₂ (concatenate f₃ f₄)) P.mid₁
  have hP0 : concatenate f₁ (concatenate f₂ (concatenate f₃ f₄)) 0 = f₁ 0 := concatenate_zero
  have hP1 : concatenate f₁ (concatenate f₂ (concatenate f₃ f₄)) 1 = f₄ 1 := by
    rw [concatenate_one, concatenate_one, concatenate_one]
  exact IsLoop.concatenate cP iP P.c₅ P.i₅ P.mid₀ (by rw [hP0]; exact P.e₅₁) (by
    intro z hz hz'
    rw [imP, imQ, imQ'] at hz
    rw [hP0, hP1]
    rcases hz with h | h | h | h
    · exact Or.inl (P.m₁₅ z h hz')
    · exact absurd hz' (P.m₂₅ z h)
    · exact absurd hz' (P.m₃₅ z h)
    · exact Or.inr (P.m₄₅ z h hz'))

omit P in
theorem at₁ {τ : ℝ} (hτ : τ ∈ unitInterval) : chain5 f₁ f₂ f₃ f₄ f₅ (τ / 4) = f₁ τ := by
  have h : τ / 4 = (τ / 2) / 2 := by ring
  unfold chain5
  rw [h, conc_lo ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, conc_lo hτ]

theorem at₂ {τ : ℝ} (hτ : τ ∈ unitInterval) : chain5 f₁ f₂ f₃ f₄ f₅ ((τ + 2) / 8) = f₂ τ := by
  have h : (τ + 2) / 8 = ((τ / 2 + 1) / 2) / 2 := by ring
  unfold chain5
  rw [h, conc_lo ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    conc_hi P.mid₁ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, conc_lo hτ]

theorem at₃ {τ : ℝ} (hτ : τ ∈ unitInterval) : chain5 f₁ f₂ f₃ f₄ f₅ ((τ + 6) / 16) = f₃ τ := by
  have h : (τ + 6) / 16 = (((τ / 2 + 1) / 2 + 1) / 2) / 2 := by ring
  unfold chain5
  rw [h, conc_lo ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    conc_hi P.mid₁ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    conc_hi P.mid₂ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, conc_lo hτ]

theorem at₄ {τ : ℝ} (hτ : τ ∈ unitInterval) : chain5 f₁ f₂ f₃ f₄ f₅ ((τ + 7) / 16) = f₄ τ := by
  have h : (τ + 7) / 16 = ((((τ + 1) / 2 + 1) / 2 + 1) / 2) / 2 := by ring
  unfold chain5
  rw [h, conc_lo ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    conc_hi P.mid₁ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    conc_hi P.mid₂ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, conc_hi P.e₃₄ hτ]

theorem at₅ {τ : ℝ} (hτ : τ ∈ unitInterval) : chain5 f₁ f₂ f₃ f₄ f₅ ((τ + 1) / 2) = f₅ τ := by
  unfold chain5
  rw [conc_hi P.mid₀ hτ]

end Pent

/-! ### Transport from `ℂ` to the Schoenflies plane -/

/-- A curve in `ℂ`, read in the Schoenflies plane. -/
def toP (f : ℝ → ℂ) : ℝ → Plane := fun t => PlanarOrient.rep (f t)

theorem image_toP {f : ℝ → ℂ} {S : Set ℂ} (h : f '' unitInterval = S) :
    toP f '' unitInterval = PlanarOrient.rep '' S := by
  rw [← h, Set.image_image]; rfl

theorem injOn_toP {f : ℝ → ℂ} (h : InjOn f unitInterval) : InjOn (toP f) unitInterval :=
  fun _ hs _ ht hst => h hs ht (PlanarOrient.rep.injective hst)

theorem continuousOn_toP {f : ℝ → ℂ} (h : Continuous f) : ContinuousOn (toP f) unitInterval :=
  (PlanarOrient.rep.continuous.comp h).continuousOn

theorem meet_rep {A B : Set ℂ} {p : ℂ} (h : ∀ q ∈ A, q ∈ B → q = p) :
    ∀ z ∈ PlanarOrient.rep '' A, z ∈ PlanarOrient.rep '' B → z = PlanarOrient.rep p := by
  rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have : b = a := PlanarOrient.rep.injective hab
  subst this
  rw [h b ha hb]

theorem disj_rep {A B : Set ℂ} (h : ∀ q ∈ A, q ∉ B) :
    ∀ z ∈ PlanarOrient.rep '' A, z ∉ PlanarOrient.rep '' B := by
  rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact h a ha (PlanarOrient.rep.injective hab ▸ hb)

/-! ### The middle quadrant of the page -/

/-- The first quadrant of the middle of the floor page. -/
def midQ : Set ℂ := {q | 0 ≤ q.re ∧ 0 ≤ q.im ∧ q.re ^ 2 + q.im ^ 2 ≤ 4 ∧ 1 / 16 ≤ (q.re - 1) ^ 2 + q.im ^ 2}

/-- Its open part. -/
def midQU : Set ℂ := {q | 0 < q.re ∧ 0 < q.im ∧ q.re ^ 2 + q.im ^ 2 < 4 ∧ 1 / 16 < (q.re - 1) ^ 2 + q.im ^ 2}

def MS1 : Set ℂ := {q | q.im = 0 ∧ 0 ≤ q.re ∧ q.re ≤ 3 / 4}
def MS2 : Set ℂ := {q | (q.re - 1) ^ 2 + q.im ^ 2 = 1 / 16 ∧ 0 ≤ q.im}
def MS3 : Set ℂ := {q | q.im = 0 ∧ 5 / 4 ≤ q.re ∧ q.re ≤ 2}
def MS4 : Set ℂ := {q | q.re ^ 2 + q.im ^ 2 = 4 ∧ 0 ≤ q.re ∧ 0 ≤ q.im}
def MS5 : Set ℂ := {q | q.re = 0 ∧ 0 ≤ q.im ∧ q.im ≤ 2}

/-- `[0, 3/4]`. -/
def mp1 (t : ℝ) : ℂ := ((3 / 4 * t : ℝ) : ℂ)
/-- The upper half of the collar circle `|q - 1| = 1/4`, from `3/4` to `5/4`. -/
def mp2 : ℝ → ℂ := arcPt 1 (1 / 4) Real.pi 0
/-- `[5/4, 2]`. -/
def mp3 (t : ℝ) : ℂ := ((5 / 4 + 3 / 4 * t : ℝ) : ℂ)
/-- The quarter of `|q| = 2`, from `2` to `2i`. -/
def mp4 : ℝ → ℂ := arcPt 0 2 0 (Real.pi / 2)
/-- `[2i, 0]`. -/
def mp5 (t : ℝ) : ℂ := ((2 - 2 * t : ℝ) : ℂ) * I

theorem isClosed_midQ : IsClosed midQ := by
  unfold midQ
  simp only [Set.ofPred_and]
  refine (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_const (by fun_prop))))

theorem isOpen_midQU : IsOpen midQU := by
  unfold midQU
  simp only [Set.ofPred_and]
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))))

theorem isCompact_midQ : IsCompact midQ := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_midQ ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := nsq q
  nlinarith [norm_nonneg q, hq.2.2.1]

theorem midQU_subset : midQU ⊆ midQ := fun _ hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩

theorem interior_midQ_subset : interior midQ ⊆ midQU := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := interior_subset hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    have h0 : q.re = 0 := le_antisymm (not_lt.mp h) h1
    refine not_mem_interior_of_path (fun ε => q - (ε : ℂ)) (by fun_prop) (by simp) (fun ε hε _ hm => ?_) hq
    have := hm.1; simp [h0] at this; linarith
  · by_contra h
    have h0 : q.im = 0 := le_antisymm (not_lt.mp h) h2
    refine not_mem_interior_of_path (fun ε => q - (ε : ℂ) * I) (by fun_prop) (by simp) (fun ε hε _ hm => ?_) hq
    have := hm.2.1; simp [h0] at this; linarith
  · by_contra h
    have h0 : q.re ^ 2 + q.im ^ 2 = 4 := le_antisymm h3 (not_lt.mp h)
    refine not_mem_interior_of_path (fun ε => ((1 + ε : ℝ) : ℂ) * q) (by fun_prop) (by simp)
      (fun ε hε _ hm => ?_) hq
    have := hm.2.2.1
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at this
    have e : ((1 + ε) * q.re) ^ 2 + ((1 + ε) * q.im) ^ 2 = (1 + ε) ^ 2 * 4 := by rw [← h0]; ring
    nlinarith
  · by_contra h
    have h0 : (q.re - 1) ^ 2 + q.im ^ 2 = 1 / 16 := le_antisymm (not_lt.mp h) h4
    refine not_mem_interior_of_path (fun ε => 1 + ((1 - ε : ℝ) : ℂ) * (q - 1)) (by fun_prop) (by simp)
      (fun ε hε hε1 hm => ?_) hq
    have := hm.2.2.2
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im] at this
    have e : (1 + (1 - ε) * (q.re - 1) - 1) ^ 2 + (0 + (1 - ε) * (q.im - 0)) ^ 2 = (1 - ε) ^ 2 * (1 / 16) := by
      rw [← h0]; ring
    nlinarith

theorem MS_subset_midQ : MS1 ∪ MS2 ∪ MS3 ∪ MS4 ∪ MS5 ⊆ midQ := by
  rintro _ ((((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
  · refine ⟨h2, h1.ge, ?_, ?_⟩ <;> rw [h1] <;> nlinarith
  · refine ⟨?_, h2, ?_, by linarith⟩ <;> nlinarith
  · refine ⟨by linarith, h1.ge, ?_, ?_⟩ <;> rw [h1] <;> nlinarith
  · refine ⟨h2, h3, h1.le, ?_⟩; nlinarith
  · refine ⟨h1.ge, h2, ?_, ?_⟩ <;> rw [h1] <;> nlinarith

theorem frontier_midQ : frontier midQ = MS1 ∪ MS2 ∪ MS3 ∪ MS4 ∪ MS5 := by
  rw [frontier, isClosed_midQ.closure_eq]
  ext q
  constructor
  · rintro ⟨hq, hni⟩
    obtain ⟨h1, h2, h3, h4⟩ := hq
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hc
    apply hni
    refine interior_maximal midQU_subset isOpen_midQU ⟨?_, ?_, ?_, ?_⟩
    · by_contra h
      have h0 : q.re = 0 := le_antisymm (not_lt.mp h) h1
      exact n5 ⟨h0, h2, by nlinarith⟩
    · by_contra h
      have h0 : q.im = 0 := le_antisymm (not_lt.mp h) h2
      rw [h0] at h3 h4
      by_cases hr : q.re ≤ 3 / 4
      · exact n1 ⟨h0, h1, hr⟩
      · have : 5 / 4 ≤ q.re := by nlinarith
        exact n3 ⟨h0, this, by nlinarith⟩
    · by_contra h
      exact n4 ⟨le_antisymm h3 (not_lt.mp h), h1, h2⟩
    · by_contra h
      exact n2 ⟨le_antisymm (not_lt.mp h) h4, h2⟩
  · intro hq
    refine ⟨MS_subset_midQ hq, fun hi => ?_⟩
    obtain ⟨u1, u2, u3, u4⟩ := interior_midQ_subset hi
    rcases hq with ((((⟨h1, -, -⟩ | ⟨h1, -⟩) | ⟨h1, -, -⟩) | ⟨h1, -, -⟩) | ⟨h1, -, -⟩)
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith

/-! ### The five pieces of the page quadrant -/

theorem image_mp1 : mp1 '' unitInterval = MS1 := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [mp1, MS1, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨q.re * (4 / 3), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [mp1, Complex.ofReal_re]; ring
    · simp [mp1, h1]

theorem image_mp3 : mp3 '' unitInterval = MS3 := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [mp3, MS3, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(q.re - 5 / 4) * (4 / 3), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [mp3, Complex.ofReal_re]; ring
    · simp [mp3, h1]

theorem image_mp5 : mp5 '' unitInterval = MS5 := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [mp5, MS5, Set.mem_ofPred_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
      Complex.I_im]
    exact ⟨by ring, by linarith [ht.2], by linarith [ht.1]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨1 - q.im / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp [mp5, h1]
    · simp only [mp5, Complex.im_ofReal_mul, Complex.I_im]; ring

theorem image_mp2 : mp2 '' unitInterval = MS2 := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have := arcPt_sq 1 (1 / 4) Real.pi 0 t
      simp only [Complex.one_re, Complex.one_im, sub_zero] at this
      unfold mp2; linarith
    · unfold mp2
      rw [arcPt_im, Complex.one_im, zero_add]
      apply mul_nonneg (by norm_num)
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  · rintro ⟨h1, h2⟩
    apply mem_image_arcPt (Real.pi_ne_zero)
    · rw [norm_eq_iff_sq (by norm_num)]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      linarith
    · rw [Set.uIcc_of_ge Real.pi_pos.le]
      exact ⟨Complex.arg_nonneg_iff.mpr (by simpa using h2), Complex.arg_le_pi _⟩

theorem image_mp4 : mp4 '' unitInterval = MS4 := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hc : 0 ≤ Real.cos (0 + t * (Real.pi / 2 - 0)) := by
      apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    have hs : 0 ≤ Real.sin (0 + t * (Real.pi / 2 - 0)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    refine ⟨?_, ?_, ?_⟩
    · have := arcPt_sq 0 2 0 (Real.pi / 2) t
      simp only [Complex.zero_re, Complex.zero_im, sub_zero] at this
      unfold mp4; linarith
    · unfold mp4; rw [arcPt_re, Complex.zero_re, zero_add]; positivity
    · unfold mp4; rw [arcPt_im, Complex.zero_im, zero_add]; positivity
  · rintro ⟨h1, h2, h3⟩
    apply mem_image_arcPt (by positivity : (0 : ℝ) ≠ Real.pi / 2).symm.symm
    · rw [sub_zero, norm_eq_iff_sq (by norm_num)]; linarith
    · rw [sub_zero, Set.uIcc_of_le (by positivity)]
      exact ⟨Complex.arg_nonneg_iff.mpr h3, Complex.arg_le_pi_div_two_iff.mpr (Or.inl h2)⟩


/-! ### Values of the page pieces -/

theorem mp1_re (t : ℝ) : (mp1 t).re = 3 / 4 * t := Complex.ofReal_re _
theorem mp1_im (t : ℝ) : (mp1 t).im = 0 := Complex.ofReal_im _
theorem mp3_re (t : ℝ) : (mp3 t).re = 5 / 4 + 3 / 4 * t := Complex.ofReal_re _
theorem mp3_im (t : ℝ) : (mp3 t).im = 0 := Complex.ofReal_im _
theorem mp5_re (t : ℝ) : (mp5 t).re = 0 := by rw [mp5, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
theorem mp5_im (t : ℝ) : (mp5 t).im = 2 - 2 * t := by rw [mp5, Complex.im_ofReal_mul, Complex.I_im, mul_one]
theorem mp2_re (t : ℝ) : (mp2 t).re = 1 + 1 / 4 * Real.cos (Real.pi + t * (0 - Real.pi)) := by
  rw [mp2, arcPt_re, Complex.one_re]
theorem mp2_im (t : ℝ) : (mp2 t).im = 1 / 4 * Real.sin (Real.pi + t * (0 - Real.pi)) := by
  rw [mp2, arcPt_im, Complex.one_im, zero_add]
theorem mp4_re (t : ℝ) : (mp4 t).re = 2 * Real.cos (0 + t * (Real.pi / 2 - 0)) := by
  rw [mp4, arcPt_re, Complex.zero_re, zero_add]
theorem mp4_im (t : ℝ) : (mp4 t).im = 2 * Real.sin (0 + t * (Real.pi / 2 - 0)) := by
  rw [mp4, arcPt_im, Complex.zero_im, zero_add]

theorem continuous_mp1 : Continuous mp1 := by unfold mp1; fun_prop
theorem continuous_mp2 : Continuous mp2 := continuous_arcPt _ _ _ _
theorem continuous_mp3 : Continuous mp3 := by unfold mp3; fun_prop
theorem continuous_mp4 : Continuous mp4 := continuous_arcPt _ _ _ _
theorem continuous_mp5 : Continuous mp5 := by unfold mp5; fun_prop

theorem injOn_mp1 : InjOn mp1 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.re h
  rw [mp1_re, mp1_re] at this; linarith
theorem injOn_mp3 : InjOn mp3 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.re h
  rw [mp3_re, mp3_re] at this; linarith
theorem injOn_mp5 : InjOn mp5 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.im h
  rw [mp5_im, mp5_im] at this; linarith
theorem injOn_mp2 : InjOn mp2 unitInterval :=
  injOn_arcPt 1 (by norm_num) Real.pi_ne_zero
    (by rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
theorem injOn_mp4 : InjOn mp4 unitInterval :=
  injOn_arcPt 0 (by norm_num) (by positivity : (0 : ℝ) < Real.pi / 2).ne
    (by rw [sub_zero, abs_of_pos (by positivity)]; linarith [Real.pi_pos])

theorem mp12 : mp1 1 = mp2 0 := by
  apply Complex.ext
  · rw [mp1_re, mp2_re]; norm_num [Real.cos_pi]
  · rw [mp1_im, mp2_im]; norm_num [Real.sin_pi]
theorem mp23 : mp2 1 = mp3 0 := by
  apply Complex.ext
  · rw [mp2_re, mp3_re]; norm_num
  · rw [mp2_im, mp3_im]; norm_num
theorem mp34 : mp3 1 = mp4 0 := by
  apply Complex.ext
  · rw [mp3_re, mp4_re]; norm_num
  · rw [mp3_im, mp4_im]; norm_num
theorem mp45 : mp4 1 = mp5 0 := by
  apply Complex.ext
  · rw [mp4_re, mp5_re]; norm_num
  · rw [mp4_im, mp5_im]; norm_num
theorem mp51 : mp5 1 = mp1 0 := by
  apply Complex.ext
  · rw [mp5_re, mp1_re]; norm_num
  · rw [mp5_im, mp1_im]; norm_num

/-! ### How the page pieces meet -/

theorem meetM12 : ∀ q ∈ MS1, q ∈ MS2 → q = mp1 1 := by
  rintro q ⟨h1, -, h3⟩ ⟨h4, -⟩
  rw [h1] at h4
  have hre : q.re = 3 / 4 := by
    have : (q.re - 3 / 4) * (q.re - 5 / 4) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h <;> linarith
  apply Complex.ext
  · rw [hre, mp1_re]; norm_num
  · rw [h1, mp1_im]
theorem disjM13 : ∀ q ∈ MS1, q ∉ MS3 := by
  rintro q ⟨-, -, h3⟩ ⟨-, h4, -⟩; linarith
theorem disjM14 : ∀ q ∈ MS1, q ∉ MS4 := by
  rintro q ⟨h1, h2, h3⟩ ⟨h4, -, -⟩; rw [h1] at h4; nlinarith
theorem meetM15 : ∀ q ∈ MS1, q ∈ MS5 → q = mp1 0 := by
  rintro q ⟨h1, -, -⟩ ⟨h2, -, -⟩
  apply Complex.ext
  · rw [h2, mp1_re]; norm_num
  · rw [h1, mp1_im]
theorem meetM23 : ∀ q ∈ MS2, q ∈ MS3 → q = mp2 1 := by
  rintro q ⟨h1, -⟩ ⟨h2, h3, -⟩
  rw [h2] at h1
  have hre : q.re = 5 / 4 := by
    have : (q.re - 3 / 4) * (q.re - 5 / 4) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h <;> linarith
  apply Complex.ext
  · rw [hre, mp2_re]; norm_num
  · rw [h2, mp2_im]; norm_num
theorem disjM24 : ∀ q ∈ MS2, q ∉ MS4 := by
  rintro q ⟨h1, -⟩ ⟨h2, -, -⟩
  have hre : q.re = 79 / 32 := by linear_combination (h2 - h1) / 2
  rw [hre] at h2
  nlinarith [sq_nonneg q.im]
theorem disjM25 : ∀ q ∈ MS2, q ∉ MS5 := by
  rintro q ⟨h1, -⟩ ⟨h2, -, -⟩; rw [h2] at h1; nlinarith [sq_nonneg q.im]
theorem meetM34 : ∀ q ∈ MS3, q ∈ MS4 → q = mp3 1 := by
  rintro q ⟨h1, h2, -⟩ ⟨h3, -, -⟩
  rw [h1] at h3
  have hre : q.re = 2 := by
    have : (q.re - 2) * (q.re + 2) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h <;> linarith
  apply Complex.ext
  · rw [hre, mp3_re]; norm_num
  · rw [h1, mp3_im]
theorem disjM35 : ∀ q ∈ MS3, q ∉ MS5 := by
  rintro q ⟨-, h1, -⟩ ⟨h2, -, -⟩; linarith
theorem meetM45 : ∀ q ∈ MS4, q ∈ MS5 → q = mp4 1 := by
  rintro q ⟨h1, -, h3⟩ ⟨h2, -, -⟩
  rw [h2] at h1
  have him : q.im = 2 := by
    have : (q.im - 2) * (q.im + 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h <;> linarith
  apply Complex.ext
  · rw [h2, mp4_re]; norm_num
  · rw [him, mp4_im]; norm_num

theorem pentM : Pent (toP mp1) (toP mp2) (toP mp3) (toP mp4) (toP mp5) where
  c₁ := continuousOn_toP continuous_mp1
  c₂ := continuousOn_toP continuous_mp2
  c₃ := continuousOn_toP continuous_mp3
  c₄ := continuousOn_toP continuous_mp4
  c₅ := continuousOn_toP continuous_mp5
  i₁ := injOn_toP injOn_mp1
  i₂ := injOn_toP injOn_mp2
  i₃ := injOn_toP injOn_mp3
  i₄ := injOn_toP injOn_mp4
  i₅ := injOn_toP injOn_mp5
  e₁₂ := congrArg PlanarOrient.rep mp12
  e₂₃ := congrArg PlanarOrient.rep mp23
  e₃₄ := congrArg PlanarOrient.rep mp34
  e₄₅ := congrArg PlanarOrient.rep mp45
  e₅₁ := congrArg PlanarOrient.rep mp51
  m₁₂ := by rw [image_toP image_mp1, image_toP image_mp2]; exact meet_rep meetM12
  m₁₃ := by rw [image_toP image_mp1, image_toP image_mp3]; exact disj_rep disjM13
  m₁₄ := by rw [image_toP image_mp1, image_toP image_mp4]; exact disj_rep disjM14
  m₁₅ := by rw [image_toP image_mp1, image_toP image_mp5]; exact meet_rep meetM15
  m₂₃ := by rw [image_toP image_mp2, image_toP image_mp3]; exact meet_rep meetM23
  m₂₄ := by rw [image_toP image_mp2, image_toP image_mp4]; exact disj_rep disjM24
  m₂₅ := by rw [image_toP image_mp2, image_toP image_mp5]; exact disj_rep disjM25
  m₃₄ := by rw [image_toP image_mp3, image_toP image_mp4]; exact meet_rep meetM34
  m₃₅ := by rw [image_toP image_mp3, image_toP image_mp5]; exact disj_rep disjM35
  m₄₅ := by rw [image_toP image_mp4, image_toP image_mp5]; exact meet_rep meetM45

/-! ### The torus cell -/

/-- The torus cell of the first middle quadrant, lifted at the corner `i`. -/
def midT : Set ℂ :=
  {w | 0 ≤ w.re ∧ w.re ≤ 3 / 16 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 1 ∧ 1 / 100 ≤ w.re ^ 2 + (w.im - 1) ^ 2}

/-- Its open part. -/
def midTU : Set ℂ :=
  {w | 0 < w.re ∧ w.re < 3 / 16 ∧ 1 / 2 < w.im ∧ w.im < 1 ∧ 1 / 100 < w.re ^ 2 + (w.im - 1) ^ 2}

def TS1 : Set ℂ := {w | w.im = 1 / 2 ∧ 0 ≤ w.re ∧ w.re ≤ 3 / 16}
def TS2 : Set ℂ := {w | w.re = 3 / 16 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 1}
def TS3 : Set ℂ := {w | w.im = 1 ∧ 1 / 10 ≤ w.re ∧ w.re ≤ 3 / 16}
def TS4 : Set ℂ := {w | w.re ^ 2 + (w.im - 1) ^ 2 = 1 / 100 ∧ 0 ≤ w.re ∧ w.im ≤ 1}
def TS5 : Set ℂ := {w | w.re = 0 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 9 / 10}

/-- `Y = 1/2`, from `X = 0` to `X = 3/16` (on the grid line `c1`). -/
def tp1 (t : ℝ) : ℂ := ((3 / 16 * t : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I
/-- `X = 3/16`, from `Y = 1/2` to `Y = 1`: the image of the collar circle. -/
def tp2 (t : ℝ) : ℂ := ((3 / 16 : ℝ) : ℂ) + ((1 / 2 + t / 2 : ℝ) : ℂ) * I
/-- `Y = 1`, from `X = 3/16` to `X = 1/10` (on the grid line `a1`). -/
def tp3 (t : ℝ) : ℂ := ((3 / 16 - 7 / 80 * t : ℝ) : ℂ) + I
/-- The quarter of the corner circle `|w - i| = 1/10`, from `i + 1/10` to `9i/10`: the image of `|q| = 2`. -/
def tp4 : ℝ → ℂ := arcPt I (1 / 10) 0 (-(Real.pi / 2))
/-- `X = 0`, from `Y = 9/10` to `Y = 1/2` (on the grid line `a2`). -/
def tp5 (t : ℝ) : ℂ := ((9 / 10 - 2 / 5 * t : ℝ) : ℂ) * I

theorem tp1_re (t : ℝ) : (tp1 t).re = 3 / 16 * t := by
  rw [tp1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
theorem tp1_im (t : ℝ) : (tp1 t).im = 1 / 2 := by
  rw [tp1, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
theorem tp2_re (t : ℝ) : (tp2 t).re = 3 / 16 := by
  rw [tp2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
theorem tp2_im (t : ℝ) : (tp2 t).im = 1 / 2 + t / 2 := by
  rw [tp2, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
theorem tp3_re (t : ℝ) : (tp3 t).re = 3 / 16 - 7 / 80 * t := by
  rw [tp3, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
theorem tp3_im (t : ℝ) : (tp3 t).im = 1 := by
  rw [tp3, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
theorem tp5_re (t : ℝ) : (tp5 t).re = 0 := by rw [tp5, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
theorem tp5_im (t : ℝ) : (tp5 t).im = 9 / 10 - 2 / 5 * t := by
  rw [tp5, Complex.im_ofReal_mul, Complex.I_im, mul_one]
theorem tp4_re (t : ℝ) : (tp4 t).re = 1 / 10 * Real.cos (0 + t * (-(Real.pi / 2) - 0)) := by
  rw [tp4, arcPt_re, Complex.I_re, zero_add]
theorem tp4_im (t : ℝ) : (tp4 t).im = 1 + 1 / 10 * Real.sin (0 + t * (-(Real.pi / 2) - 0)) := by
  rw [tp4, arcPt_im, Complex.I_im]

theorem continuous_tp1 : Continuous tp1 := by unfold tp1; fun_prop
theorem continuous_tp2 : Continuous tp2 := by unfold tp2; fun_prop
theorem continuous_tp3 : Continuous tp3 := by unfold tp3; fun_prop
theorem continuous_tp4 : Continuous tp4 := continuous_arcPt _ _ _ _
theorem continuous_tp5 : Continuous tp5 := by unfold tp5; fun_prop

theorem injOn_tp1 : InjOn tp1 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.re h
  rw [tp1_re, tp1_re] at this; linarith
theorem injOn_tp2 : InjOn tp2 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.im h
  rw [tp2_im, tp2_im] at this; linarith
theorem injOn_tp3 : InjOn tp3 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.re h
  rw [tp3_re, tp3_re] at this; linarith
theorem injOn_tp5 : InjOn tp5 unitInterval := by
  intro s _ t _ h
  have := congrArg Complex.im h
  rw [tp5_im, tp5_im] at this; linarith
theorem injOn_tp4 : InjOn tp4 unitInterval :=
  injOn_arcPt I (by norm_num) (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).ne'
    (by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos])

theorem tp12 : tp1 1 = tp2 0 := by
  apply Complex.ext
  · rw [tp1_re, tp2_re]; norm_num
  · rw [tp1_im, tp2_im]; norm_num
theorem tp23 : tp2 1 = tp3 0 := by
  apply Complex.ext
  · rw [tp2_re, tp3_re]; norm_num
  · rw [tp2_im, tp3_im]; norm_num
theorem tp34 : tp3 1 = tp4 0 := by
  apply Complex.ext
  · rw [tp3_re, tp4_re]; norm_num
  · rw [tp3_im, tp4_im]; norm_num
theorem tp45 : tp4 1 = tp5 0 := by
  apply Complex.ext
  · rw [tp4_re, tp5_re]; norm_num
  · rw [tp4_im, tp5_im]; norm_num
theorem tp51 : tp5 1 = tp1 0 := by
  apply Complex.ext
  · rw [tp5_re, tp1_re]; norm_num
  · rw [tp5_im, tp1_im]; norm_num

theorem image_tp1 : tp1 '' unitInterval = TS1 := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨tp1_im t, by rw [tp1_re]; linarith [ht.1], by rw [tp1_re]; linarith [ht.2]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨w.re * (16 / 3), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · rw [tp1_re]; ring
    · rw [tp1_im, h1]
theorem image_tp2 : tp2 '' unitInterval = TS2 := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨tp2_re t, by rw [tp2_im]; linarith [ht.1], by rw [tp2_im]; linarith [ht.2]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨2 * w.im - 1, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · rw [tp2_re, h1]
    · rw [tp2_im]; ring
theorem image_tp3 : tp3 '' unitInterval = TS3 := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨tp3_im t, by rw [tp3_re]; linarith [ht.2], by rw [tp3_re]; linarith [ht.1]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(3 / 16 - w.re) * (80 / 7), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · rw [tp3_re]; ring
    · rw [tp3_im, h1]
theorem image_tp5 : tp5 '' unitInterval = TS5 := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨tp5_re t, by rw [tp5_im]; linarith [ht.2], by rw [tp5_im]; linarith [ht.1]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(9 / 10 - w.im) * (5 / 2), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · rw [tp5_re, h1]
    · rw [tp5_im]; ring
theorem image_tp4 : tp4 '' unitInterval = TS4 := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    have hs := arcPt_sq I (1 / 10) 0 (-(Real.pi / 2)) t
    simp only [Complex.I_re, Complex.I_im, sub_zero] at hs
    refine ⟨?_, ?_, ?_⟩
    · unfold tp4; linarith
    · rw [tp4_re]
      apply mul_nonneg (by norm_num)
      apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    · rw [tp4_im]
      have : 0 ≤ Real.sin (t * (Real.pi / 2)) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [ht.1, ht.2, Real.pi_pos]
      have he : (0 : ℝ) + t * (-(Real.pi / 2) - 0) = -(t * (Real.pi / 2)) := by ring
      rw [he, Real.sin_neg]; linarith
  · rintro ⟨h1, h2, h3⟩
    show w ∈ arcPt I (1 / 10) 0 (-(Real.pi / 2)) '' unitInterval
    apply mem_image_arcPt (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).ne'
    · rw [norm_eq_iff_sq (by norm_num)]
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
      linarith
    · rw [Set.uIcc_of_ge (by linarith [Real.pi_pos])]
      have hre : 0 ≤ (w - I).re := by simpa using h2
      refine ⟨Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hre), ?_⟩
      have him : (w - I).im ≤ 0 := by simp; linarith
      rcases lt_or_eq_of_le him with h | h
      · exact (Complex.arg_neg_iff.mpr h).le
      · exact (Complex.arg_eq_zero_iff.mpr ⟨hre, h⟩).le

theorem meetT12 : ∀ w ∈ TS1, w ∈ TS2 → w = tp1 1 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩
  apply Complex.ext
  · rw [h2, tp1_re]; norm_num
  · rw [h1, tp1_im]
theorem disjT13 : ∀ w ∈ TS1, w ∉ TS3 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; linarith
theorem disjT14 : ∀ w ∈ TS1, w ∉ TS4 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; rw [h1] at h2; nlinarith [sq_nonneg w.re]
theorem meetT15 : ∀ w ∈ TS1, w ∈ TS5 → w = tp1 0 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩
  apply Complex.ext
  · rw [h2, tp1_re]; norm_num
  · rw [h1, tp1_im]
theorem meetT23 : ∀ w ∈ TS2, w ∈ TS3 → w = tp2 1 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩
  apply Complex.ext
  · rw [h1, tp2_re]
  · rw [h2, tp2_im]; norm_num
theorem disjT24 : ∀ w ∈ TS2, w ∉ TS4 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; rw [h1] at h2; nlinarith [sq_nonneg (w.im - 1)]
theorem disjT25 : ∀ w ∈ TS2, w ∉ TS5 := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; linarith
theorem meetT34 : ∀ w ∈ TS3, w ∈ TS4 → w = tp3 1 := by
  rintro w ⟨h1, h2, -⟩ ⟨h3, -, -⟩
  rw [h1] at h3
  have hre : w.re = 1 / 10 := by
    have : (w.re - 1 / 10) * (w.re + 1 / 10) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h <;> linarith
  apply Complex.ext
  · rw [hre, tp3_re]; norm_num
  · rw [h1, tp3_im]
theorem disjT35 : ∀ w ∈ TS3, w ∉ TS5 := by
  rintro w ⟨-, h1, -⟩ ⟨h2, -, -⟩; linarith
theorem meetT45 : ∀ w ∈ TS4, w ∈ TS5 → w = tp4 1 := by
  rintro w ⟨h1, -, h3⟩ ⟨h2, -, -⟩
  rw [h2] at h1
  have him : w.im = 9 / 10 := by
    have : (w.im - 9 / 10) * (w.im - 11 / 10) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h <;> linarith
  apply Complex.ext
  · rw [h2, tp4_re]; norm_num
  · rw [him, tp4_im]; norm_num

theorem pentT : Pent (toP tp1) (toP tp2) (toP tp3) (toP tp4) (toP tp5) where
  c₁ := continuousOn_toP continuous_tp1
  c₂ := continuousOn_toP continuous_tp2
  c₃ := continuousOn_toP continuous_tp3
  c₄ := continuousOn_toP continuous_tp4
  c₅ := continuousOn_toP continuous_tp5
  i₁ := injOn_toP injOn_tp1
  i₂ := injOn_toP injOn_tp2
  i₃ := injOn_toP injOn_tp3
  i₄ := injOn_toP injOn_tp4
  i₅ := injOn_toP injOn_tp5
  e₁₂ := congrArg PlanarOrient.rep tp12
  e₂₃ := congrArg PlanarOrient.rep tp23
  e₃₄ := congrArg PlanarOrient.rep tp34
  e₄₅ := congrArg PlanarOrient.rep tp45
  e₅₁ := congrArg PlanarOrient.rep tp51
  m₁₂ := by rw [image_toP image_tp1, image_toP image_tp2]; exact meet_rep meetT12
  m₁₃ := by rw [image_toP image_tp1, image_toP image_tp3]; exact disj_rep disjT13
  m₁₄ := by rw [image_toP image_tp1, image_toP image_tp4]; exact disj_rep disjT14
  m₁₅ := by rw [image_toP image_tp1, image_toP image_tp5]; exact meet_rep meetT15
  m₂₃ := by rw [image_toP image_tp2, image_toP image_tp3]; exact meet_rep meetT23
  m₂₄ := by rw [image_toP image_tp2, image_toP image_tp4]; exact disj_rep disjT24
  m₂₅ := by rw [image_toP image_tp2, image_toP image_tp5]; exact disj_rep disjT25
  m₃₄ := by rw [image_toP image_tp3, image_toP image_tp4]; exact meet_rep meetT34
  m₃₅ := by rw [image_toP image_tp3, image_toP image_tp5]; exact disj_rep disjT35
  m₄₅ := by rw [image_toP image_tp4, image_toP image_tp5]; exact meet_rep meetT45

theorem isClosed_midT : IsClosed midT := by
  unfold midT
  simp only [Set.ofPred_and]
  refine (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (by fun_prop)))))

theorem isOpen_midTU : IsOpen midTU := by
  unfold midTU
  simp only [Set.ofPred_and]
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter (isOpen_lt continuous_const (by fun_prop)))))

theorem isCompact_midT : IsCompact midT := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_midT ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h1, h2, h3, h4, -⟩ := hw
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ 2 := by rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith

theorem midTU_subset : midTU ⊆ midT := fun _ hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.1.le, hw.2.2.2.2.le⟩

theorem interior_midT_subset : interior midT ⊆ midTU := by
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := interior_subset hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    have h0 : w.re = 0 := le_antisymm (not_lt.mp h) h1
    refine not_mem_interior_of_path (fun ε => w - (ε : ℂ)) (by fun_prop) (by simp) (fun ε hε _ hm => ?_) hw
    have := hm.1; simp [h0] at this; linarith
  · by_contra h
    have h0 : w.re = 3 / 16 := le_antisymm h2 (not_lt.mp h)
    refine not_mem_interior_of_path (fun ε => w + (ε : ℂ)) (by fun_prop) (by simp) (fun ε hε _ hm => ?_) hw
    have := hm.2.1; simp [h0] at this; linarith
  · by_contra h
    have h0 : w.im = 1 / 2 := le_antisymm (not_lt.mp h) h3
    refine not_mem_interior_of_path (fun ε => w - (ε : ℂ) * I) (by fun_prop) (by simp) (fun ε hε _ hm => ?_) hw
    have := hm.2.2.1; simp [h0] at this; linarith
  · by_contra h
    have h0 : w.im = 1 := le_antisymm h4 (not_lt.mp h)
    refine not_mem_interior_of_path (fun ε => w + (ε : ℂ) * I) (by fun_prop) (by simp) (fun ε hε _ hm => ?_) hw
    have := hm.2.2.2.1; simp [h0] at this; linarith
  · by_contra h
    have h0 : w.re ^ 2 + (w.im - 1) ^ 2 = 1 / 100 := le_antisymm (not_lt.mp h) h5
    refine not_mem_interior_of_path (fun ε => I + ((1 - ε : ℝ) : ℂ) * (w - I)) (by fun_prop) (by simp)
      (fun ε hε hε1 hm => ?_) hw
    have := hm.2.2.2.2
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im] at this
    have e : (0 + (1 - ε) * (w.re - 0)) ^ 2 + (1 + (1 - ε) * (w.im - 1) - 1) ^ 2 = (1 - ε) ^ 2 * (1 / 100) := by
      rw [← h0]; ring
    nlinarith

theorem TS_subset_midT : TS1 ∪ TS2 ∪ TS3 ∪ TS4 ∪ TS5 ⊆ midT := by
  rintro w ((((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
  · refine ⟨h2, h3, h1.ge, by rw [h1]; norm_num, ?_⟩; rw [h1]; nlinarith [sq_nonneg w.re]
  · refine ⟨by rw [h1]; norm_num, h1.le, h2, h3, ?_⟩; rw [h1]; nlinarith [sq_nonneg (w.im - 1)]
  · refine ⟨by linarith, h3, by rw [h1]; norm_num, h1.le, ?_⟩; rw [h1]; nlinarith
  · refine ⟨h2, ?_, ?_, h3, h1.ge⟩ <;> nlinarith [sq_nonneg w.re, sq_nonneg (w.im - 1)]
  · refine ⟨h1.ge, by rw [h1]; norm_num, h2, by linarith, ?_⟩; rw [h1]; nlinarith

theorem frontier_midT : frontier midT = TS1 ∪ TS2 ∪ TS3 ∪ TS4 ∪ TS5 := by
  rw [frontier, isClosed_midT.closure_eq]
  ext w
  constructor
  · rintro ⟨hw, hni⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hc
    apply hni
    refine interior_maximal midTU_subset isOpen_midTU ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_contra h
      have h0 : w.re = 0 := le_antisymm (not_lt.mp h) h1
      rw [h0] at h5
      exact n5 ⟨h0, h3, by nlinarith⟩
    · by_contra h
      exact n2 ⟨le_antisymm h2 (not_lt.mp h), h3, h4⟩
    · by_contra h
      exact n1 ⟨le_antisymm (not_lt.mp h) h3, h1, h2⟩
    · by_contra h
      have h0 : w.im = 1 := le_antisymm h4 (not_lt.mp h)
      rw [h0] at h5
      exact n3 ⟨h0, by nlinarith, h2⟩
    · by_contra h
      exact n4 ⟨le_antisymm (not_lt.mp h) h5, h1, h4⟩
  · intro hw
    refine ⟨TS_subset_midT hw, fun hi => ?_⟩
    obtain ⟨u1, u2, u3, u4, u5⟩ := interior_midT_subset hi
    rcases hw with ((((⟨h1, -, -⟩ | ⟨h1, -, -⟩) | ⟨h1, -, -⟩) | ⟨h1, -, -⟩) | ⟨h1, -, -⟩) <;> linarith

/-! ### The two loops and the Schoenflies extension -/

/-- The boundary loop of the page quadrant. -/
def loopM : ℝ → Plane := chain5 (toP mp1) (toP mp2) (toP mp3) (toP mp4) (toP mp5)

/-- The boundary loop of the torus cell. -/
def loopT : ℝ → Plane := chain5 (toP tp1) (toP tp2) (toP tp3) (toP tp4) (toP tp5)

theorem rep_image_frontier (s : Set ℂ) :
    PlanarOrient.rep '' frontier s = frontier (PlanarOrient.rep '' s) :=
  PlanarOrient.rep.toHomeomorph.image_frontier s

theorem rep_image_interior (s : Set ℂ) :
    PlanarOrient.rep '' interior s = interior (PlanarOrient.rep '' s) :=
  PlanarOrient.rep.toHomeomorph.image_interior s

theorem image_loopM : loopM '' unitInterval = frontier (PlanarOrient.rep '' midQ) := by
  rw [loopM, pentM.image_chain5, image_toP image_mp1, image_toP image_mp2, image_toP image_mp3,
    image_toP image_mp4, image_toP image_mp5, ← rep_image_frontier, frontier_midQ]
  simp only [Set.image_union, Set.union_assoc]

theorem image_loopT : loopT '' unitInterval = frontier (PlanarOrient.rep '' midT) := by
  rw [loopT, pentT.image_chain5, image_toP image_tp1, image_toP image_tp2, image_toP image_tp3,
    image_toP image_tp4, image_toP image_tp5, ← rep_image_frontier, frontier_midT]
  simp only [Set.image_union, Set.union_assoc]

theorem closure_inside_loopM : closure (inside (loopM '' unitInterval)) = PlanarOrient.rep '' midQ := by
  rw [image_loopM]
  refine DifferentialGeometry.Topology.PlanarJordan.closure_inside_frontier_eq_of_isCompact
    (isCompact_midQ.image PlanarOrient.rep.continuous) (by rw [← image_loopM]; exact ⟨loopM, pentM.isLoop, rfl⟩) ?_
  rw [← rep_image_interior]
  refine Set.Nonempty.image _ ⟨⟨1 / 2, 1 / 2⟩, interior_maximal midQU_subset isOpen_midQU ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem closure_inside_loopT : closure (inside (loopT '' unitInterval)) = PlanarOrient.rep '' midT := by
  rw [image_loopT]
  refine DifferentialGeometry.Topology.PlanarJordan.closure_inside_frontier_eq_of_isCompact
    (isCompact_midT.image PlanarOrient.rep.continuous) (by rw [← image_loopT]; exact ⟨loopT, pentT.isLoop, rfl⟩) ?_
  rw [← rep_image_interior]
  refine Set.Nonempty.image _ ⟨⟨1 / 10, 3 / 4⟩, interior_maximal midTU_subset isOpen_midTU ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **The middle quadrant chart.** A homeomorphism of `ℂ` carrying the page quadrant onto its torus cell, piece by
piece on the boundary, from the library relative Jordan–Schoenflies theorem. -/
theorem exists_midChart : ∃ F : ℂ ≃ₜ ℂ, F '' midQ = midT ∧
    (∀ τ ∈ unitInterval, F (mp1 τ) = tp1 τ) ∧ (∀ τ ∈ unitInterval, F (mp2 τ) = tp2 τ) ∧
    (∀ τ ∈ unitInterval, F (mp3 τ) = tp3 τ) ∧ (∀ τ ∈ unitInterval, F (mp4 τ) = tp4 τ) ∧
    (∀ τ ∈ unitInterval, F (mp5 τ) = tp5 τ) := by
  have hLM : IsLoop loopM := pentM.isLoop
  have hLT : IsLoop loopT := pentT.isLoop
  obtain ⟨e, he⟩ := exists_homeomorph_images_of_loops hLM hLT
  obtain ⟨G, hG⟩ := jordan_schoenflies_of_homeomorph (C := loopM '' unitInterval) (C' := loopT '' unitInterval)
    ⟨loopM, hLM, rfl⟩ ⟨loopT, hLT, rfl⟩ e
  have hval : ∀ t ∈ unitInterval, G (loopM t) = loopT t := fun t ht =>
    (hG ⟨loopM t, t, ht, rfl⟩).trans (he t ht)
  have hGC : G '' (loopM '' unitInterval) = loopT '' unitInterval := by
    ext z; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (hval t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨loopM t, ⟨t, ht, rfl⟩, hval t ht⟩
  have hGM : G '' (PlanarOrient.rep '' midQ) = PlanarOrient.rep '' midT := by
    rw [← closure_inside_loopM, ← closure_inside_loopT, G.image_closure, image_inside_homeo, hGC]
  let F : ℂ ≃ₜ ℂ := (PlanarOrient.rep.toHomeomorph.trans G).trans PlanarOrient.rep.toHomeomorph.symm
  have hF : ∀ q, F q = PlanarOrient.rep.symm (G (PlanarOrient.rep q)) := fun q => rfl
  have hpiece : ∀ (g h : ℝ → ℂ) (s τ : ℝ), s ∈ unitInterval → toP g τ = loopM s → loopT s = toP h τ →
      F (g τ) = h τ := by
    intro g h s τ hs h1 h2
    rw [hF]
    change PlanarOrient.rep.symm (G (toP g τ)) = h τ
    rw [h1, hval s hs, h2]
    exact PlanarOrient.rep.symm_apply_apply (h τ)
  refine ⟨F, ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hm : G (PlanarOrient.rep q) ∈ G '' (PlanarOrient.rep '' midQ) := ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [hGM] at hm
      obtain ⟨w', hw', hw'eq⟩ := hm
      rw [hF, ← hw'eq, LinearIsometryEquiv.symm_apply_apply]; exact hw'
    · intro hw
      have hm : PlanarOrient.rep w ∈ PlanarOrient.rep '' midT := ⟨w, hw, rfl⟩
      rw [← hGM] at hm
      obtain ⟨_, ⟨q, hq, rfl⟩, hqeq⟩ := hm
      exact ⟨q, hq, by rw [hF, hqeq, LinearIsometryEquiv.symm_apply_apply]⟩
  · exact hpiece mp1 tp1 (τ / 4) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (Pent.at₁ (f₂ := toP mp2) (f₃ := toP mp3) (f₄ := toP mp4) (f₅ := toP mp5) hτ).symm
      (Pent.at₁ (f₂ := toP tp2) (f₃ := toP tp3) (f₄ := toP tp4) (f₅ := toP tp5) hτ)
  · exact hpiece mp2 tp2 ((τ + 2) / 8) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (pentM.at₂ hτ).symm
      (pentT.at₂ hτ)
  · exact hpiece mp3 tp3 ((τ + 6) / 16) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (pentM.at₃ hτ).symm
      (pentT.at₃ hτ)
  · exact hpiece mp4 tp4 ((τ + 7) / 16) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (pentM.at₄ hτ).symm
      (pentT.at₄ hτ)
  · exact hpiece mp5 tp5 ((τ + 1) / 2) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (pentM.at₅ hτ).symm
      (pentT.at₅ hτ)

/-! ### The cell boundary agrees with the explicit charts -/

/-- On the collar circle the cell boundary is the collar chart. -/
theorem collarIChart_mp2 (τ : ℝ) : collarIChart (mp2 τ) = π (tp2 τ) := by
  have h : mp2 τ = 1 + ((1 / 4 : ℝ) : ℂ) * Complex.exp (((Real.pi + τ * (0 - Real.pi) : ℝ) : ℂ) * I) := rfl
  rw [h, collarIChart_polar _ (by norm_num : (0 : ℝ) < 1 / 4), collarX_edge]
  unfold π
  rw [tp2_re, tp2_im]
  refine Prod.ext rfl ?_
  have e : (1 / 2 + τ / 2 : ℝ) = -(Real.pi + τ * (0 - Real.pi)) / (2 * Real.pi) + 1 := by
    field_simp; ring
  change _ = (((1 / 2 + τ / 2 : ℝ)) : AddCircle (1 : ℝ))
  rw [e, AddCircle.coe_add_period]

/-- On `|q| = 2` the cell boundary is the ring chart. -/
theorem ringChart_mp4 (τ : ℝ) : ringChart (mp4 τ) = π (tp4 τ) := by
  have h4 : tp4 τ = ringLift (mp4 τ) + (((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * I) := by
    rw [tp4, mp4, arcPt, arcPt, ringLift]
    have hE : Complex.exp (((0 + τ * (-(Real.pi / 2) - 0) : ℝ) : ℂ) * I) =
        (Complex.exp (((0 + τ * (Real.pi / 2 - 0) : ℝ) : ℂ) * I))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hE]
    have hne : Complex.exp (((0 + τ * (Real.pi / 2 - 0) : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    push_cast
    ring
  rw [ringChart, h4, π_add_lat]

end Poincare4D.ActualBoundaryPsi.TorusCore
