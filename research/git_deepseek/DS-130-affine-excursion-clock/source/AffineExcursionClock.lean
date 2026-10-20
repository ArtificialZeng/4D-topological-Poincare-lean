import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical

/-! # The exact affine excursion clock

This module isolates the scalar clock used when a tube subarc `gamma` on
`[l,r]` is reparametrized as `gamma (l + (r - l) * t)` on `[0,1]`.  It supplies
the derivative of the reparametrized scalar function, its `C¹` regularity, the
endpoint and sign facts at `t = 0, 1`, and the exact image of the compact and
open unit intervals under the affine clock.

No chart, frame, manifold, or negative-set enumeration input is used here. -/

/-- The actual affine clock `t ↦ l + (r - l) * t` carrying `[0,1]` to `[l,r]`. -/
def excursionClock (l r t : ℝ) : ℝ :=
  l + (r - l) * t

/-- The same tube subarc `gamma (l + (r - l) * t)` after the exact clock
change.  For a scalar level function `phi` this is
`excursionReparam phi l r t = phi (l + (r - l) * t)`. -/
def excursionReparam (phi : ℝ → ℝ) (l r t : ℝ) : ℝ :=
  phi (l + (r - l) * t)

@[simp]
theorem excursionClock_zero (l r : ℝ) : excursionClock l r 0 = l := by
  simp [excursionClock]

@[simp]
theorem excursionClock_one (l r : ℝ) : excursionClock l r 1 = r := by
  simp [excursionClock]

theorem excursionClock_eq (l r t : ℝ) :
    excursionClock l r t = l + (r - l) * t := rfl

/-- The inverse of the affine clock, evaluated on the source interval. -/
theorem excursionClock_inv_apply {l r : ℝ} (hlr : l < r) (s : ℝ) :
    excursionClock l r ((s - l) / (r - l)) = s := by
  have hne : r - l ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlr)
  simp only [excursionClock]
  field_simp [hne]
  ring

/-- The inverse of the affine clock, evaluated on the unit interval. -/
theorem excursionClock_apply_inv {l r : ℝ} (hlr : l < r) (t : ℝ) :
    (excursionClock l r t - l) / (r - l) = t := by
  have hne : r - l ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlr)
  simp only [excursionClock]
  field_simp [hne]
  ring

/-- The affine clock maps the closed unit interval exactly ONTO `[l,r]`.  The
explicit inverse is `s ↦ (s - l) / (r - l)`. -/
theorem excursionClock_image_Icc {l r : ℝ} (hlr : l < r) :
    excursionClock l r '' Icc (0 : ℝ) 1 = Icc l r := by
  have hδ : 0 < r - l := sub_pos.mpr hlr
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · have h : 0 ≤ (r - l) * t := mul_nonneg (le_of_lt hδ) ht.1
      simp only [excursionClock]
      linarith
    · have h : (r - l) * t ≤ (r - l) * 1 :=
        mul_le_mul_of_nonneg_left ht.2 (le_of_lt hδ)
      simp only [excursionClock]
      linarith
  · rintro ⟨hls, hsr⟩
    refine ⟨(s - l) / (r - l), ⟨?_, ?_⟩, excursionClock_inv_apply hlr s⟩
    · exact div_nonneg (sub_nonneg.mpr hls) (le_of_lt hδ)
    · exact (div_le_one hδ).mpr (sub_le_sub_right hsr l)

/-- The affine clock maps the open unit interval exactly ONTO `(l,r)`.  The
explicit inverse is `s ↦ (s - l) / (r - l)`. -/
theorem excursionClock_image_Ioo {l r : ℝ} (hlr : l < r) :
    excursionClock l r '' Ioo (0 : ℝ) 1 = Ioo l r := by
  have hδ : 0 < r - l := sub_pos.mpr hlr
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · have h : 0 < (r - l) * t := mul_pos hδ ht.1
      simp only [excursionClock]
      linarith
    · have h : (r - l) * t < (r - l) * 1 :=
        mul_lt_mul_of_pos_left ht.2 hδ
      simp only [excursionClock]
      linarith
  · rintro ⟨hls, hsr⟩
    refine ⟨(s - l) / (r - l), ⟨?_, ?_⟩, excursionClock_inv_apply hlr s⟩
    · exact div_pos (sub_pos.mpr hls) hδ
    · exact (div_lt_one hδ).mpr (sub_lt_sub_right hsr l)

@[simp]
theorem excursionReparam_zero (phi : ℝ → ℝ) (l r : ℝ) :
    excursionReparam phi l r 0 = phi l := by
  simp [excursionReparam]

@[simp]
theorem excursionReparam_one (phi : ℝ → ℝ) (l r : ℝ) :
    excursionReparam phi l r 1 = phi r := by
  simp [excursionReparam]

theorem excursionReparam_eq_comp (phi : ℝ → ℝ) (l r : ℝ) :
    excursionReparam phi l r = phi ∘ excursionClock l r := rfl

/-- The reparametrized scalar function is genuinely `C¹` whenever `phi` is. -/
theorem contDiff_excursionReparam {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi)
    (l r : ℝ) : ContDiff ℝ 1 (excursionReparam phi l r) := by
  have hclock : ContDiff ℝ 1 (fun t : ℝ => l + (r - l) * t) := by
    have hmul : ContDiff ℝ 1 (fun t : ℝ => (r - l) * t) :=
      contDiff_const.mul contDiff_id
    exact contDiff_const.add hmul
  change ContDiff ℝ 1 (fun t : ℝ => phi (l + (r - l) * t))
  exact hphi.comp hclock

/-- **The mandatory exact derivative of the same-chart affine clock.**  For a
`C¹` scalar `phi` and arbitrary `l r t`,
`deriv (excursionReparam phi l r) t = (r - l) * deriv phi (l + (r - l) * t)`. -/
theorem deriv_excursionReparam_eq {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi)
    (l r t : ℝ) :
    deriv (excursionReparam phi l r) t =
      (r - l) * deriv phi (l + (r - l) * t) := by
  have hφ : HasDerivAt phi (deriv phi (l + (r - l) * t))
      (l + (r - l) * t) :=
    (hphi.differentiable_one _).hasDerivAt
  have hinner : HasDerivAt (fun u : ℝ => (r - l) * u) (r - l) t :=
    hasDerivAt_const_mul (r - l)
  have hclock : HasDerivAt (fun u : ℝ => l + (r - l) * u) (r - l) t :=
    hinner.const_add l
  have hcomp : HasDerivAt (phi ∘ fun u : ℝ => l + (r - l) * u)
      (deriv phi (l + (r - l) * t) * (r - l)) t :=
    HasDerivAt.comp t hφ hclock
  have hfun : excursionReparam phi l r =
      phi ∘ fun u : ℝ => l + (r - l) * u := rfl
  rw [hfun, hcomp.deriv, mul_comm]

/-- Exact derivative value at the left endpoint of the unit clock. -/
theorem deriv_excursionReparam_zero {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi)
    (l r : ℝ) :
    deriv (excursionReparam phi l r) 0 = (r - l) * deriv phi l := by
  rw [deriv_excursionReparam_eq hphi l r 0]
  have h0 : l + (r - l) * 0 = l := by ring
  rw [h0]

/-- Exact derivative value at the right endpoint of the unit clock. -/
theorem deriv_excursionReparam_one {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi)
    (l r : ℝ) :
    deriv (excursionReparam phi l r) 1 = (r - l) * deriv phi r := by
  rw [deriv_excursionReparam_eq hphi l r 1]
  have h1 : l + (r - l) * 1 = r := by ring
  rw [h1]

/-- Negative values throughout `(l,r)` become negative values throughout the
open unit clock interval. -/
theorem excursionReparam_lt_of_mem_Ioo {phi : ℝ → ℝ} {a l r : ℝ}
    (hlr : l < r) (hneg : ∀ s ∈ Ioo l r, phi s < a) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    excursionReparam phi l r t < a := by
  have hδ : 0 < r - l := sub_pos.mpr hlr
  have hsleft : l < l + (r - l) * t := by
    have h : 0 < (r - l) * t := mul_pos hδ ht.1
    linarith
  have hsright : l + (r - l) * t < r := by
    have h : (r - l) * t < (r - l) * 1 :=
      mul_lt_mul_of_pos_left ht.2 hδ
    linarith
  exact hneg (l + (r - l) * t) ⟨hsleft, hsright⟩

/-- The actual derivative after the clock change is strictly negative at
`t = 0` for a descending left endpoint. -/
theorem deriv_excursionReparam_zero_neg {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi)
    {l r : ℝ} (hlr : l < r) (hdl : deriv phi l < 0) :
    deriv (excursionReparam phi l r) 0 < 0 := by
  rw [deriv_excursionReparam_zero hphi l r]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hlr) hdl

/-- The actual derivative after the clock change is strictly positive at
`t = 1` for an ascending right endpoint. -/
theorem deriv_excursionReparam_one_pos {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi)
    {l r : ℝ} (hlr : l < r) (hdr : 0 < deriv phi r) :
    0 < deriv (excursionReparam phi l r) 1 := by
  rw [deriv_excursionReparam_one hphi l r]
  exact mul_pos (sub_pos.mpr hlr) hdr

/-- **The actual reparametrized `C¹` excursion function.**  If `l < r`, `phi`
takes the same value `a` at both ends of the tube parameter interval, is
strictly below `a` throughout `(l,r)`, and has the transverse signs
`deriv phi l < 0 < deriv phi r`, then the same-chart reparametrization is
`C¹`, has value `a` at both clock endpoints, lies strictly below `a` throughout
`(0,1)`, and has the same strict derivative signs at `t = 0, 1`. -/
theorem excursionReparam_negative_excursion {phi : ℝ → ℝ}
    (hphi : ContDiff ℝ 1 phi) {a l r : ℝ} (hlr : l < r)
    (hl : phi l = a) (hr : phi r = a)
    (hneg : ∀ s ∈ Ioo l r, phi s < a)
    (hdl : deriv phi l < 0) (hdr : 0 < deriv phi r) :
    ContDiff ℝ 1 (excursionReparam phi l r) ∧
    excursionReparam phi l r 0 = a ∧
    excursionReparam phi l r 1 = a ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, excursionReparam phi l r t < a) ∧
    deriv (excursionReparam phi l r) 0 < 0 ∧
    0 < deriv (excursionReparam phi l r) 1 := by
  refine ⟨contDiff_excursionReparam hphi l r, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [excursionReparam] using hl
  · simpa [excursionReparam] using hr
  · intro t ht
    exact excursionReparam_lt_of_mem_Ioo hlr hneg ht
  · exact deriv_excursionReparam_zero_neg hphi hlr hdl
  · exact deriv_excursionReparam_one_pos hphi hlr hdr

end
