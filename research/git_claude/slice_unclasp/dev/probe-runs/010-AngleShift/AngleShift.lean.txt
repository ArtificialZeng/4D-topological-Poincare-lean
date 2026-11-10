import AngleShiftTarget
import SliceUnclasp

/-!
# The angular reparametrization of the model (proof)

Proof of the frozen `angleShiftTarget`.

* `pi_gt`: `25/8 < π` from `sin (π/32) < π/32` and the closed form of `sin (π/32)`.
* `mem_levelTube_iff_of_far`: for `25/64 < ‖θ‖` the point `(θ, w)` lies in `levelTube (1/64)` exactly if `w` is
  within `1/64` of `±1/4` (the pieces of the loop other than the strands have `|t| ≤ 3/8`).
* The circle map: on the coordinate `v = (θ - π).toReal` it is `shiftL α`, a composite of two ramps, the identity for
  `|v| ≥ cE = π - 25/64`, increasing, with `shiftL α (-1/4) = α - π`. The clasp arc `‖θ‖ ≤ 25/64` is `|v| ≥ cE`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.SliceUnclasp

open Set Metric Topology Function Real
open Poincare4D.BingShrinking.Whitehead

/-! ### A lower bound for `π` -/

theorem pi_gt : (25 : ℝ) / 8 < π := by
  have h := Real.sin_lt (show (0 : ℝ) < π / 32 by positivity)
  rw [Real.sin_pi_div_thirty_two] at h
  have h1 : √2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : √(2 + √2) < 1.848 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have e : (1.848 : ℝ) ^ 2 = 3.415104 := by norm_num
    rw [e]
    linarith
  have h3 : √(2 + √(2 + √2)) < 1.9617 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have e : (1.9617 : ℝ) ^ 2 = 3.84826689 := by norm_num
    rw [e]
    linarith
  have h4 : (0.1957 : ℝ) < √(2 - √(2 + √(2 + √2))) := by
    rw [Real.lt_sqrt (by norm_num)]
    have e : (0.1957 : ℝ) ^ 2 = 0.03829849 := by norm_num
    rw [e]
    linarith
  linarith

/-! ### The level tube off the clasp arc -/

theorem mem_levelTube_iff_of_far {θ : Real.Angle} {w : ℂ} (h : 25 / 64 < ‖θ‖) :
    ((θ, w) : Real.Angle × ℂ) ∈ levelTube (1 / 64) ↔ ‖w - lq‖ ≤ 1 / 64 ∨ ‖w + lq‖ ≤ 1 / 64 := by
  constructor
  · intro hq
    simp only [levelTube, mem_iUnion] at hq
    obtain ⟨x, hx, hqx⟩ := hq
    have hd : dist ((θ, w) : Real.Angle × ℂ) x ≤ 1 / 64 := mem_closedBall.1 hqx
    have hfar : ∀ {t : ℝ} {w' : ℂ}, |t| ≤ 3 / 8 →
        dist ((θ, w) : Real.Angle × ℂ) (lpt t w') ≤ 1 / 64 → False := by
      intro t w' ht hd'
      have h1 : ‖θ - (t : Real.Angle)‖ ≤ 1 / 64 := (dist_lpt_le hd').1
      have h2 : ‖(t : Real.Angle)‖ = |t| := norm_angle_coe (ht.trans (by linarith [Real.two_le_pi]))
      have h3 : ‖θ‖ - ‖(t : Real.Angle)‖ ≤ ‖θ - (t : Real.Angle)‖ := norm_sub_norm_le _ _
      linarith
    simp only [levelLoop, lStrandR, lStrandL, lHookALeg, lHookABar, lHookBLeg, lHookBBar, lConn, mem_union,
      mem_image, or_assoc] at hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ |
      ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
    · exact Or.inl (dist_lpt_le hd).2
    · have h' := (dist_lpt_le hd).2
      rw [sub_neg_eq_add] at h'
      exact Or.inr h'
    · exact Or.inl (dist_lpt_le hd).2
    · have h' := (dist_lpt_le hd).2
      rw [sub_neg_eq_add] at h'
      exact Or.inr h'
    · exact (hfar (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩) hd).elim
    · exact (hfar (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩) hd).elim
    · exact (hfar (by rw [abs_of_pos (by norm_num)]; norm_num) hd).elim
    · exact (hfar (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) hd).elim
    · exact (hfar (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) hd).elim
    · exact (hfar (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) hd).elim
    · exact (hfar (by rw [abs_of_pos (by norm_num)]) hd).elim
    · exact (hfar (by rw [abs_of_pos (by norm_num)]) hd).elim
  · intro hw
    have hθ : 3 / 8 ≤ |θ.toReal| := by
      rw [← norm_angle_eq_abs_toReal]
      linarith
    have hmem : ∀ w' : ℂ, ‖w - w'‖ ≤ 1 / 64 → lpt θ.toReal w' ∈ levelLoop →
        ((θ, w) : Real.Angle × ℂ) ∈ levelTube (1 / 64) := by
      intro w' hw' hloop
      simp only [levelTube, mem_iUnion]
      refine ⟨_, hloop, mem_closedBall.2 ?_⟩
      rw [Prod.dist_eq]
      show max (dist θ ((θ.toReal : ℝ) : Real.Angle)) (dist w w') ≤ 1 / 64
      rw [Real.Angle.coe_toReal, dist_self, dist_eq_norm]
      exact max_le (by norm_num) hw'
    have hloop : ∀ w' : ℂ, lpt θ.toReal w' ∈ lStrandR w' ∨ lpt θ.toReal w' ∈ lStrandL w' := by
      intro w'
      rcases le_or_gt 0 θ.toReal with h0 | h0
      · rw [abs_of_nonneg h0] at hθ
        exact Or.inl ⟨θ.toReal, ⟨hθ, Real.Angle.toReal_le_pi θ⟩, rfl⟩
      · rw [abs_of_neg h0] at hθ
        exact Or.inr ⟨θ.toReal, ⟨(Real.Angle.neg_pi_lt_toReal θ).le, by linarith⟩, rfl⟩
    rcases hw with h1 | h1
    · refine hmem lq h1 ?_
      have h2 := hloop lq
      simp only [levelLoop, mem_union]
      tauto
    · refine hmem (-lq) (by rw [sub_neg_eq_add]; exact h1) ?_
      have h2 := hloop (-lq)
      simp only [levelLoop, mem_union]
      tauto

/-! ### Monotone ramps -/

theorem clamp01_mono' {u u' : ℝ} (h : u ≤ u') : clamp01 u ≤ clamp01 u' :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp01_sub_le {u u' : ℝ} (h : u ≤ u') : clamp01 u' - clamp01 u ≤ u' - u := by
  have h1 : clamp01 u' ≤ clamp01 u + (u' - u) := by
    unfold clamp01
    refine max_le ?_ ?_
    · have := le_max_left (0 : ℝ) (min 1 u)
      linarith
    · rcases le_total 1 u with h2 | h2
      · have e : min 1 u = 1 := min_eq_left h2
        have := le_max_right (0 : ℝ) (min 1 u)
        have := min_le_left (1 : ℝ) u'
        linarith
      · have e : min 1 u = u := min_eq_right h2
        have := le_max_right (0 : ℝ) (min 1 u)
        have := min_le_right (1 : ℝ) u'
        linarith
  linarith

theorem ramp_mono {a L c : ℝ} (hL : 0 < L) (hc : -L ≤ c) : Monotone (ramp a L c) := by
  intro x x' hxx
  have hq : (x - a) / L ≤ (x' - a) / L := div_le_div_of_nonneg_right (by linarith) hL.le
  have h1 := clamp01_mono' hq
  have h2 := clamp01_sub_le hq
  have h3 : (x' - a) / L - (x - a) / L = (x' - x) / L := by ring
  rw [h3] at h2
  have h4 : L * ((x' - x) / L) = x' - x := mul_div_cancel₀ _ hL.ne'
  unfold ramp
  rcases le_total 0 c with h0 | h0
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · have h5 : c * (clamp01 ((x' - a) / L) - clamp01 ((x - a) / L)) ≥ c * ((x' - x) / L) :=
      mul_le_mul_of_nonpos_left h2 h0
    have h6 : -L * ((x' - x) / L) ≤ c * ((x' - x) / L) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg (by linarith) hL.le)
    nlinarith

theorem rampInv_eq_ramp (a L c y : ℝ) : rampInv a L c y = ramp a (L + c) (-c) y := by
  unfold rampInv ramp
  ring

theorem rampInv_mono {a L c : ℝ} (hL : 0 < L) (hc : -L < c) : Monotone (rampInv a L c) := by
  have h : rampInv a L c = ramp a (L + c) (-c) := funext (rampInv_eq_ramp a L c)
  rw [h]
  exact ramp_mono (by linarith) (by linarith)

theorem continuous_ramp_x (a L c : ℝ) : Continuous (ramp a L c) :=
  (continuous_ramp (a := a) (L := L)).comp (continuous_const.prodMk continuous_id)

/-! ### The shift of the line -/

/-- The half-length of the arc off the clasp arc. -/
def cE : ℝ := π - 25 / 64

theorem cE_lt_pi : cE < π := by
  unfold cE
  linarith

theorem cE_pos : 0 < cE := by
  unfold cE
  linarith [three_lt_pi]

/-- The reparametrization on the coordinate `v = (θ - π).toReal`. -/
def shiftL (α v : ℝ) : ℝ :=
  ramp (α - π) (cE + 1 / 4) (-(α - π + 1 / 4)) (ramp (-cE) (cE - 1 / 4) (α - π + 1 / 4) v)

/-- Its inverse. -/
def shiftLInv (α y : ℝ) : ℝ :=
  rampInv (-cE) (cE - 1 / 4) (α - π + 1 / 4) (rampInv (α - π) (cE + 1 / 4) (-(α - π + 1 / 4)) y)

section

variable {α : ℝ} (h1 : 25 / 64 < α) (h2 : α < 2 * π - 25 / 64)

include h1 h2

theorem shift_params : 0 < cE - 1 / 4 ∧ -(cE - 1 / 4) < α - π + 1 / 4 ∧ 0 < cE + 1 / 4 ∧
    -(cE + 1 / 4) < -(α - π + 1 / 4) := by
  have hπ := three_lt_pi
  unfold cE
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem shiftLInv_shiftL (v : ℝ) : shiftLInv α (shiftL α v) = v := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  unfold shiftLInv shiftL
  rw [rampInv_ramp p3 p4, rampInv_ramp p1 p2]

theorem shiftL_shiftLInv (y : ℝ) : shiftL α (shiftLInv α y) = y := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  unfold shiftLInv shiftL
  rw [ramp_rampInv p1 p2, ramp_rampInv p3 p4]

theorem shiftL_of_le {v : ℝ} (hv : v ≤ -cE) : shiftL α v = v := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  unfold shiftL
  rw [ramp_of_le p1 hv, ramp_of_le p3 (by unfold cE at hv; linarith)]

theorem shiftL_of_ge {v : ℝ} (hv : cE ≤ v) : shiftL α v = v := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  unfold shiftL
  rw [ramp_of_ge p1 (by linarith), ramp_of_ge p3 (by linarith)]
  ring

theorem shiftL_base : shiftL α (-(1 / 4)) = α - π := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  unfold shiftL
  rw [ramp_of_ge p1 (by linarith), ramp_of_le p3 (by linarith)]
  ring

theorem shiftL_mono : Monotone (shiftL α) := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  exact (ramp_mono p3 p4.le).comp (ramp_mono p1 p2.le)

theorem shiftLInv_mono : Monotone (shiftLInv α) := by
  obtain ⟨p1, p2, p3, p4⟩ := shift_params h1 h2
  exact (rampInv_mono p1 p2).comp (rampInv_mono p3 p4)

theorem shiftLInv_of_le {y : ℝ} (hy : y ≤ -cE) : shiftLInv α y = y := by
  have h := shiftLInv_shiftL h1 h2 y
  rw [shiftL_of_le h1 h2 hy] at h
  exact h

theorem shiftLInv_of_ge {y : ℝ} (hy : cE ≤ y) : shiftLInv α y = y := by
  have h := shiftLInv_shiftL h1 h2 y
  rw [shiftL_of_ge h1 h2 hy] at h
  exact h

theorem abs_shiftL_le {v : ℝ} (hv : |v| ≤ cE) : |shiftL α v| ≤ cE := by
  rw [abs_le] at hv ⊢
  have ha := shiftL_mono h1 h2 hv.1
  have hb := shiftL_mono h1 h2 hv.2
  rw [shiftL_of_le h1 h2 le_rfl] at ha
  rw [shiftL_of_ge h1 h2 le_rfl] at hb
  exact ⟨ha, hb⟩

theorem abs_shiftLInv_le {y : ℝ} (hy : |y| ≤ cE) : |shiftLInv α y| ≤ cE := by
  rw [abs_le] at hy ⊢
  have ha := shiftLInv_mono h1 h2 hy.1
  have hb := shiftLInv_mono h1 h2 hy.2
  rw [shiftLInv_of_le h1 h2 le_rfl] at ha
  rw [shiftLInv_of_ge h1 h2 le_rfl] at hb
  exact ⟨ha, hb⟩

/-- Off the ends the shift keeps the open arc. -/
theorem abs_shiftL_lt {v : ℝ} (hv : |v| < cE) : |shiftL α v| < cE := by
  have hle := abs_shiftL_le h1 h2 hv.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have hinv := shiftLInv_shiftL h1 h2 v
  rcases (abs_eq cE_pos.le).1 heq with h | h
  · rw [h, shiftLInv_of_ge h1 h2 le_rfl] at hinv
    rw [← hinv, abs_of_nonneg cE_pos.le] at hv
    exact lt_irrefl _ hv
  · rw [h, shiftLInv_of_le h1 h2 le_rfl] at hinv
    rw [← hinv, abs_neg, abs_of_nonneg cE_pos.le] at hv
    exact lt_irrefl _ hv

theorem abs_shiftLInv_lt {y : ℝ} (hy : |y| < cE) : |shiftLInv α y| < cE := by
  have hle := abs_shiftLInv_le h1 h2 hy.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have hinv := shiftL_shiftLInv h1 h2 y
  rcases (abs_eq cE_pos.le).1 heq with h | h
  · rw [h, shiftL_of_ge h1 h2 le_rfl] at hinv
    rw [← hinv, abs_of_nonneg cE_pos.le] at hy
    exact lt_irrefl _ hy
  · rw [h, shiftL_of_le h1 h2 le_rfl] at hinv
    rw [← hinv, abs_neg, abs_of_nonneg cE_pos.le] at hy
    exact lt_irrefl _ hy

end

theorem continuous_shiftL (α : ℝ) : Continuous (shiftL α) :=
  (continuous_ramp_x _ _ _).comp (continuous_ramp_x _ _ _)

theorem continuous_shiftLInv (α : ℝ) : Continuous (shiftLInv α) := by
  have h : shiftLInv α = fun y => ramp (-cE) (cE - 1 / 4 + (α - π + 1 / 4)) (-(α - π + 1 / 4))
      (ramp (α - π) (cE + 1 / 4 + -(α - π + 1 / 4)) (- -(α - π + 1 / 4)) y) := by
    funext y
    unfold shiftLInv
    rw [rampInv_eq_ramp, rampInv_eq_ramp]
  rw [h]
  exact (continuous_ramp_x _ _ _).comp (continuous_ramp_x _ _ _)

/-! ### The coordinate `v = (θ - π).toReal` -/

/-- The coordinate centred at the antipode of `0`. -/
def vOf (θ : Real.Angle) : ℝ := (θ - (π : Real.Angle)).toReal

theorem vOf_mem (θ : Real.Angle) : -π < vOf θ ∧ vOf θ ≤ π :=
  ⟨Real.Angle.neg_pi_lt_toReal _, Real.Angle.toReal_le_pi _⟩

theorem coe_vOf (θ : Real.Angle) : (π : Real.Angle) + ((vOf θ : ℝ) : Real.Angle) = θ := by
  unfold vOf
  rw [Real.Angle.coe_toReal, add_sub_cancel]

theorem vOf_coe {v : ℝ} (h1 : -π < v) (h2 : v ≤ π) : vOf ((π : Real.Angle) + ((v : ℝ) : Real.Angle)) = v := by
  unfold vOf
  rw [add_sub_cancel_left, Real.Angle.toReal_coe_eq_self_iff]
  exact ⟨h1, h2⟩

/-- The distance of an angle from `0` in the coordinate `v`. -/
theorem norm_eq_sub_abs_vOf (θ : Real.Angle) : ‖θ‖ = π - |vOf θ| := by
  obtain ⟨h1, h2⟩ := vOf_mem θ
  have hπ := Real.pi_pos
  conv_lhs => rw [← coe_vOf θ]
  rcases le_total 0 (vOf θ) with h0 | h0
  · have e : (π : Real.Angle) + ((vOf θ : ℝ) : Real.Angle) = ((vOf θ - π : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub, sub_eq_add_neg, Real.Angle.neg_coe_pi, add_comm]
    rw [e, norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg h0,
      abs_of_nonpos (by linarith)]
    ring
  · have e : (π : Real.Angle) + ((vOf θ : ℝ) : Real.Angle) = ((vOf θ + π : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, add_comm]
    rw [e, norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos h0,
      abs_of_nonneg (by linarith)]
    ring

theorem vOf_locθ₀ : vOf locθ₀ = -(1 / 4) := by
  have hπ := three_lt_pi
  unfold vOf locθ₀
  rw [← Real.Angle.coe_sub, show π - 1 / 4 - π = -(1 / 4 : ℝ) by ring, Real.Angle.toReal_coe_eq_self_iff]
  constructor <;> linarith

/-! ### The reparametrization of the circle -/

/-- The reparametrization of the circle. -/
def angShift (α : ℝ) (θ : Real.Angle) : Real.Angle := (π : Real.Angle) + ((shiftL α (vOf θ) : ℝ) : Real.Angle)

/-- Its inverse. -/
def angShiftInv (α : ℝ) (θ : Real.Angle) : Real.Angle :=
  (π : Real.Angle) + ((shiftLInv α (vOf θ) : ℝ) : Real.Angle)

section

variable {α : ℝ} (h1 : 25 / 64 < α) (h2 : α < 2 * π - 25 / 64)

include h1 h2

theorem shiftL_range (θ : Real.Angle) : -π < shiftL α (vOf θ) ∧ shiftL α (vOf θ) ≤ π := by
  obtain ⟨ha, hb⟩ := vOf_mem θ
  have hc := cE_lt_pi
  rcases le_or_gt cE |vOf θ| with h | h
  · rcases le_abs.1 h with h' | h'
    · rw [shiftL_of_ge h1 h2 h']
      exact ⟨ha, hb⟩
    · rw [shiftL_of_le h1 h2 (by linarith)]
      exact ⟨ha, hb⟩
  · have h3 := abs_le.1 (abs_shiftL_le h1 h2 h.le)
    constructor <;> linarith [h3.1, h3.2]

theorem shiftLInv_range (θ : Real.Angle) : -π < shiftLInv α (vOf θ) ∧ shiftLInv α (vOf θ) ≤ π := by
  obtain ⟨ha, hb⟩ := vOf_mem θ
  have hc := cE_lt_pi
  rcases le_or_gt cE |vOf θ| with h | h
  · rcases le_abs.1 h with h' | h'
    · rw [shiftLInv_of_ge h1 h2 h']
      exact ⟨ha, hb⟩
    · rw [shiftLInv_of_le h1 h2 (by linarith)]
      exact ⟨ha, hb⟩
  · have h3 := abs_le.1 (abs_shiftLInv_le h1 h2 h.le)
    constructor <;> linarith [h3.1, h3.2]

theorem vOf_angShift (θ : Real.Angle) : vOf (angShift α θ) = shiftL α (vOf θ) := by
  obtain ⟨ha, hb⟩ := shiftL_range h1 h2 θ
  exact vOf_coe ha hb

theorem vOf_angShiftInv (θ : Real.Angle) : vOf (angShiftInv α θ) = shiftLInv α (vOf θ) := by
  obtain ⟨ha, hb⟩ := shiftLInv_range h1 h2 θ
  exact vOf_coe ha hb

theorem angShiftInv_angShift (θ : Real.Angle) : angShiftInv α (angShift α θ) = θ := by
  show (π : Real.Angle) + ((shiftLInv α (vOf (angShift α θ)) : ℝ) : Real.Angle) = θ
  rw [vOf_angShift h1 h2, shiftLInv_shiftL h1 h2, coe_vOf]

theorem angShift_angShiftInv (θ : Real.Angle) : angShift α (angShiftInv α θ) = θ := by
  show (π : Real.Angle) + ((shiftL α (vOf (angShiftInv α θ)) : ℝ) : Real.Angle) = θ
  rw [vOf_angShiftInv h1 h2, shiftL_shiftLInv h1 h2, coe_vOf]

/-- On the clasp arc the reparametrization is the identity. -/
theorem angShift_of_near {θ : Real.Angle} (h : ‖θ‖ ≤ 25 / 64) : angShift α θ = θ := by
  rw [norm_eq_sub_abs_vOf] at h
  have h' : cE ≤ |vOf θ| := by
    unfold cE
    linarith
  have e : shiftL α (vOf θ) = vOf θ := by
    rcases le_abs.1 h' with h3 | h3
    · exact shiftL_of_ge h1 h2 h3
    · exact shiftL_of_le h1 h2 (by linarith)
  show (π : Real.Angle) + ((shiftL α (vOf θ) : ℝ) : Real.Angle) = θ
  rw [e, coe_vOf]

theorem angShiftInv_of_near {θ : Real.Angle} (h : ‖θ‖ ≤ 25 / 64) : angShiftInv α θ = θ := by
  have h' := angShift_of_near h1 h2 h
  have h3 := angShiftInv_angShift h1 h2 θ
  rw [h'] at h3
  exact h3

/-- Off the clasp arc the reparametrization stays off the clasp arc. -/
theorem angShift_far {θ : Real.Angle} (h : 25 / 64 < ‖θ‖) : 25 / 64 < ‖angShift α θ‖ := by
  rw [norm_eq_sub_abs_vOf] at h ⊢
  have h' : |vOf θ| < cE := by
    unfold cE
    linarith
  have h3 := abs_shiftL_lt h1 h2 h'
  rw [vOf_angShift h1 h2]
  unfold cE at h3
  linarith

theorem angShiftInv_far {θ : Real.Angle} (h : 25 / 64 < ‖θ‖) : 25 / 64 < ‖angShiftInv α θ‖ := by
  rw [norm_eq_sub_abs_vOf] at h ⊢
  have h' : |vOf θ| < cE := by
    unfold cE
    linarith
  have h3 := abs_shiftLInv_lt h1 h2 h'
  rw [vOf_angShiftInv h1 h2]
  unfold cE at h3
  linarith

theorem angShift_locθ₀ : angShift α locθ₀ = ((α : ℝ) : Real.Angle) := by
  show (π : Real.Angle) + ((shiftL α (vOf locθ₀) : ℝ) : Real.Angle) = _
  rw [vOf_locθ₀, shiftL_base h1 h2, Real.Angle.coe_sub, add_sub_cancel]

omit h1 h2 in
theorem far_nhds {θ : Real.Angle} (h : θ - (π : Real.Angle) = π) : {φ : Real.Angle | ‖φ‖ < 25 / 64} ∈ 𝓝 θ := by
  refine (continuous_norm.continuousAt).preimage_mem_nhds (Iio_mem_nhds ?_)
  have e : θ = 0 := by
    have h3 : θ = (π : Real.Angle) + (π : Real.Angle) := sub_eq_iff_eq_add.1 h
    rw [h3, ← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi]
  show ‖θ‖ < 25 / 64
  rw [e, norm_zero]
  norm_num

theorem continuous_angShift : Continuous (angShift α) := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  by_cases hθ : θ - (π : Real.Angle) = π
  · have hev : angShift α =ᶠ[𝓝 θ] id := by
      filter_upwards [far_nhds hθ] with φ hφ
      exact angShift_of_near h1 h2 (le_of_lt hφ)
    exact continuousAt_id.congr hev.symm
  · have hv : ContinuousAt vOf θ :=
      ContinuousAt.comp (f := fun θ : Real.Angle => θ - (π : Real.Angle)) (continuousAt_toReal hθ)
        (continuous_id.sub continuous_const).continuousAt
    have hs : ContinuousAt (fun θ : Real.Angle => shiftL α (vOf θ)) θ :=
      ContinuousAt.comp (g := shiftL α) (continuous_shiftL α).continuousAt hv
    exact continuousAt_const.add
      (ContinuousAt.comp (g := fun x : ℝ => (x : Real.Angle)) Real.Angle.continuous_coe.continuousAt hs)

theorem continuous_angShiftInv : Continuous (angShiftInv α) := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  by_cases hθ : θ - (π : Real.Angle) = π
  · have hev : angShiftInv α =ᶠ[𝓝 θ] id := by
      filter_upwards [far_nhds hθ] with φ hφ
      exact angShiftInv_of_near h1 h2 (le_of_lt hφ)
    exact continuousAt_id.congr hev.symm
  · have hv : ContinuousAt vOf θ :=
      ContinuousAt.comp (f := fun θ : Real.Angle => θ - (π : Real.Angle)) (continuousAt_toReal hθ)
        (continuous_id.sub continuous_const).continuousAt
    have hs : ContinuousAt (fun θ : Real.Angle => shiftLInv α (vOf θ)) θ :=
      ContinuousAt.comp (g := shiftLInv α) (continuous_shiftLInv α).continuousAt hv
    exact continuousAt_const.add
      (ContinuousAt.comp (g := fun x : ℝ => (x : Real.Angle)) Real.Angle.continuous_coe.continuousAt hs)

/-- The reparametrization as a homeomorphism of the circle. -/
def angH : Real.Angle ≃ₜ Real.Angle where
  toFun := angShift α
  invFun := angShiftInv α
  left_inv := angShiftInv_angShift h1 h2
  right_inv := angShift_angShiftInv h1 h2
  continuous_toFun := continuous_angShift h1 h2
  continuous_invFun := continuous_angShiftInv h1 h2

/-- The level tube is kept. -/
theorem angShift_mem_levelTube_iff (θ : Real.Angle) (w : ℂ) :
    ((angShift α θ, w) : Real.Angle × ℂ) ∈ levelTube (1 / 64) ↔ ((θ, w) : Real.Angle × ℂ) ∈ levelTube (1 / 64) := by
  rcases le_or_gt ‖θ‖ (25 / 64) with h | h
  · rw [angShift_of_near h1 h2 h]
  · rw [mem_levelTube_iff_of_far (angShift_far h1 h2 h), mem_levelTube_iff_of_far h]

end

/-- **The angular reparametrization of the model.** -/
theorem angleShift_holds : angleShiftTarget := by
  refine ⟨pi_gt, fun α h1 h2 => ?_⟩
  refine ⟨(angH h1 h2).prodCongr (Homeomorph.refl (ℝ × ℂ)), fun p => rfl, fun p => ?_, ?_⟩
  · show angShift α p.1 = ((α : ℝ) : Real.Angle) ↔ p.1 = locθ₀
    constructor
    · intro h
      rw [← angShift_locθ₀ h1 h2] at h
      exact (angH h1 h2).injective h
    · intro h
      rw [h, angShift_locθ₀ h1 h2]
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(angShift_mem_levelTube_iff h1 h2 p.1 p.2.2).2 hp.1, hp.2⟩
    · intro p hp
      refine ⟨((angH h1 h2).symm p.1, p.2), ⟨?_, hp.2⟩, ?_⟩
      · have h := angShift_mem_levelTube_iff h1 h2 ((angH h1 h2).symm p.1) p.2.2
        have e : angShift α ((angH h1 h2).symm p.1) = p.1 := (angH h1 h2).apply_symm_apply p.1
        rw [e] at h
        exact h.1 hp.1
      · show ((angH h1 h2) ((angH h1 h2).symm p.1), p.2) = p
        rw [Homeomorph.apply_symm_apply]

end Poincare4D.SliceUnclasp
