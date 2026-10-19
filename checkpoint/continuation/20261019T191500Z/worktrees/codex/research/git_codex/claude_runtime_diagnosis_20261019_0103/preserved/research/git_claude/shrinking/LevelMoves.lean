import StandardStages

/-!
# Moves of the level model (Freedman Theorem 7.4, Diagram 7.4)

The explicit homeomorphisms of `Ambient = Real.Angle × ℝ × ℂ` (level coordinate `y₁ = p.2.1`, 3-dimensional part
`(θ, w) = (p.1, p.2.2)`) from which the unclasping move of a *level-clasped* tube is composed (Freedman p. 423:
"a lift followed by a twist"):

* `levelLift B s`: the **lift**, the shear `y₁ ↦ y₁ + s · b (θ, w)` in the level direction, tapered to the identity
  for `|y₁| ≥ 7/8` (`tap` / `tapInv`, an explicit piecewise-linear inverse) so that it is supported in the model solid
  torus; the bump `b` (a `LevelBump`) is localized at one hook of the loop by the loop file.
* `dehnShear m`: the **twist**, the circle shear `θ ↦ θ + m · y₁` (tapered for `3/4 ≤ |y₁|` and `3/4 ≤ ‖w‖`): its
  rotation angle is linear in the level, so two hooks at heights differing by `s` receive the relative rotation
  `m s` at every level at once ("tapered continuously (but not uniformly continuously) to the identity").
* `levelBoxShrink`: the box shrink of `BoxShrink` acting on `(θ, w)` only, the level being a passive parameter, with
  its iterates `levelBoxShrinkIter`; `exists_levelBoxShrinkIter_small` makes everything in the open 3-dimensional
  box arbitrarily close to the box centre without changing any level.

Nothing here refers to the loop; the geometry (which bump, which `m`, which box) is the content of the level model
files. All constructions are explicit twists with explicit inverses (the design principle of `WhiteheadModel`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### A tapered shear of the line -/

/-- The taper: `1` for `|y| ≤ 3/4`, `0` for `|y| ≥ 7/8`, linear in between. -/
def taper (y : ℝ) : ℝ := cut (3 / 4) (7 / 8) y

theorem continuous_taper : Continuous taper := continuous_cut _ _
theorem taper_nonneg (y : ℝ) : 0 ≤ taper y := cut_nonneg _ _ _
theorem taper_le_one (y : ℝ) : taper y ≤ 1 := cut_le_one _ _ _
theorem taper_of_abs_le {y : ℝ} (h : |y| ≤ 3 / 4) : taper y = 1 := cut_of_abs_le (by norm_num) h
theorem taper_of_le_abs {y : ℝ} (h : 7 / 8 ≤ |y|) : taper y = 0 := cut_of_le_abs (by norm_num) h

theorem taper_eq_of_pos {y : ℝ} (h1 : 3 / 4 ≤ y) (h2 : y ≤ 7 / 8) : taper y = 8 * (7 / 8 - y) := by
  unfold taper cut
  rw [abs_of_nonneg (by linarith)]
  have h : (7 / 8 - y) / (7 / 8 - 3 / 4) = 8 * (7 / 8 - y) := by ring
  rw [h, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem taper_eq_of_neg {y : ℝ} (h1 : -(7 / 8) ≤ y) (h2 : y ≤ -(3 / 4)) : taper y = 8 * (7 / 8 + y) := by
  unfold taper cut
  rw [abs_of_nonpos (by linarith)]
  have h : (7 / 8 - -y) / (7 / 8 - 3 / 4) = 8 * (7 / 8 + y) := by ring
  rw [h, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The tapered shear `y ↦ y + a · taper y`. -/
def tap (a y : ℝ) : ℝ := y + a * taper y

/-- Its inverse, explicit for `0 ≤ a ≤ 1/16`: `z ↦ z - a · d a z` where `d a z` is the taper value at the preimage. -/
def tapInv (a z : ℝ) : ℝ :=
  z - a * max 0 (min 1 (min ((7 / 8 - z) / (1 / 8 - a)) ((7 / 8 + z) / (1 / 8 + a))))

theorem continuous_tap : Continuous fun p : ℝ × ℝ => tap p.1 p.2 :=
  continuous_snd.add (continuous_fst.mul (continuous_taper.comp continuous_snd))

theorem continuous_tapInv_comp {α : Type*} [TopologicalSpace α] {a z : α → ℝ} (ha : Continuous a)
    (hz : Continuous z) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ 1 / 16) :
    Continuous fun x => tapInv (a x) (z x) := by
  unfold tapInv
  refine hz.sub (ha.mul (continuous_const.max (continuous_const.min (Continuous.min ?_ ?_))))
  · exact (continuous_const.sub hz).div (continuous_const.sub ha)
      fun x => (show (0 : ℝ) < 1 / 8 - a x by linarith [h1 x]).ne'
  · exact (continuous_const.add hz).div (continuous_const.add ha)
      fun x => (show (0 : ℝ) < 1 / 8 + a x by linarith [h0 x]).ne'

theorem tap_of_le_abs {a y : ℝ} (h : 7 / 8 ≤ |y|) : tap a y = y := by simp [tap, taper_of_le_abs h]
theorem tap_of_abs_le {a y : ℝ} (h : |y| ≤ 3 / 4) : tap a y = y + a := by simp [tap, taper_of_abs_le h]
theorem tap_zero (y : ℝ) : tap 0 y = y := by simp [tap]

theorem le_tap {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : y ≤ tap a y := by
  unfold tap; nlinarith [taper_nonneg y]

theorem tap_le_add {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : tap a y ≤ y + a := by
  unfold tap; nlinarith [taper_le_one y]

theorem abs_tap_sub_le {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : |tap a y - y| ≤ a := by
  rw [abs_le]; constructor <;> linarith [le_tap ha y, tap_le_add ha y]

/-- The tapered shear does not push past `7/8`. -/
theorem tap_le_seven_eighths {a y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 16) (h : y ≤ 7 / 8) : tap a y ≤ 7 / 8 := by
  rcases le_or_gt y (3 / 4) with hy | hy
  · rcases le_or_gt (-(3 / 4)) y with hy' | hy'
    · rw [tap_of_abs_le (abs_le.2 ⟨hy', hy⟩)]; linarith
    · unfold tap; nlinarith [taper_le_one y, taper_nonneg y]
  · rw [tap, taper_eq_of_pos hy.le h]; nlinarith

theorem tapInv_tap {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 16) (y : ℝ) : tapInv a (tap a y) = y := by
  have h8 : 0 < 1 / 8 - a := by linarith
  have h8' : 0 < 1 / 8 + a := by linarith
  have h8ne : (1 / 8 - a) ≠ 0 := h8.ne'
  have h8ne' : (1 / 8 + a) ≠ 0 := h8'.ne'
  unfold tapInv
  rcases le_or_gt |y| (3 / 4) with hy | hy
  · rw [tap_of_abs_le hy]
    have hy1 : y ≤ 3 / 4 := (le_abs_self y).trans hy
    have hy2 : -(3 / 4) ≤ y := by linarith [neg_abs_le y]
    have r₁ : 1 ≤ (7 / 8 - (y + a)) / (1 / 8 - a) := by rw [le_div_iff₀ h8]; linarith
    have r₂ : 1 ≤ (7 / 8 + (y + a)) / (1 / 8 + a) := by rw [le_div_iff₀ h8']; linarith
    rw [min_eq_left (le_min r₁ r₂), max_eq_right zero_le_one]; ring
  · rcases le_or_gt (7 / 8) |y| with hy' | hy'
    · rw [tap_of_le_abs hy']
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy'
        have r₁ : (7 / 8 - y) / (1 / 8 - a) ≤ 0 := by rw [div_le_iff₀ h8]; linarith
        rw [max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans r₁))]; ring
      · rw [abs_of_neg hy0] at hy'
        have r₂ : (7 / 8 + y) / (1 / 8 + a) ≤ 0 := by rw [div_le_iff₀ h8']; linarith
        rw [max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans r₂))]; ring
    · rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy hy'
        rw [show tap a y = y + a * (8 * (7 / 8 - y)) by rw [tap, taper_eq_of_pos hy.le hy'.le]]
        have e₁ : (7 / 8 - (y + a * (8 * (7 / 8 - y)))) / (1 / 8 - a) = 8 * (7 / 8 - y) := by
          rw [div_eq_iff h8ne]; ring
        have r₂ : 8 * (7 / 8 - y) ≤ (7 / 8 + (y + a * (8 * (7 / 8 - y)))) / (1 / 8 + a) := by
          rw [le_div_iff₀ h8']; nlinarith
        rw [e₁, min_eq_left r₂, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_neg hy0] at hy hy'
        rw [show tap a y = y + a * (8 * (7 / 8 + y)) by
          rw [tap, taper_eq_of_neg (by linarith) (by linarith)]]
        have e₂ : (7 / 8 + (y + a * (8 * (7 / 8 + y)))) / (1 / 8 + a) = 8 * (7 / 8 + y) := by
          rw [div_eq_iff h8ne']; ring
        have r₁ : 8 * (7 / 8 + y) ≤ (7 / 8 - (y + a * (8 * (7 / 8 + y)))) / (1 / 8 - a) := by
          rw [le_div_iff₀ h8]; nlinarith
        rw [e₂, min_eq_right r₁, min_eq_right (by linarith), max_eq_right (by linarith)]; ring

theorem tap_tapInv {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 16) (z : ℝ) : tap a (tapInv a z) = z := by
  have h8 : 0 < 1 / 8 - a := by linarith
  have h8' : 0 < 1 / 8 + a := by linarith
  have h8ne : (1 / 8 - a) ≠ 0 := h8.ne'
  have h8ne' : (1 / 8 + a) ≠ 0 := h8'.ne'
  set r₁ : ℝ := (7 / 8 - z) / (1 / 8 - a) with hr₁
  set r₂ : ℝ := (7 / 8 + z) / (1 / 8 + a) with hr₂
  have hd : tapInv a z = z - a * max 0 (min 1 (min r₁ r₂)) := rfl
  rcases le_or_gt 1 (min r₁ r₂) with hm | hm
  · -- the plateau: `d = 1`, the preimage `z - a` has `|z - a| ≤ 3/4`
    have h1 : 1 ≤ r₁ := hm.trans (min_le_left _ _)
    have h2 : 1 ≤ r₂ := hm.trans (min_le_right _ _)
    rw [hr₁, le_div_iff₀ h8] at h1
    rw [hr₂, le_div_iff₀ h8'] at h2
    rw [hd, min_eq_left hm, max_eq_right zero_le_one, mul_one,
      tap_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · rcases le_or_gt (min r₁ r₂) 0 with hm0 | hm0
    · -- outside: `d = 0`, `|z| ≥ 7/8`
      rw [hd, min_eq_right (hm0.trans zero_le_one), max_eq_left hm0, mul_zero, sub_zero]
      rcases min_le_iff.1 hm0 with h | h
      · rw [hr₁, div_le_iff₀ h8] at h
        exact tap_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith)
      · rw [hr₂, div_le_iff₀ h8'] at h
        exact tap_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)
    · -- the ramps: `d = min r₁ r₂ ∈ (0, 1)`
      rw [hd, min_eq_right hm.le, max_eq_right hm0.le]
      rcases le_or_gt r₁ r₂ with h12 | h12
      · rw [min_eq_left h12]
        have hr₁0 : 0 < r₁ := by rw [min_eq_left h12] at hm0; exact hm0
        have hr₁1 : r₁ < 1 := by rw [min_eq_left h12] at hm; exact hm
        have hu : r₁ * (1 / 8 - a) = 7 / 8 - z := div_mul_cancel₀ _ h8ne
        have key : 7 / 8 - (z - a * r₁) = r₁ / 8 := by linear_combination (-1 : ℝ) * hu
        have hy1 : 3 / 4 ≤ z - a * r₁ := by linarith
        have hy2 : z - a * r₁ ≤ 7 / 8 := by linarith
        rw [tap, taper_eq_of_pos hy1 hy2, key]; ring
      · rw [min_eq_right h12.le]
        have hr₂0 : 0 < r₂ := by rw [min_eq_right h12.le] at hm0; exact hm0
        have hr₂1 : r₂ < 1 := by rw [min_eq_right h12.le] at hm; exact hm
        have hu : r₂ * (1 / 8 + a) = 7 / 8 + z := div_mul_cancel₀ _ h8ne'
        have key : 7 / 8 + (z - a * r₂) = r₂ / 8 := by linear_combination (-1 : ℝ) * hu
        have hy1 : -(7 / 8) ≤ z - a * r₂ := by linarith
        have hy2 : z - a * r₂ ≤ -(3 / 4) := by linarith
        rw [tap, taper_eq_of_neg hy1 hy2, key]; ring

/-! ### The lift -/

/-- A bump in the 3-dimensional coordinates: continuous, valued in `[0, 1]`, vanishing for `7/8 ≤ ‖w‖`. -/
structure LevelBump where
  b : Real.Angle × ℂ → ℝ
  continuous : Continuous b
  nonneg : ∀ q, 0 ≤ b q
  le_one : ∀ q, b q ≤ 1
  vanish : ∀ q : Real.Angle × ℂ, 7 / 8 ≤ ‖q.2‖ → b q = 0

theorem LevelBump.mul_nonneg (B : LevelBump) {s : ℝ} (hs : 0 ≤ s) (q : Real.Angle × ℂ) : 0 ≤ s * B.b q :=
  _root_.mul_nonneg hs (B.nonneg q)

theorem LevelBump.mul_le (B : LevelBump) {s : ℝ} (hs : 0 ≤ s) (q : Real.Angle × ℂ) : s * B.b q ≤ s :=
  mul_le_of_le_one_right hs (B.le_one q)

/-- **The lift** `(θ, y₁, w) ↦ (θ, tap (s · b (θ, w)) y₁, w)`: shear the level coordinate upwards by `s · b`,
tapered to the identity for `|y₁| ≥ 7/8`. -/
def levelLift (B : LevelBump) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 16) : Ambient ≃ₜ Ambient where
  toFun p := (p.1, (tap (s * B.b (p.1, p.2.2)) p.2.1, p.2.2))
  invFun p := (p.1, (tapInv (s * B.b (p.1, p.2.2)) p.2.1, p.2.2))
  left_inv p := by
    simp only
    rw [tapInv_tap (B.mul_nonneg hs _) ((B.mul_le hs _).trans hs')]
  right_inv p := by
    simp only
    rw [tap_tapInv (B.mul_nonneg hs _) ((B.mul_le hs _).trans hs')]
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
    exact continuous_tap.comp
      ((continuous_const.mul (B.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_fst.comp continuous_snd))
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
    exact continuous_tapInv_comp
      (continuous_const.mul (B.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      (continuous_fst.comp continuous_snd) (fun p => B.mul_nonneg hs _)
      (fun p => (B.mul_le hs _).trans hs')

variable (B : LevelBump) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 16)

theorem levelLift_apply (p : Ambient) :
    levelLift B s hs hs' p = (p.1, (tap (s * B.b (p.1, p.2.2)) p.2.1, p.2.2)) := rfl

theorem levelLift_fst (p : Ambient) : (levelLift B s hs hs' p).1 = p.1 := rfl
theorem levelLift_snd_snd (p : Ambient) : (levelLift B s hs hs' p).2.2 = p.2.2 := rfl

theorem levelLift_level (p : Ambient) : (levelLift B s hs hs' p).2.1 = tap (s * B.b (p.1, p.2.2)) p.2.1 := rfl

theorem abs_levelLift_sub_le (p : Ambient) : |(levelLift B s hs hs' p).2.1 - p.2.1| ≤ s :=
  (abs_tap_sub_le (B.mul_nonneg hs _) _).trans (B.mul_le hs _)

theorem le_levelLift_level (p : Ambient) : p.2.1 ≤ (levelLift B s hs hs' p).2.1 := le_tap (B.mul_nonneg hs _) _

theorem levelLift_apply_of_eq_zero {p : Ambient} (h : B.b (p.1, p.2.2) = 0) : levelLift B s hs hs' p = p := by
  rw [levelLift_apply, h, mul_zero, tap_zero]

theorem levelLift_apply_of_le_abs {p : Ambient} (h : 7 / 8 ≤ |p.2.1|) : levelLift B s hs hs' p = p := by
  rw [levelLift_apply, tap_of_le_abs h]

theorem levelLift_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : levelLift B s hs hs' p = p := by
  have h : 7 / 8 < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at h
  rcases h with h | h
  · exact levelLift_apply_of_le_abs B hs hs' h.le
  · exact levelLift_apply_of_eq_zero B hs hs' (B.vanish _ h.le)

theorem levelLift_mem_solidTorus {r : ℝ} (hr : 7 / 8 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    levelLift B s hs hs' p ∈ solidTorus r := by
  have hp' : ‖p.2‖ ≤ r := hp
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hp'
  show ‖((tap (s * B.b (p.1, p.2.2)) p.2.1 : ℝ), p.2.2)‖ ≤ r
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  refine ⟨?_, hp'.2⟩
  rcases le_or_gt (7 / 8) |p.2.1| with h | h
  · rw [tap_of_le_abs h]; exact hp'.1
  · have ha := B.mul_nonneg hs (p.1, p.2.2)
    have ha' := (B.mul_le hs (p.1, p.2.2)).trans hs'
    rw [abs_lt] at h
    rw [abs_le]
    constructor
    · linarith [le_tap ha p.2.1, abs_le.1 hp'.1]
    · exact (tap_le_seven_eighths ha ha' h.2.le).trans hr

/-! ### The twist: a circle shear whose angle is linear in the level -/

/-- The twist angle `m · y₁`, tapered for `3/4 ≤ |y₁|` and `3/4 ≤ ‖w‖`. -/
def dehnAngle (m : ℝ) (y : ℝ × ℂ) : ℝ := m * (y.1 * taper y.1) * taper ‖y.2‖

theorem continuous_dehnAngle (m : ℝ) : Continuous (dehnAngle m) :=
  (continuous_const.mul (continuous_fst.mul (continuous_taper.comp continuous_fst))).mul
    (continuous_taper.comp (continuous_norm.comp continuous_snd))

theorem dehnAngle_of_le {m : ℝ} {y : ℝ × ℂ} (h1 : |y.1| ≤ 3 / 4) (h2 : ‖y.2‖ ≤ 3 / 4) :
    dehnAngle m y = m * y.1 := by
  have h2' : |‖y.2‖| ≤ 3 / 4 := by rwa [abs_norm]
  simp [dehnAngle, taper_of_abs_le h1, taper_of_abs_le h2']

theorem dehnAngle_of_notMem {m : ℝ} {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : dehnAngle m p.2 = 0 := by
  have h : 7 / 8 < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at h
  rcases h with h | h
  · simp [dehnAngle, taper_of_le_abs h.le]
  · have h' : 7 / 8 ≤ |‖p.2.2‖| := by rw [abs_norm]; exact h.le
    simp [dehnAngle, taper_of_le_abs h']

/-- **The twist** `(θ, y) ↦ (θ + dehnAngle m y, y)`. -/
def dehnShear (m : ℝ) : Ambient ≃ₜ Ambient := circleShear (dehnAngle m) (continuous_dehnAngle m)

theorem dehnShear_apply (m : ℝ) (p : Ambient) :
    dehnShear m p = (p.1 + (dehnAngle m p.2 : Real.Angle), p.2) := rfl

theorem dehnShear_snd (m : ℝ) (p : Ambient) : (dehnShear m p).2 = p.2 := rfl

theorem dehnShear_apply_of_notMem {m : ℝ} {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : dehnShear m p = p :=
  circleShear_apply_of_eq_zero _ _ (dehnAngle_of_notMem hp)

theorem dehnShear_mem_solidTorus_iff (m : ℝ) {r : ℝ} {p : Ambient} :
    dehnShear m p ∈ solidTorus r ↔ p ∈ solidTorus r := Iff.rfl

theorem dehnShear_apply_of_le {m : ℝ} {p : Ambient} (h1 : |p.2.1| ≤ 3 / 4) (h2 : ‖p.2.2‖ ≤ 3 / 4) :
    dehnShear m p = (p.1 + ((m * p.2.1 : ℝ) : Real.Angle), p.2) := by
  rw [dehnShear_apply, dehnAngle_of_le h1 h2]

/-! ### The level box shrink: `boxShrink` on `(θ, w)`, the level untouched -/

section LevelBox

variable (θ₀ : Real.Angle) {R₁ R₂ l : ℝ}

/-- The 3-dimensional box norm `max (‖θ - θ₀‖ / R₁) (‖w‖ / R₂)` of a model point (the level is ignored). -/
def levelBoxNorm (R₁ R₂ : ℝ) (p : Ambient) : ℝ := max (‖p.1 - θ₀‖ / R₁) (‖p.2.2‖ / R₂)

/-- The 3-dimensional part of `p` placed at level `0`. -/
def atZero (p : Ambient) : Ambient := (p.1, ((0 : ℝ), p.2.2))

theorem continuous_atZero : Continuous atZero :=
  continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))

theorem atZero_fst (p : Ambient) : (atZero p).1 = p.1 := rfl
theorem atZero_snd_snd (p : Ambient) : (atZero p).2.2 = p.2.2 := rfl

theorem boxNorm_atZero (R₁ R₂ : ℝ) (p : Ambient) : boxNorm θ₀ R₁ R₂ (atZero p) = levelBoxNorm θ₀ R₁ R₂ p := by
  simp only [boxNorm, levelBoxNorm, atZero, Prod.norm_def, norm_zero]
  rw [max_eq_right (norm_nonneg _)]

theorem dist_atZero (p : Ambient) (θ : Real.Angle) :
    dist (atZero p) (θ, (0 : ℝ × ℂ)) = dist (p.1, p.2.2) (θ, (0 : ℂ)) := by
  simp only [atZero, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_self]
  rw [max_eq_right dist_nonneg]

variable (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) (hl : 0 < l) (hl1 : l ≤ 1)

theorem boxShrink_atZero_level (p : Ambient) : (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.1 = 0 := by
  simp [boxShrink_apply, boxMap, atZero]

theorem boxShrink_symm_atZero_level (p : Ambient) :
    ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero p)).2.1 = 0 := by
  show (boxMapInv θ₀ R₁ R₂ l (atZero p)).2.1 = 0
  simp [boxMapInv, atZero]

theorem norm_boxShrink_atZero_snd_snd_le (p : Ambient) :
    ‖(boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.2‖ ≤ ‖p.2.2‖ := by
  have h : (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.2 =
      scale l (boxNorm θ₀ R₁ R₂ (atZero p)) • p.2.2 := by
    simp [boxShrink_apply, boxMap, atZero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos hl _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (scale_le_one hl1 _)

/-- **The level box shrink.** -/
def levelBoxShrink : Ambient ≃ₜ Ambient where
  toFun p := ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).1,
    (p.2.1, (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.2))
  invFun p := (((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero p)).1,
    (p.2.1, ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero p)).2.2))
  left_inv p := by
    have h0 := boxShrink_atZero_level θ₀ hR₁ hR₁π hR₂ hl hl1 p
    set q := boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p) with hq
    have hq' : atZero (q.1, (p.2.1, q.2.2)) = q := by
      show (q.1, ((0 : ℝ), q.2.2)) = q
      exact Prod.ext rfl (Prod.ext h0.symm rfl)
    show (((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero (q.1, (p.2.1, q.2.2)))).1,
      (p.2.1, ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero (q.1, (p.2.1, q.2.2)))).2.2)) = p
    rw [hq', hq, Homeomorph.symm_apply_apply]
    rfl
  right_inv p := by
    have h0 := boxShrink_symm_atZero_level θ₀ hR₁ hR₁π hR₂ hl hl1 p
    set q := (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero p) with hq
    have hq' : atZero (q.1, (p.2.1, q.2.2)) = q := by
      show (q.1, ((0 : ℝ), q.2.2)) = q
      exact Prod.ext rfl (Prod.ext h0.symm rfl)
    show ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero (q.1, (p.2.1, q.2.2)))).1,
      (p.2.1, (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero (q.1, (p.2.1, q.2.2)))).2.2)) = p
    rw [hq', hq, Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun := by
    have hc : Continuous fun p : Ambient => boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p) :=
      (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).continuous.comp continuous_atZero
    exact (continuous_fst.comp hc).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp (continuous_snd.comp hc)))
  continuous_invFun := by
    have hc : Continuous fun p : Ambient => (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm (atZero p) :=
      (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1).symm.continuous.comp continuous_atZero
    exact (continuous_fst.comp hc).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp (continuous_snd.comp hc)))

theorem levelBoxShrink_apply (p : Ambient) :
    levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p = ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).1,
      (p.2.1, (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.2)) := rfl

theorem levelBoxShrink_level (p : Ambient) : (levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p).2.1 = p.2.1 := rfl

theorem atZero_levelBoxShrink (p : Ambient) :
    atZero (levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) = boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p) := by
  rw [levelBoxShrink_apply]
  show ((boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).1, ((0 : ℝ), (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.2)) = _
  exact Prod.ext rfl (Prod.ext (boxShrink_atZero_level θ₀ hR₁ hR₁π hR₂ hl hl1 p).symm rfl)

theorem levelBoxNorm_levelBoxShrink (p : Ambient) :
    levelBoxNorm θ₀ R₁ R₂ (levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) = profile l (levelBoxNorm θ₀ R₁ R₂ p) := by
  rw [← boxNorm_atZero, atZero_levelBoxShrink, boxNorm_boxShrink, boxNorm_atZero]

theorem levelBoxShrink_apply_of_one_le {p : Ambient} (h : 1 ≤ levelBoxNorm θ₀ R₁ R₂ p) :
    levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p = p := by
  have h' : 1 ≤ boxNorm θ₀ R₁ R₂ (atZero p) := by rwa [boxNorm_atZero]
  rw [levelBoxShrink_apply, boxShrink_apply_of_one_le θ₀ hR₁ hR₁π hR₂ hl hl1 h']
  rfl

theorem levelBoxShrink_mem_solidTorus {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p ∈ solidTorus r := by
  have hp' : ‖p.2‖ ≤ r := hp
  rw [Prod.norm_def, max_le_iff] at hp'
  show ‖(p.2.1, (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (atZero p)).2.2)‖ ≤ r
  rw [Prod.norm_def, max_le_iff]
  exact ⟨hp'.1, (norm_boxShrink_atZero_snd_snd_le θ₀ hR₁ hR₁π hR₂ hl hl1 p).trans hp'.2⟩

/-- Iterates of the level box shrink. -/
def levelBoxShrinkIter (k : ℕ) : Ambient ≃ₜ Ambient :=
  Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans (levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1)) k

theorem levelBoxShrinkIter_zero_apply (p : Ambient) : levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 0 p = p := rfl

theorem levelBoxShrinkIter_succ_apply (k : ℕ) (p : Ambient) :
    levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k + 1) p =
      levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p) := rfl

theorem levelBoxShrinkIter_level (k : ℕ) (p : Ambient) :
    (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).2.1 = p.2.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelBoxShrinkIter_succ_apply, levelBoxShrink_level, ih]

theorem atZero_levelBoxShrinkIter (k : ℕ) (p : Ambient) :
    atZero (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p) = boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k (atZero p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelBoxShrinkIter_succ_apply, atZero_levelBoxShrink, ih, boxShrinkIter_succ_apply]

theorem levelBoxNorm_levelBoxShrinkIter (k : ℕ) (p : Ambient) :
    levelBoxNorm θ₀ R₁ R₂ (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p) =
      (profile l)^[k] (levelBoxNorm θ₀ R₁ R₂ p) := by
  rw [← boxNorm_atZero, atZero_levelBoxShrinkIter, boxNorm_boxShrinkIter, boxNorm_atZero]

theorem levelBoxShrinkIter_apply_of_one_le (k : ℕ) {p : Ambient} (h : 1 ≤ levelBoxNorm θ₀ R₁ R₂ p) :
    levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelBoxShrinkIter_succ_apply, ih, levelBoxShrink_apply_of_one_le θ₀ hR₁ hR₁π hR₂ hl hl1 h]

theorem levelBoxShrinkIter_mem_solidTorus (k : ℕ) {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p ∈ solidTorus r := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [levelBoxShrinkIter_succ_apply]; exact levelBoxShrink_mem_solidTorus θ₀ hR₁ hR₁π hR₂ hl hl1 ih

theorem iterate_profile_le_pow' {r : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (j : ℕ) :
    (profile l)^[j] r ≤ l ^ j * r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h1 : (profile l)^[j] r ≤ 1 / 2 := ih.trans ((mul_le_of_le_one_left hr0 (pow_le_one₀ hl0 hl1)).trans hr)
    rw [profile_of_le_half h1]
    calc l * (profile l)^[j] r ≤ l * (l ^ j * r) := mul_le_mul_of_nonneg_left ih hl0
      _ = l ^ j * l * r := by ring

/-- After enough iterations everything in the open 3-dimensional box (`levelBoxNorm ≤ r₀ < 1`) is within `ρ` of the
box centre in the 3-dimensional coordinates; no level changes. -/
theorem exists_levelBoxShrinkIter_small (hl1' : l < 1) {r₀ : ℝ} (hr₀ : r₀ < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k : ℕ, ∀ p : Ambient, levelBoxNorm θ₀ R₁ R₂ p ≤ r₀ →
      dist ((levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).1,
        (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).2.2) (θ₀, (0 : ℂ)) < ρ := by
  obtain ⟨k₁, hk₁⟩ := exists_boxShrinkIter_le_half θ₀ hR₁ hR₁π hR₂ hl hl1' hr₀
  have hM : 0 < max R₁ R₂ := lt_max_of_lt_left hR₁
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hρ hM) hl1'
  refine ⟨k₁ + j, fun p hp => ?_⟩
  set q := atZero p with hq
  have hq0 : boxNorm θ₀ R₁ R₂ q ≤ r₀ := by rw [hq, boxNorm_atZero]; exact hp
  have h1 : (profile l)^[k₁] (boxNorm θ₀ R₁ R₂ q) ≤ 1 / 2 := by
    rw [← boxNorm_boxShrinkIter]; exact hk₁ q hq0
  have h2 : boxNorm θ₀ R₁ R₂ (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) q) ≤ l ^ j * (1 / 2) := by
    rw [boxNorm_boxShrinkIter, show k₁ + j = j + k₁ from add_comm _ _, Function.iterate_add_apply]
    have hr0 : 0 ≤ (profile l)^[k₁] (boxNorm θ₀ R₁ R₂ q) :=
      iterate_profile_nonneg hl.le (boxNorm_nonneg θ₀ hR₁ q) k₁
    calc (profile l)^[j] ((profile l)^[k₁] (boxNorm θ₀ R₁ R₂ q))
        ≤ l ^ j * (profile l)^[k₁] (boxNorm θ₀ R₁ R₂ q) := iterate_profile_le_pow' hl.le hl1 hr0 h1 j
      _ ≤ l ^ j * (1 / 2) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hl.le j)
  have hdist := dist_center_le θ₀ hR₁ hR₂ (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) q)
  have hj' : l ^ j * max R₁ R₂ < ρ := (lt_div_iff₀ hM).1 hj
  calc dist ((levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) p).1,
        (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) p).2.2) (θ₀, (0 : ℂ))
      = dist (atZero (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) p)) (θ₀, (0 : ℝ × ℂ)) :=
        (dist_atZero _ _).symm
    _ = dist (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) q) (θ₀, (0 : ℝ × ℂ)) := by
        rw [atZero_levelBoxShrinkIter]
    _ ≤ max R₁ R₂ * boxNorm θ₀ R₁ R₂ (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 (k₁ + j) q) := hdist
    _ ≤ max R₁ R₂ * (l ^ j * (1 / 2)) := mul_le_mul_of_nonneg_left h2 hM.le
    _ < ρ := by nlinarith [pow_nonneg hl.le j]

end LevelBox

end Poincare4D.BingShrinking.Whitehead
