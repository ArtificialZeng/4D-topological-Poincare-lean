import LevelLoop
import ThetaContraction
import FibreContraction
import LevelStages

/-!
# The unclasping move of the level model (Freedman Theorem 7.4, Diagram 7.4)

The `LevelMoveData` instance for the standard level-clasped loop (`LevelLoop`): for every level tolerance `s` and
every `ρ > 0`, a homeomorphism of the model supported in `solidTorus 1`, moving levels by at most `s`, which makes
every level set of the `1/64`-tube (levels `|t| ≤ 1/2`) `ρ`-small in the 3-dimensional coordinates. It is
`W^j ∘ T ∘ L ∘ C^k`:

* `C^k` (`thetaContractionIter`): the circle coordinate is contracted by `σ = (1/2)^k` on the clasp arc, so that the
  clasp occupies the arc `|θ| ≤ σ · 3/8`;
* `L` (`levelLift` with the bump `compBump σ`): the level is raised by `s · β`, where `β` is the hook bump `bHook`
  (rescaled) on the compressed clasp arc and the linear ramp `((θ - π).toReal + π - σ · 3/8) / (2π - σ · 3/4)` on the
  rest of the circle — "a lift … to exchange self-clasping of each `T_{i+1} × r` with clasping of `T_{i+1} × r₀`
  with `T_{i+1} × r₁`";
* `T` (`dehnShear m`, `m = -(2π - σ · 3/4) / s`): the twist rotating the level `y₁` by `m · y₁`; on the ramp region
  it exactly cancels the ramp, so every point of a lifted curve ends at one angle except the two hooks, which end in an
  arc of length `σ · 3/2` — "the twist places each `T_{i+1}` in a fixed rod";
* `W^j` (iterated `fibreContraction`): the fibre is contracted by `(1/2)^j`.

All four maps are explicit homeomorphisms with explicit inverses, tapered to the identity near the boundary of the
model torus.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-- The circle norm in terms of the lift centred at the antipode. -/
theorem norm_eq_pi_sub_abs_toReal_sub_pi (θ : Real.Angle) : ‖θ‖ = π - |(θ - (π : Real.Angle)).toReal| := by
  set v := (θ - (π : Real.Angle)).toReal with hv
  have hθ : θ = ((v + π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, hv, Real.Angle.coe_toReal, sub_add_cancel]
  have hv1 : -π < v := Real.Angle.neg_pi_lt_toReal _
  have hv2 : v ≤ π := Real.Angle.toReal_le_pi _
  rcases le_or_gt v 0 with h0 | h0
  · rw [hθ, norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos h0]
    ring
  · have h2 : ((v + π : ℝ) : Real.Angle) = ((v - π : ℝ) : Real.Angle) := by
      rw [show v + π = (v - π) + 2 * π by ring, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [hθ, h2, norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith),
      abs_of_pos h0]
    ring

/-! ### The compressed lift bump -/

/-- The lift bump after a compression of the clasp arc by `σ`: the rescaled hook bump on `‖θ‖ ≤ σ · 3/8`, the linear
ramp from `0` to `1` around the rest of the circle. -/
def bComp (σ : ℝ) (θ : Real.Angle) (w : ℂ) : ℝ :=
  if ‖θ‖ ≤ σ * (3 / 8) then bHook (θ.toReal / σ) w
  else ((θ - (π : Real.Angle)).toReal + π - σ * (3 / 8)) / (2 * π - σ * (3 / 4))

section Comp

variable {σ : ℝ}

theorem bComp_denom_pos (hσ1 : σ ≤ 1) : 0 < 2 * π - σ * (3 / 4) := by
  have : σ * (3 / 4) ≤ 3 / 4 := by linarith
  linarith [Real.two_le_pi]

theorem bComp_of_le {θ : Real.Angle} (w : ℂ) (h : ‖θ‖ ≤ σ * (3 / 8)) : bComp σ θ w = bHook (θ.toReal / σ) w := by
  unfold bComp; simp only [h, ↓reduceIte]

theorem bComp_of_lt {θ : Real.Angle} (w : ℂ) (h : σ * (3 / 8) < ‖θ‖) :
    bComp σ θ w = ((θ - (π : Real.Angle)).toReal + π - σ * (3 / 8)) / (2 * π - σ * (3 / 4)) := by
  unfold bComp; simp only [not_le.2 h, ↓reduceIte]

theorem continuous_bComp (hσ : 0 < σ) (hσ1 : σ ≤ 1) : Continuous fun p : Real.Angle × ℂ => bComp σ p.1 p.2 := by
  have hD := bComp_denom_pos hσ1
  have hπ : σ * (3 / 8) < π := by linarith [Real.two_le_pi]
  unfold bComp
  refine continuous_if_le continuous_fst.norm continuous_const ?_ ?_ ?_
  · intro p hp
    have hne : p.1 ≠ π := by
      intro h
      have h' : ‖p.1‖ = π := by
        rw [h, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
      have hp' : ‖p.1‖ ≤ σ * (3 / 8) := hp
      linarith
    have hg : ContinuousAt (fun p : Real.Angle × ℂ => (p.1.toReal / σ, p.2)) p :=
      ((ContinuousAt.comp (f := fun p : Real.Angle × ℂ => p.1) (continuousAt_toReal hne)
        continuous_fst.continuousAt).div_const σ).prodMk continuous_snd.continuousAt
    exact (ContinuousAt.comp (f := fun p : Real.Angle × ℂ => (p.1.toReal / σ, p.2))
      continuous_bHook.continuousAt hg).continuousWithinAt
  · intro p hp
    have hp' : σ * (3 / 8) ≤ ‖p.1‖ := hp
    have hne : p.1 - (π : Real.Angle) ≠ π := by
      intro h
      have h0 : p.1 = 0 := by
        have h1 : p.1 = (p.1 - (π : Real.Angle)) + π := (sub_add_cancel _ _).symm
        rw [h] at h1
        rw [h1, ← Real.Angle.coe_add, show π + π = 2 * π by ring, Real.Angle.coe_two_pi]
      rw [h0, norm_zero] at hp'
      linarith
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div_const ?_ _)
    refine ContinuousAt.sub (ContinuousAt.add ?_ continuousAt_const) continuousAt_const
    exact ContinuousAt.comp (f := fun p : Real.Angle × ℂ => p.1 - (π : Real.Angle)) (continuousAt_toReal hne)
      ((continuous_fst.sub continuous_const).continuousAt)
  · intro p hp
    have hu : |p.1.toReal| = σ * (3 / 8) := by rw [← norm_angle_eq_abs_toReal]; exact hp
    have hθ : p.1 = ((p.1.toReal : ℝ) : Real.Angle) := (Real.Angle.coe_toReal _).symm
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ σ * (3 / 8))).1 hu with h1 | h1
    · have hv : (p.1 - (π : Real.Angle)).toReal = σ * (3 / 8) - π := by
        rw [hθ, h1, ← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff]
        constructor <;> linarith [Real.pi_pos, Real.two_le_pi]
      show bHook (p.1.toReal / σ) p.2 = _
      rw [h1, show σ * (3 / 8) / σ = 3 / 8 by field_simp, bHook_eq_zero_of_le _ (by norm_num), hv]
      ring
    · have hv : (p.1 - (π : Real.Angle)).toReal = π - σ * (3 / 8) := by
        rw [hθ, h1, ← Real.Angle.coe_sub, show -(σ * (3 / 8)) - π = (π - σ * (3 / 8)) - 2 * π by ring,
          Real.Angle.coe_sub (π - σ * (3 / 8)) (2 * π), Real.Angle.coe_two_pi, sub_zero,
          Real.Angle.toReal_coe_eq_self_iff]
        constructor <;> linarith [Real.pi_pos, Real.two_le_pi]
      show bHook (p.1.toReal / σ) p.2 = _
      rw [h1, show -(σ * (3 / 8)) / σ = -(3 / 8) by field_simp, bHook_eq_one_of_le _ (by norm_num), hv,
        eq_div_iff hD.ne']
      ring

theorem bComp_nonneg (hσ1 : σ ≤ 1) (θ : Real.Angle) (w : ℂ) : 0 ≤ bComp σ θ w := by
  rcases le_or_gt ‖θ‖ (σ * (3 / 8)) with h | h
  · rw [bComp_of_le w h]; exact bHook_nonneg _ _
  · rw [bComp_of_lt w h]
    refine div_nonneg ?_ (bComp_denom_pos hσ1).le
    have := norm_eq_pi_sub_abs_toReal_sub_pi θ
    linarith [neg_abs_le ((θ - (π : Real.Angle)).toReal)]

theorem bComp_le_one (hσ1 : σ ≤ 1) (θ : Real.Angle) (w : ℂ) : bComp σ θ w ≤ 1 := by
  rcases le_or_gt ‖θ‖ (σ * (3 / 8)) with h | h
  · rw [bComp_of_le w h]; exact bHook_le_one _ _
  · rw [bComp_of_lt w h, div_le_one (bComp_denom_pos hσ1)]
    have := norm_eq_pi_sub_abs_toReal_sub_pi θ
    linarith [le_abs_self ((θ - (π : Real.Angle)).toReal)]

/-- The lift bump of the level unclasping. -/
def compBump (hσ : 0 < σ) (hσ1 : σ ≤ 1) : LevelBump where
  b q := taper ‖q.2‖ * bComp σ q.1 q.2
  continuous := (continuous_taper.comp continuous_snd.norm).mul (continuous_bComp hσ hσ1)
  nonneg q := mul_nonneg (taper_nonneg _) (bComp_nonneg hσ1 _ _)
  le_one q := by
    simpa using mul_le_mul (taper_le_one ‖q.2‖) (bComp_le_one hσ1 q.1 q.2) (bComp_nonneg hσ1 _ _)
      zero_le_one
  vanish q hq := by rw [taper_of_le_abs (by rw [abs_norm]; exact hq), zero_mul]

theorem compBump_b_of_le (hσ : 0 < σ) (hσ1 : σ ≤ 1) {q : Real.Angle × ℂ} (hq : ‖q.2‖ ≤ 3 / 4) :
    (compBump hσ hσ1).b q = bComp σ q.1 q.2 := by
  show taper ‖q.2‖ * bComp σ q.1 q.2 = bComp σ q.1 q.2
  rw [taper_of_abs_le (by rw [abs_norm]; exact hq), one_mul]

end Comp

/-! ### Tapered factors -/

/-- Factor of the circle contraction: `l` for `|y₁|, ‖w‖ ≤ 3/4`, `1` once `|y₁| ≥ 7/8` or `‖w‖ ≥ 7/8`. -/
def ℓC (l : ℝ) (y : ℝ × ℂ) : ℝ := 1 - (1 - l) * (taper y.1 * taper ‖y.2‖)

/-- Factor of the fibre contraction: `l` for `|y₁| ≤ 3/4`, `1` once `|y₁| ≥ 7/8`. -/
def ℓW (l : ℝ) (q : Real.Angle × ℝ) : ℝ := 1 - (1 - l) * taper q.2

theorem continuous_ℓC (l : ℝ) : Continuous (ℓC l) :=
  continuous_const.sub (continuous_const.mul
    ((continuous_taper.comp continuous_fst).mul (continuous_taper.comp continuous_snd.norm)))

theorem continuous_ℓW (l : ℝ) : Continuous (ℓW l) :=
  continuous_const.sub (continuous_const.mul (continuous_taper.comp continuous_snd))

theorem taper_mul_le_one (a b : ℝ) : taper a * taper b ≤ 1 :=
  (mul_le_mul (taper_le_one a) (taper_le_one b) (taper_nonneg b) zero_le_one).trans (one_mul 1).le

theorem le_ℓC {l : ℝ} (hl1 : l ≤ 1) (y : ℝ × ℂ) : l ≤ ℓC l y := by
  have h := taper_mul_le_one y.1 ‖y.2‖
  unfold ℓC
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h)]

theorem ℓC_le_one {l : ℝ} (hl1 : l ≤ 1) (y : ℝ × ℂ) : ℓC l y ≤ 1 := by
  have h := mul_nonneg (taper_nonneg y.1) (taper_nonneg ‖y.2‖)
  unfold ℓC
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) h]

theorem ℓC_of_le {l : ℝ} {y : ℝ × ℂ} (h1 : |y.1| ≤ 3 / 4) (h2 : ‖y.2‖ ≤ 3 / 4) : ℓC l y = l := by
  unfold ℓC
  rw [taper_of_abs_le h1, taper_of_abs_le (by rw [abs_norm]; exact h2)]
  ring

theorem ℓC_of_notMem {l : ℝ} {p : Ambient} (hp : p ∉ solidTorus 1) : ℓC l p.2 = 1 := by
  have h : 1 < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at h
  unfold ℓC
  rcases h with h | h
  · rw [taper_of_le_abs (by linarith : 7 / 8 ≤ |p.2.1|)]; ring
  · rw [taper_of_le_abs (show 7 / 8 ≤ |‖p.2.2‖| by rw [abs_norm]; linarith)]; ring

theorem le_ℓW {l : ℝ} (hl1 : l ≤ 1) (q : Real.Angle × ℝ) : l ≤ ℓW l q := by
  unfold ℓW
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (taper_le_one q.2))]

theorem ℓW_le_one {l : ℝ} (hl1 : l ≤ 1) (q : Real.Angle × ℝ) : ℓW l q ≤ 1 := by
  unfold ℓW
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) (taper_nonneg q.2)]

theorem ℓW_of_le {l : ℝ} {q : Real.Angle × ℝ} (h : |q.2| ≤ 3 / 4) : ℓW l q = l := by
  unfold ℓW; rw [taper_of_abs_le h]; ring

theorem ℓW_of_one_le {l : ℝ} (q : Real.Angle × ℝ) (h : 1 ≤ |q.2|) : ℓW l q = 1 := by
  unfold ℓW; rw [taper_of_le_abs (by linarith)]; ring

/-! ### The iterated fibre contraction -/

section FibreIter

variable {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)

/-- One fibre contraction towards `0` (radius `1`) with factor `ℓW l`. -/
def fibreStep : Ambient ≃ₜ Ambient :=
  fibreContraction 0 (ℓW l) one_pos hl (le_ℓW hl1) (ℓW_le_one hl1) (continuous_ℓW l)

/-- Its iterates. -/
def fibreIter (j : ℕ) : Ambient ≃ₜ Ambient :=
  Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans (fibreStep hl hl1)) j

theorem fibreIter_succ_apply (j : ℕ) (p : Ambient) :
    fibreIter hl hl1 (j + 1) p = fibreStep hl hl1 (fibreIter hl hl1 j p) := rfl

theorem fibreIter_fst (j : ℕ) (p : Ambient) : (fibreIter hl hl1 j p).1 = p.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fibreIter_succ_apply, fibreStep, fibreContraction_fst, ih]

theorem fibreIter_snd_fst (j : ℕ) (p : Ambient) : (fibreIter hl hl1 j p).2.1 = p.2.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fibreIter_succ_apply, fibreStep, fibreContraction_snd_fst, ih]

theorem fibreIter_apply_of_notMem (j : ℕ) {p : Ambient} (hp : p ∉ solidTorus 1) : fibreIter hl hl1 j p = p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fibreIter_succ_apply, ih, fibreStep]
    exact fibreContraction_apply_of_notMem_solidTorus 0 (ℓW l) one_pos hl (le_ℓW hl1) (ℓW_le_one hl1)
      (continuous_ℓW l) (by simp) (fun q hq => ℓW_of_one_le q hq) hp

theorem fibreIter_mem (j : ℕ) {p : Ambient} (hp : p ∈ solidTorus 1) : fibreIter hl hl1 j p ∈ solidTorus 1 := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    rw [fibreIter_succ_apply, fibreStep]
    exact fibreContraction_mem_solidTorus 0 (ℓW l) one_pos hl (le_ℓW hl1) (ℓW_le_one hl1) (continuous_ℓW l)
      (by simp) ih

theorem norm_fibreIter {p : Ambient} (h1 : |p.2.1| ≤ 3 / 4) (h2 : ‖p.2.2‖ ≤ 1 / 2) (j : ℕ) :
    ‖(fibreIter hl hl1 j p).2.2‖ = l ^ j * ‖p.2.2‖ := by
  induction j with
  | zero => simp only [pow_zero, one_mul]; rfl
  | succ j ih =>
    set q := fibreIter hl hl1 j p with hq
    have hq1 : |q.2.1| ≤ 3 / 4 := by rw [hq, fibreIter_snd_fst]; exact h1
    have hq2 : fibreNorm 0 1 q ≤ 1 / 2 := by
      show ‖q.2.2 - 0‖ / 1 ≤ 1 / 2
      rw [sub_zero, div_one, ih]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hl.le hl1)).trans h2
    have := norm_sub_fibreContraction_of_le_half 0 (ℓW l) one_pos hl (le_ℓW hl1) (ℓW_le_one hl1)
      (continuous_ℓW l) hq2
    rw [sub_zero, sub_zero, ℓW_of_le hq1] at this
    rw [fibreIter_succ_apply, ← hq, fibreStep, this, ih, pow_succ]
    ring

end FibreIter

/-! ### The level unclasping move -/

/-- The compression scale `(1/2)^k`. -/
def σk (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem σk_pos (k : ℕ) : 0 < σk k := pow_pos (by norm_num) k
theorem σk_le_one (k : ℕ) : σk k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem one_lt_pi' : (1 : ℝ) < π := by linarith [Real.two_le_pi]

theorem tNorm_zero_one (p : Ambient) : tNorm 0 1 p = ‖p.1‖ := by unfold tNorm; rw [sub_zero, div_one]
theorem lift_zero (p : Ambient) : lift 0 p = p.1.toReal := by unfold lift; rw [sub_zero]

/-- The compression of the clasp arc: `k` iterations of the circle contraction at `θ₀ = 0`, `R₁ = 1`. -/
def levelC (k : ℕ) : Ambient ≃ₜ Ambient :=
  thetaContractionIter 0 (ℓC (1 / 2)) one_pos one_lt_pi' (continuous_ℓC _) (l₀ := 1 / 2) (by norm_num)
    (le_ℓC (by norm_num)) (ℓC_le_one (by norm_num)) k

theorem levelC_snd (k : ℕ) (p : Ambient) : (levelC k p).2 = p.2 := thetaContractionIter_snd _ _ _ _ _ _ _ _ k p

theorem levelC_apply_of_notMem (k : ℕ) {p : Ambient} (hp : p ∉ solidTorus 1) : levelC k p = p :=
  thetaContractionIter_apply_of_eq_one _ _ _ _ _ _ _ _ k (ℓC_of_notMem hp)

/-- On the compressed clasp arc: the point came from the clasp arc and its lift was scaled by `σk k`. -/
theorem levelC_inner {k : ℕ} {p : Ambient} (hp1 : |p.2.1| ≤ 3 / 4) (hp2 : ‖p.2.2‖ ≤ 3 / 4)
    (h : ‖(levelC k p).1‖ ≤ σk k * (3 / 8)) : ‖p.1‖ ≤ 3 / 8 ∧ (levelC k p).1.toReal = σk k * p.1.toReal := by
  have hlp : ℓC (1 / 2) p.2 = 1 / 2 := ℓC_of_le hp1 hp2
  have h1 : tNorm 0 1 p ≤ 3 / 8 :=
    tNorm_le_of_thetaContractionIter 0 (ℓC (1 / 2)) one_pos one_lt_pi' (continuous_ℓC _) (l₀ := 1 / 2)
      (by norm_num) (le_ℓC (by norm_num)) (ℓC_le_one (by norm_num)) hlp (by norm_num) (by norm_num) k
      (by rw [tNorm_zero_one]; exact h)
  have h2 := (lift_thetaContractionIter_of_le_half 0 (ℓC (1 / 2)) one_pos one_lt_pi' (continuous_ℓC _)
    (l₀ := 1 / 2) (by norm_num) (le_ℓC (by norm_num)) (ℓC_le_one (by norm_num)) hlp (h1.trans (by norm_num)) k).1
  rw [tNorm_zero_one] at h1
  rw [lift_zero, lift_zero] at h2
  exact ⟨h1, h2⟩

section Move

variable (k j : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 16)

/-- The lift with the compressed bump. -/
def levelLiftK : Ambient ≃ₜ Ambient := levelLift (compBump (σk_pos k) (σk_le_one k)) s hs.le hs'

/-- The twist: rotation of the level `y₁` by `m · y₁`, `m = -(2π - σk k · 3/4) / s`. -/
def twistK (s : ℝ) : Ambient ≃ₜ Ambient := dehnShear (-(2 * π - σk k * (3 / 4)) / s)

/-- **The level unclasping move** `W^j ∘ T ∘ L ∘ C^k`. -/
def levelMove : Ambient ≃ₜ Ambient :=
  ((levelC k).trans (levelLiftK k hs hs')).trans
    ((twistK k s).trans (fibreIter (l := 1 / 2) (by norm_num) (by norm_num) j))

theorem levelMove_apply (p : Ambient) :
    levelMove k j hs hs' p =
      fibreIter (l := 1 / 2) (by norm_num) (by norm_num) j (twistK k s (levelLiftK k hs hs' (levelC k p))) := rfl

theorem levelLiftK_apply_of_le {q : Ambient} (hq1 : |q.2.1| ≤ 3 / 4) (hq2 : ‖q.2.2‖ ≤ 3 / 4) :
    levelLiftK k hs hs' q = (q.1, (q.2.1 + s * bComp (σk k) q.1 q.2.2, q.2.2)) := by
  unfold levelLiftK
  rw [levelLift_apply, compBump_b_of_le (σk_pos k) (σk_le_one k) (q := (q.1, q.2.2)) hq2, tap_of_abs_le hq1]

theorem levelMove_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus 1) : levelMove k j hs hs' p = p := by
  have hp' : p ∉ solidTorus (7 / 8) := fun h => hp (solidTorus_mono (by norm_num) h)
  rw [levelMove_apply, levelC_apply_of_notMem k hp]
  unfold levelLiftK twistK
  rw [levelLift_apply_of_notMem _ _ _ hp', dehnShear_apply_of_notMem hp']
  exact fibreIter_apply_of_notMem _ _ j hp

theorem levelMove_mem {p : Ambient} (hp : p ∈ solidTorus 1) : levelMove k j hs hs' p ∈ solidTorus 1 := by
  rw [levelMove_apply]
  refine fibreIter_mem _ _ j ?_
  unfold twistK
  rw [dehnShear_mem_solidTorus_iff]
  unfold levelLiftK
  refine levelLift_mem_solidTorus _ _ _ (by norm_num) ?_
  show ‖(levelC k p).2‖ ≤ 1
  rw [levelC_snd]
  exact hp

theorem levelMove_level (p : Ambient) : |(levelMove k j hs hs' p).2.1 - p.2.1| ≤ s := by
  rw [levelMove_apply, fibreIter_snd_fst]
  unfold twistK levelLiftK
  rw [dehnShear_snd]
  have h := abs_levelLift_sub_le (compBump (σk_pos k) (σk_le_one k)) hs.le hs' (levelC k p)
  rwa [show (levelC k p).2.1 = p.2.1 by rw [levelC_snd]] at h

end Move

/-! ### The estimate on the level sets of the tube -/

section Estimate

variable {k : ℕ}

theorem norm_snd_snd_le_of_mem_levelSet {t : ℝ} {p : Ambient} (hp : p ∈ levelSet (levelTube (1 / 64)) t) :
    ‖p.2.2‖ ≤ 17 / 64 := by
  have h := norm_snd_le_of_mem_levelTube hp.1
  have h' : ‖(levelProj p).2‖ = ‖p.2.2‖ := rfl
  linarith

/-- **The key angle computation**: after the compression, the angle minus `(2π - σ · 3/4) · β` lies in a short arc. -/
theorem exists_angle_of_mem_levelSet {t : ℝ} (ht : |t| ≤ 1 / 2) {p : Ambient}
    (hp : p ∈ levelSet (levelTube (1 / 64)) t) :
    ∃ x : ℝ, -(σk k * (3 / 8)) ≤ x ∧ x ≤ σk k * (9 / 8) ∧
      (levelC k p).1 - (((2 * π - σk k * (3 / 4)) * bComp (σk k) (levelC k p).1 p.2.2 : ℝ) : Real.Angle) =
        (x : Real.Angle) := by
  have hσ : 0 < σk k := σk_pos k
  have hσ1 : σk k ≤ 1 := σk_le_one k
  have hD : 2 * π - σk k * (3 / 4) ≠ 0 := (bComp_denom_pos hσ1).ne'
  have hw := norm_snd_snd_le_of_mem_levelSet hp
  have hp1 : |p.2.1| ≤ 3 / 4 := by rw [hp.2]; linarith
  have hp2 : ‖p.2.2‖ ≤ 3 / 4 := by linarith
  rcases le_or_gt ‖(levelC k p).1‖ (σk k * (3 / 8)) with hin | hout
  · obtain ⟨hpn, hlift⟩ := levelC_inner hp1 hp2 hin
    have hβ : bComp (σk k) (levelC k p).1 p.2.2 = bHook p.1.toReal p.2.2 := by
      rw [bComp_of_le _ hin, hlift, mul_div_cancel_left₀ _ hσ.ne']
    have hθ : (levelC k p).1 = ((σk k * p.1.toReal : ℝ) : Real.Angle) := by
      rw [← hlift, Real.Angle.coe_toReal]
    have hu : |p.1.toReal| ≤ 3 / 8 := by rw [← norm_angle_eq_abs_toReal]; exact hpn
    rw [abs_le] at hu
    have hq : (p.1, p.2.2) ∈ levelTube (1 / 64) := hp.1
    rcases bHook_mem_of_mem_levelTube hq hpn with h0 | h1
    · have h0' : bHook p.1.toReal p.2.2 = 0 := h0
      refine ⟨σk k * p.1.toReal, by nlinarith, by nlinarith, ?_⟩
      rw [hβ, h0', mul_zero, Real.Angle.coe_zero, sub_zero, hθ]
    · have h1' : bHook p.1.toReal p.2.2 = 1 := h1
      refine ⟨σk k * p.1.toReal + σk k * (3 / 4), by nlinarith, by nlinarith, ?_⟩
      rw [hβ, h1', mul_one, hθ, ← Real.Angle.coe_sub,
        show σk k * p.1.toReal - (2 * π - σk k * (3 / 4)) = (σk k * p.1.toReal + σk k * (3 / 4)) - 2 * π by ring,
        Real.Angle.coe_sub (σk k * p.1.toReal + σk k * (3 / 4)) (2 * π), Real.Angle.coe_two_pi, sub_zero]
  · refine ⟨σk k * (3 / 8), by nlinarith, by nlinarith, ?_⟩
    rw [bComp_of_lt _ hout]
    rw [show (2 * π - σk k * (3 / 4)) * ((((levelC k p).1 - (π : Real.Angle)).toReal + π - σk k * (3 / 8)) /
        (2 * π - σk k * (3 / 4))) = ((levelC k p).1 - (π : Real.Angle)).toReal + π - σk k * (3 / 8) by
      rw [mul_comm]; exact div_mul_cancel₀ _ hD]
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_toReal]
    abel

variable {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 16) (j : ℕ)
include hs hs'

theorem levelMove_fst_of_mem {t : ℝ} (ht : |t| ≤ 1 / 2) {p : Ambient} (hp : p ∈ levelSet (levelTube (1 / 64)) t) :
    (levelMove k j hs hs' p).1 =
      ((levelC k p).1 - (((2 * π - σk k * (3 / 4)) * bComp (σk k) (levelC k p).1 p.2.2 : ℝ) : Real.Angle)) +
        ((-(2 * π - σk k * (3 / 4)) / s * t : ℝ) : Real.Angle) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hw := norm_snd_snd_le_of_mem_levelSet hp
  have hq₁ : (levelC k p).2 = p.2 := levelC_snd k p
  have h1 : |(levelC k p).2.1| ≤ 3 / 4 := by rw [hq₁, hp.2]; linarith
  have h2 : ‖(levelC k p).2.2‖ ≤ 3 / 4 := by rw [hq₁]; linarith
  have hβ0 := bComp_nonneg (σk_le_one k) (levelC k p).1 p.2.2
  have hβ1 := bComp_le_one (σk_le_one k) (levelC k p).1 p.2.2
  rw [levelMove_apply, fibreIter_fst, levelLiftK_apply_of_le k hs hs' h1 h2]
  unfold twistK
  rw [dehnShear_apply_of_le]
  · simp only [hq₁, hp.2]
    rw [show -(2 * π - σk k * (3 / 4)) / s * (t + s * bComp (σk k) (levelC k p).1 p.2.2) =
        -((2 * π - σk k * (3 / 4)) * bComp (σk k) (levelC k p).1 p.2.2) + -(2 * π - σk k * (3 / 4)) / s * t by
      field_simp; ring]
    rw [Real.Angle.coe_add, Real.Angle.coe_neg]
    abel
  · show |(levelC k p).2.1 + s * bComp (σk k) (levelC k p).1 (levelC k p).2.2| ≤ 3 / 4
    rw [hq₁, hp.2]
    rw [abs_le] at ht ⊢
    constructor <;> nlinarith
  · exact h2

theorem levelMove_norm_of_mem {t : ℝ} (ht : |t| ≤ 1 / 2) {p : Ambient}
    (hp : p ∈ levelSet (levelTube (1 / 64)) t) : ‖(levelMove k j hs hs' p).2.2‖ ≤ (1 / 2) ^ j * (17 / 64) := by
  have hw := norm_snd_snd_le_of_mem_levelSet hp
  have hq₁ : (levelC k p).2 = p.2 := levelC_snd k p
  have h1 : |(levelC k p).2.1| ≤ 3 / 4 := by rw [hq₁, hp.2]; linarith
  have h2 : ‖(levelC k p).2.2‖ ≤ 3 / 4 := by rw [hq₁]; linarith
  have hβ0 := bComp_nonneg (σk_le_one k) (levelC k p).1 p.2.2
  have hβ1 := bComp_le_one (σk_le_one k) (levelC k p).1 p.2.2
  rw [levelMove_apply]
  set q₃ := twistK k s (levelLiftK k hs hs' (levelC k p)) with hq₃
  have hq₃2 : q₃.2 = (t + s * bComp (σk k) (levelC k p).1 p.2.2, p.2.2) := by
    rw [hq₃, levelLiftK_apply_of_le k hs hs' h1 h2]
    unfold twistK
    rw [dehnShear_snd]
    simp only [hq₁, hp.2]
  have hl3 : |q₃.2.1| ≤ 3 / 4 := by
    rw [hq₃2]
    rw [abs_le] at ht ⊢
    constructor <;> nlinarith
  have hn3 : ‖q₃.2.2‖ ≤ 1 / 2 := by rw [hq₃2]; linarith
  rw [norm_fibreIter (l := 1 / 2) (by norm_num) (by norm_num) hl3 hn3 j, hq₃2]
  exact mul_le_mul_of_nonneg_left hw (pow_nonneg (by norm_num) _)

/-- Two points of one level set of the tube end `max (σk k · 3/2) ((1/2)^j · 17/32)`-close. -/
theorem dist_levelMove_le {t : ℝ} (ht : |t| ≤ 1 / 2) {p p' : Ambient} (hp : p ∈ levelSet (levelTube (1 / 64)) t)
    (hp' : p' ∈ levelSet (levelTube (1 / 64)) t) :
    dist (levelProj (levelMove k j hs hs' p)) (levelProj (levelMove k j hs hs' p')) ≤
      max (σk k * (3 / 2)) ((1 / 2) ^ j * (17 / 32)) := by
  obtain ⟨x, hx1, hx2, hx⟩ := exists_angle_of_mem_levelSet (k := k) ht hp
  obtain ⟨x', hx1', hx2', hx'⟩ := exists_angle_of_mem_levelSet (k := k) ht hp'
  have hf := levelMove_fst_of_mem (k := k) hs hs' j ht hp
  have hf' := levelMove_fst_of_mem (k := k) hs hs' j ht hp'
  rw [hx] at hf
  rw [hx'] at hf'
  have hn := levelMove_norm_of_mem (k := k) hs hs' j ht hp
  have hn' := levelMove_norm_of_mem (k := k) hs hs' j ht hp'
  rw [Prod.dist_eq]
  refine max_le_max ?_ ?_
  · show dist (levelMove k j hs hs' p).1 (levelMove k j hs hs' p').1 ≤ σk k * (3 / 2)
    have hxx : |x - x'| ≤ σk k * (3 / 2) := by rw [abs_le]; constructor <;> linarith
    have hσ1 := σk_le_one k
    rw [hf, hf', dist_eq_norm, add_sub_add_right_eq_sub, ← Real.Angle.coe_sub,
      norm_angle_coe (hxx.trans (by linarith [Real.two_le_pi]))]
    exact hxx
  · show dist (levelMove k j hs hs' p).2.2 (levelMove k j hs hs' p').2.2 ≤ (1 / 2) ^ j * (17 / 32)
    rw [dist_eq_norm]
    calc _ ≤ ‖(levelMove k j hs hs' p).2.2‖ + ‖(levelMove k j hs hs' p').2.2‖ := _root_.norm_sub_le _ _
      _ ≤ (1 / 2) ^ j * (17 / 64) + (1 / 2) ^ j * (17 / 64) := add_le_add hn hn'
      _ = (1 / 2) ^ j * (17 / 32) := by ring

end Estimate

/-! ### The level move data of the standard level-clasped loop -/

/-- **The level unclasping**: for every level tolerance `s` and every `ρ`, an explicit homeomorphism of the model,
supported in `solidTorus 1`, moving levels by at most `s`, making each level set of the `1/64`-tube `ρ`-small. -/
theorem exists_levelMove {s : ℝ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : Ambient ≃ₜ Ambient, (∀ p, p ∉ solidTorus 1 → h p = p) ∧ (∀ p ∈ solidTorus 1, h p ∈ solidTorus 1) ∧
      (∀ p, |(h p).2.1 - p.2.1| ≤ s) ∧
      ∀ t : ℝ, |t| ≤ 1 / 2 → ∀ p ∈ levelSet (levelTube (1 / 64)) t, ∀ p' ∈ levelSet (levelTube (1 / 64)) t,
        dist (levelProj (h p)) (levelProj (h p')) < ρ := by
  set s' := min s (1 / 16) with hs'def
  have hs'0 : 0 < s' := lt_min hs (by norm_num)
  have hs'1 : s' ≤ 1 / 16 := min_le_right _ _
  have hs's : s' ≤ s := min_le_left _ _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hρ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨levelMove k j hs'0 hs'1, fun p hp => levelMove_apply_of_notMem k j hs'0 hs'1 hp,
    fun p hp => levelMove_mem k j hs'0 hs'1 hp, fun p => (levelMove_level k j hs'0 hs'1 p).trans hs's, ?_⟩
  intro t ht p hp p' hp'
  refine (dist_levelMove_le (k := k) hs'0 hs'1 j ht hp hp').trans_lt (max_lt ?_ ?_)
  · have : σk k < ρ / 2 := hk
    linarith
  · have h17 : (1 / 2 : ℝ) ^ j * (17 / 32) ≤ (1 / 2) ^ j :=
      mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
    linarith

/-- **The standard level move data**: the `r`-tubes around the standard level-clasped loop, with the level
unclasping move at radius `1/64`. -/
def standardLevelMoveData : LevelMoveData where
  tube := levelTube
  tube_mono h := levelTube_mono h
  tube_norm hr q hq := (norm_snd_le_of_mem_levelTube hq).trans (by linarith)
  move _ hs := ⟨1 / 64, by norm_num, by norm_num, fun _ hρ => exists_levelMove hs hρ⟩

/-- The same move data with the tube radius fixed at `1/64` (the form used by self-similar stage sequences, where
every stage is the `1/64`-tube in the chart of the previous one). -/
def fixedLevelMoveData : LevelMoveData where
  tube _ := levelTube (1 / 64)
  tube_mono _ := Subset.rfl
  tube_norm _ q hq := (norm_snd_le_of_mem_levelTube hq).trans (by norm_num)
  move _ hs := ⟨1 / 64, by norm_num, by norm_num, fun _ hρ => exists_levelMove hs hρ⟩

/-- **Theorem 7.4, chart form for the standard level-clasped tube.** If every nontrivial fibre of `f` lies, at every
stage, in a charted level set of the `1/64`-tube around the standard level-clasped loop, the stage charts are
pairwise disjoint on the model torus, vertically equicontinuous uniformly in the stage, and thin slabs of deep stages
are `f`-small, then `f` is approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_standardLevelStages {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) {n : ℕ → ℕ}
    (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X) (hsrc : ∀ k m, solidTorus 1 ⊆ (φ k m).source)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 1) (φ k m' '' solidTorus 1))
    (hcomp : ∀ k y, (f ⁻¹' {y}).Nontrivial →
      ∃ m, ∃ t : ℝ, |t| ≤ 1 / 2 ∧ f ⁻¹' {y} ⊆ φ k m '' levelSet (levelTube (1 / 64)) t)
    (hvert : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
      p.1 = q.1 → p.2.2 = q.2.2 → |p.2.1 - q.2.1| ≤ s → dist (φ k m p) (φ k m q) < ε)
    (hslab : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ K : ℕ, ∀ k, K ≤ k → ∀ m, ∀ p ∈ solidTorus 1,
      ∀ q ∈ solidTorus 1, |p.2.1 - q.2.1| ≤ s → dist (f (φ k m p)) (f (φ k m q)) < ε) :
    NearHomeomorphism f :=
  nearHomeomorphism_of_levelWhiteheadStages fixedLevelMoveData hf hsurj φ hsrc hdisj (r := fun k => (1 / 2 : ℝ) ^ k)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hcomp hvert hslab

end Poincare4D.BingShrinking.Whitehead
