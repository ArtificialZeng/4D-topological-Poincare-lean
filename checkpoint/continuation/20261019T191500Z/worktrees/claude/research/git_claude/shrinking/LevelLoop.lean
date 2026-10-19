import LevelMoves

/-!
# The standard level-clasped loop (Freedman Theorem 7.4, level model)

A Whitehead curve in the 3-dimensional level `Real.Angle × ℂ` (the solid torus `S¹ × D²` of Theorem 7.4): two
strands at `w = ±1/4` running the long way round the circle (`|θ| ∈ [3/8, π]`), hook A continuing them at `w = ±1/4`
over `θ ∈ [-3/8, 1/8]` with crossbar at `θ = 1/8` along the real segment, hook B at `w = ±i/4` over
`θ ∈ [-1/8, 3/8]` with crossbar at `θ = -1/8` along the imaginary segment, and two connectors at `θ = 3/8` joining
hook B to the strands. The crossbar of each hook pierces the spanning rectangle of the other (at `(1/8, 0)` and
`(-1/8, 0)`): the clasp. `levelTube r` is the closed `r`-neighbourhood of the loop.

`bHook` is an explicit continuous function on the clasp arc `|θ| ≤ 3/8` which is `1` near hook A and `0` near hook B
and the connectors, `1` at `θ = -3/8` and `0` at `θ = 3/8`; it is the clasp part of the lift bump of the level
unclasping (`LevelUnclasp`), where its values `0`/`1` decide which hook is lifted. The main result
`bHook_mem_of_mem_levelTube` says that on the `1/64`-tube it takes only the values `0` and `1`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### The loop and its tube -/

/-- A point of the 3-dimensional level. -/
def lpt (t : ℝ) (w : ℂ) : Real.Angle × ℂ := ((t : Real.Angle), w)

/-- The fibre points `1/4` and `i/4`. -/
def lq : ℂ := ((1 / 4 : ℝ) : ℂ)
def liq : ℂ := ((1 / 4 : ℝ) : ℂ) * Complex.I

/-- Strand pieces at fibre point `w`: `θ ∈ [3/8, π]` and `θ ∈ [-π, -3/8]`. -/
def lStrandR (w : ℂ) : Set (Real.Angle × ℂ) := (fun t => lpt t w) '' Icc (3 / 8) π
def lStrandL (w : ℂ) : Set (Real.Angle × ℂ) := (fun t => lpt t w) '' Icc (-π) (-(3 / 8))
/-- Hook A: legs over `θ ∈ [-3/8, 1/8]`, crossbar at `θ = 1/8` along the real segment `[-1/4, 1/4]`. -/
def lHookALeg (w : ℂ) : Set (Real.Angle × ℂ) := (fun t => lpt t w) '' Icc (-(3 / 8)) (1 / 8)
def lHookABar : Set (Real.Angle × ℂ) := (fun s : ℝ => lpt (1 / 8) (s : ℂ)) '' Icc (-(1 / 4)) (1 / 4)
/-- Hook B: legs over `θ ∈ [-1/8, 3/8]`, crossbar at `θ = -1/8` along the imaginary segment. -/
def lHookBLeg (w : ℂ) : Set (Real.Angle × ℂ) := (fun t => lpt t w) '' Icc (-(1 / 8)) (3 / 8)
def lHookBBar : Set (Real.Angle × ℂ) :=
  (fun s : ℝ => lpt (-(1 / 8)) ((s : ℂ) * Complex.I)) '' Icc (-(1 / 4)) (1 / 4)
/-- Connector at `θ = 3/8` from `w₀` to `w₁`. -/
def lConn (w₀ w₁ : ℂ) : Set (Real.Angle × ℂ) := (fun s : ℝ => lpt (3 / 8) ((1 - s) • w₀ + s • w₁)) '' Icc 0 1

/-- **The standard level-clasped Whitehead loop.** -/
def levelLoop : Set (Real.Angle × ℂ) :=
  lStrandR lq ∪ lStrandR (-lq) ∪ lStrandL lq ∪ lStrandL (-lq) ∪ lHookALeg lq ∪ lHookALeg (-lq) ∪ lHookABar ∪
    lHookBLeg liq ∪ lHookBLeg (-liq) ∪ lHookBBar ∪ lConn liq lq ∪ lConn (-liq) (-lq)

/-- The closed `r`-neighbourhood of the loop. -/
def levelTube (r : ℝ) : Set (Real.Angle × ℂ) := ⋃ x ∈ levelLoop, closedBall x r

theorem levelTube_mono {r r' : ℝ} (h : r ≤ r') : levelTube r ⊆ levelTube r' := by
  intro q hq
  simp only [levelTube, mem_iUnion] at hq ⊢
  obtain ⟨x, hx, hqx⟩ := hq
  exact ⟨x, hx, closedBall_subset_closedBall h hqx⟩

theorem norm_lq : ‖lq‖ = 1 / 4 := by rw [lq, Complex.norm_real, Real.norm_eq_abs]; norm_num
theorem norm_liq : ‖liq‖ = 1 / 4 := by
  rw [liq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Every point of the loop has fibre norm at most `1/4`. -/
theorem norm_snd_le_of_mem_levelLoop {x : Real.Angle × ℂ} (hx : x ∈ levelLoop) : ‖x.2‖ ≤ 1 / 4 := by
  have hconn : ∀ {w₀ w₁ : ℂ}, ‖w₀‖ = 1 / 4 → ‖w₁‖ = 1 / 4 → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(1 - s) • w₀ + s • w₁‖ ≤ 1 / 4 := by
    intro w₀ w₁ h₀ h₁ s hs
    calc ‖(1 - s) • w₀ + s • w₁‖ ≤ ‖(1 - s) • w₀‖ + ‖s • w₁‖ := norm_add_le _ _
      _ = (1 - s) * (1 / 4) + s * (1 / 4) := by
        rw [norm_smul, norm_smul, h₀, h₁, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1,
          abs_of_nonneg (by linarith [hs.2])]
      _ = 1 / 4 := by ring
  have hbar : ∀ s ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ‖(s : ℂ)‖ ≤ 1 / 4 := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hs.1, hs.2⟩
  simp only [levelLoop, lStrandR, lStrandL, lHookALeg, lHookABar, lHookBLeg, lHookBBar, lConn, mem_union,
    mem_image, or_assoc] at hx
  rcases hx with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨s, hs, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  all_goals simp only [lpt]
  · exact norm_lq.le
  · rw [norm_neg]; exact norm_lq.le
  · exact norm_lq.le
  · rw [norm_neg]; exact norm_lq.le
  · exact norm_lq.le
  · rw [norm_neg]; exact norm_lq.le
  · exact hbar s hs
  · exact norm_liq.le
  · rw [norm_neg]; exact norm_liq.le
  · rw [norm_mul, Complex.norm_I, mul_one]; exact hbar s hs
  · exact hconn norm_liq norm_lq s hs
  · exact hconn (by rw [norm_neg, norm_liq]) (by rw [norm_neg, norm_lq]) s hs

/-- Points of the `r`-tube have fibre norm at most `1/4 + r`. -/
theorem norm_snd_le_of_mem_levelTube {r : ℝ} {q : Real.Angle × ℂ} (hq : q ∈ levelTube r) :
    ‖q.2‖ ≤ 1 / 4 + r := by
  simp only [levelTube, mem_iUnion] at hq
  obtain ⟨x, hx, hqx⟩ := hq
  have h1 : ‖q.2 - x.2‖ ≤ r := by
    have := (mem_closedBall.1 hqx)
    rw [Prod.dist_eq, max_le_iff] at this
    rw [← dist_eq_norm]
    exact this.2
  calc ‖q.2‖ = ‖x.2 + (q.2 - x.2)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x.2‖ + ‖q.2 - x.2‖ := norm_add_le _ _
    _ ≤ 1 / 4 + r := add_le_add (norm_snd_le_of_mem_levelLoop hx) h1

/-! ### The hook bump -/

/-- Clamping to `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem continuous_clamp01 : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _
theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem clamp01_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
theorem clamp01_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_left h, max_eq_right zero_le_one]

/-- Right switch: `0` for `u ≤ 1/4`, `1` for `u ≥ 11/32`. -/
def sigR (u : ℝ) : ℝ := clamp01 ((u - 1 / 4) * (32 / 3))
/-- Left switch: `0` for `u ≥ -1/4`, `1` for `u ≤ -11/32`. -/
def sigL (u : ℝ) : ℝ := clamp01 ((-(1 / 4) - u) * (32 / 3))
/-- The separating function: positive near hook A, negative near hook B. -/
def fH (u : ℝ) (w : ℂ) : ℝ := u + 4 * (|w.re| - |w.im|)
/-- **The hook bump** on the clasp arc. -/
def bHook (u : ℝ) (w : ℂ) : ℝ := min (1 - sigR u) (max (sigL u) (clamp01 (1 / 2 + fH u w * (32 / 3))))

theorem continuous_bHook : Continuous fun p : ℝ × ℂ => bHook p.1 p.2 := by
  unfold bHook sigR sigL fH
  refine (continuous_const.sub (continuous_clamp01.comp ?_)).min
    ((continuous_clamp01.comp ?_).max (continuous_clamp01.comp ?_))
  · exact (continuous_fst.sub continuous_const).mul continuous_const
  · exact (continuous_const.sub continuous_fst).mul continuous_const
  · exact continuous_const.add ((continuous_fst.add (continuous_const.mul
      ((Complex.continuous_re.comp continuous_snd).abs.sub (Complex.continuous_im.comp continuous_snd).abs))).mul
      continuous_const)

theorem bHook_nonneg (u : ℝ) (w : ℂ) : 0 ≤ bHook u w :=
  le_min (by unfold sigR; linarith [clamp01_le_one ((u - 1 / 4) * (32 / 3))])
    (le_max_of_le_left (clamp01_nonneg _))

theorem bHook_le_one (u : ℝ) (w : ℂ) : bHook u w ≤ 1 :=
  (min_le_left _ _).trans (by unfold sigR; linarith [clamp01_nonneg ((u - 1 / 4) * (32 / 3))])

theorem bHook_eq_zero_of_le {u : ℝ} (w : ℂ) (h : 11 / 32 ≤ u) : bHook u w = 0 := by
  have hR : sigR u = 1 := clamp01_of_one_le (by linarith)
  unfold bHook
  rw [hR, sub_self]
  exact min_eq_left (le_max_of_le_left (clamp01_nonneg _))

theorem bHook_eq_one_of_le {u : ℝ} (w : ℂ) (h : u ≤ -(11 / 32)) : bHook u w = 1 := by
  have hR : sigR u = 0 := clamp01_of_nonpos (by linarith)
  have hL : sigL u = 1 := clamp01_of_one_le (by linarith)
  unfold bHook
  rw [hR, hL, sub_zero, max_eq_left (clamp01_le_one _), min_self]

theorem bHook_eq_one_of_fH {u : ℝ} {w : ℂ} (hu : u ≤ 1 / 4) (hf : 3 / 64 ≤ fH u w) : bHook u w = 1 := by
  have hR : sigR u = 0 := clamp01_of_nonpos (by linarith)
  have hC : clamp01 (1 / 2 + fH u w * (32 / 3)) = 1 := clamp01_of_one_le (by linarith)
  unfold bHook
  rw [hR, hC, sub_zero, max_eq_right (show sigL u ≤ 1 from clamp01_le_one _), min_self]

theorem bHook_eq_zero_of_fH {u : ℝ} {w : ℂ} (hu : -(1 / 4) ≤ u) (hf : fH u w ≤ -(3 / 64)) : bHook u w = 0 := by
  have hL : sigL u = 0 := clamp01_of_nonpos (by linarith)
  have hC : clamp01 (1 / 2 + fH u w * (32 / 3)) = 0 := clamp01_of_nonpos (by linarith)
  unfold bHook
  rw [hL, hC, max_self]
  exact min_eq_right (by unfold sigR; linarith [clamp01_le_one ((u - 1 / 4) * (32 / 3))])

/-! ### Points of the tube over the clasp arc -/

theorem dist_lpt_le {q : Real.Angle × ℂ} {t r : ℝ} {w : ℂ} (h : dist q (lpt t w) ≤ r) :
    ‖q.1 - (t : Real.Angle)‖ ≤ r ∧ ‖q.2 - w‖ ≤ r := by
  rw [Prod.dist_eq, max_le_iff] at h
  exact ⟨by rw [← dist_eq_norm]; exact h.1, by rw [← dist_eq_norm]; exact h.2⟩

theorem abs_toReal_sub_le {θ : Real.Angle} {t r : ℝ} (hθ : ‖θ‖ ≤ 3 / 8) (ht : |t| ≤ 3 / 8)
    (h : ‖θ - (t : Real.Angle)‖ ≤ r) : |θ.toReal - t| ≤ r := by
  have hu : |θ.toReal| ≤ 3 / 8 := by rw [← norm_angle_eq_abs_toReal]; exact hθ
  have hle : |θ.toReal - t| ≤ π := by
    rw [abs_le] at hu ht ⊢
    constructor <;> linarith [Real.two_le_pi]
  rw [← norm_angle_coe hle, Real.Angle.coe_sub, Real.Angle.coe_toReal]
  exact h

theorem le_abs_toReal_of_strand {θ : Real.Angle} {t r : ℝ} (ht1 : 3 / 8 ≤ |t|) (ht2 : |t| ≤ π)
    (h : ‖θ - (t : Real.Angle)‖ ≤ r) : 3 / 8 - r ≤ |θ.toReal| := by
  have h1 : ‖(t : Real.Angle)‖ = |t| := norm_angle_coe ht2
  have h2 : ‖(t : Real.Angle)‖ - ‖θ‖ ≤ ‖(t : Real.Angle) - θ‖ := norm_sub_norm_le _ _
  rw [norm_sub_rev] at h2
  rw [← norm_angle_eq_abs_toReal]
  linarith

theorem re_im_le {z w : ℂ} {r : ℝ} (h : ‖z - w‖ ≤ r) : |z.re - w.re| ≤ r ∧ |z.im - w.im| ≤ r :=
  ⟨by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h,
    by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h⟩

theorem bHook_of_strand {q : Real.Angle × ℂ} {t : ℝ} (ht1 : 3 / 8 ≤ |t|) (ht2 : |t| ≤ π) {w : ℂ}
    (hd : dist q (lpt t w) ≤ 1 / 64) : bHook q.1.toReal q.2 = 0 ∨ bHook q.1.toReal q.2 = 1 := by
  have hu := le_abs_toReal_of_strand ht1 ht2 (dist_lpt_le hd).1
  rcases le_or_gt 0 q.1.toReal with h0 | h0
  · left; rw [abs_of_nonneg h0] at hu; exact bHook_eq_zero_of_le _ (by linarith)
  · right; rw [abs_of_neg h0] at hu; exact bHook_eq_one_of_le _ (by linarith)

theorem bHook_of_hookALeg {q : Real.Angle × ℂ} (hq : ‖q.1‖ ≤ 3 / 8) {t : ℝ} (ht1 : -(3 / 8) ≤ t)
    (ht2 : t ≤ 1 / 8) {w : ℂ} (hwre : |w.re| = 1 / 4) (hwim : w.im = 0) (hd : dist q (lpt t w) ≤ 1 / 64) :
    bHook q.1.toReal q.2 = 1 := by
  obtain ⟨h1, h2⟩ := dist_lpt_le hd
  have hut := abs_toReal_sub_le hq (abs_le.2 ⟨ht1, by linarith⟩) h1
  have hu : |q.1.toReal| ≤ 3 / 8 := by rw [← norm_angle_eq_abs_toReal]; exact hq
  obtain ⟨hre, him⟩ := re_im_le h2
  rw [hwim, sub_zero] at him
  have hre' : 15 / 64 ≤ |q.2.re| := by
    have := abs_sub_abs_le_abs_sub w.re q.2.re
    rw [abs_sub_comm w.re] at this
    linarith
  rw [abs_le] at hut hu
  refine bHook_eq_one_of_fH (by linarith) ?_
  unfold fH
  linarith

theorem bHook_of_hookBLeg {q : Real.Angle × ℂ} (hq : ‖q.1‖ ≤ 3 / 8) {t : ℝ} (ht1 : -(1 / 8) ≤ t)
    (ht2 : t ≤ 3 / 8) {w : ℂ} (hwre : w.re = 0) (hwim : |w.im| = 1 / 4) (hd : dist q (lpt t w) ≤ 1 / 64) :
    bHook q.1.toReal q.2 = 0 := by
  obtain ⟨h1, h2⟩ := dist_lpt_le hd
  have hut := abs_toReal_sub_le hq (abs_le.2 ⟨by linarith, ht2⟩) h1
  have hu : |q.1.toReal| ≤ 3 / 8 := by rw [← norm_angle_eq_abs_toReal]; exact hq
  obtain ⟨hre, him⟩ := re_im_le h2
  rw [hwre, sub_zero] at hre
  have him' : 15 / 64 ≤ |q.2.im| := by
    have := abs_sub_abs_le_abs_sub w.im q.2.im
    rw [abs_sub_comm w.im] at this
    linarith
  rw [abs_le] at hut hu
  refine bHook_eq_zero_of_fH (by linarith) ?_
  unfold fH
  linarith

theorem bHook_of_hookABar {q : Real.Angle × ℂ} (hq : ‖q.1‖ ≤ 3 / 8) {s : ℝ}
    (hd : dist q (lpt (1 / 8) (s : ℂ)) ≤ 1 / 64) : bHook q.1.toReal q.2 = 1 := by
  obtain ⟨h1, h2⟩ := dist_lpt_le hd
  have hut := abs_toReal_sub_le hq ((abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)).le.trans (by norm_num)) h1
  obtain ⟨-, him⟩ := re_im_le h2
  rw [Complex.ofReal_im, sub_zero] at him
  rw [abs_le] at hut
  refine bHook_eq_one_of_fH (by linarith) ?_
  unfold fH
  linarith [abs_nonneg q.2.re]

theorem bHook_of_hookBBar {q : Real.Angle × ℂ} (hq : ‖q.1‖ ≤ 3 / 8) {s : ℝ}
    (hd : dist q (lpt (-(1 / 8)) ((s : ℂ) * Complex.I)) ≤ 1 / 64) : bHook q.1.toReal q.2 = 0 := by
  obtain ⟨h1, h2⟩ := dist_lpt_le hd
  have hut := abs_toReal_sub_le hq
    (by rw [abs_neg]; exact (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)).le.trans (by norm_num)) h1
  obtain ⟨hre, -⟩ := re_im_le h2
  rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero] at hre
  rw [abs_le] at hut
  refine bHook_eq_zero_of_fH (by linarith) ?_
  unfold fH
  linarith [abs_nonneg q.2.im]

theorem bHook_of_conn {q : Real.Angle × ℂ} (hq : ‖q.1‖ ≤ 3 / 8) {w : ℂ} (hd : dist q (lpt (3 / 8) w) ≤ 1 / 64) :
    bHook q.1.toReal q.2 = 0 := by
  have hut := abs_toReal_sub_le hq (abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)).le (dist_lpt_le hd).1
  rw [abs_le] at hut
  exact bHook_eq_zero_of_le _ (by linarith)

/-- **On the `1/64`-tube over the clasp arc the hook bump takes only the values `0` and `1`.** -/
theorem bHook_mem_of_mem_levelTube {q : Real.Angle × ℂ} (hq : q ∈ levelTube (1 / 64)) (hq1 : ‖q.1‖ ≤ 3 / 8) :
    bHook q.1.toReal q.2 = 0 ∨ bHook q.1.toReal q.2 = 1 := by
  simp only [levelTube, mem_iUnion] at hq
  obtain ⟨x, hx, hqx⟩ := hq
  have hd : dist q x ≤ 1 / 64 := mem_closedBall.1 hqx
  simp only [levelLoop, lStrandR, lStrandL, lHookALeg, lHookABar, lHookBLeg, lHookBBar, lConn, mem_union,
    mem_image, or_assoc] at hx
  rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ |
    ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · have h0 : 0 < t := by linarith [ht.1]
    exact bHook_of_strand (by rw [abs_of_pos h0]; exact ht.1) (by rw [abs_of_pos h0]; exact ht.2) hd
  · have h0 : 0 < t := by linarith [ht.1]
    exact bHook_of_strand (by rw [abs_of_pos h0]; exact ht.1) (by rw [abs_of_pos h0]; exact ht.2) hd
  · have h0 : t < 0 := by linarith [ht.2]
    exact bHook_of_strand (by rw [abs_of_neg h0]; linarith [ht.2]) (by rw [abs_of_neg h0]; linarith [ht.1]) hd
  · have h0 : t < 0 := by linarith [ht.2]
    exact bHook_of_strand (by rw [abs_of_neg h0]; linarith [ht.2]) (by rw [abs_of_neg h0]; linarith [ht.1]) hd
  · right; exact bHook_of_hookALeg hq1 ht.1 ht.2 (by simp [lq]) (by simp [lq]) hd
  · right; exact bHook_of_hookALeg hq1 ht.1 ht.2 (by simp [lq]) (by simp [lq]) hd
  · right; exact bHook_of_hookABar hq1 hd
  · left; exact bHook_of_hookBLeg hq1 ht.1 ht.2 (by simp [liq]) (by simp [liq]) hd
  · left; exact bHook_of_hookBLeg hq1 ht.1 ht.2 (by simp [liq]) (by simp [liq]) hd
  · left; exact bHook_of_hookBBar hq1 hd
  · left; exact bHook_of_conn hq1 hd
  · left; exact bHook_of_conn hq1 hd

end Poincare4D.BingShrinking.Whitehead
