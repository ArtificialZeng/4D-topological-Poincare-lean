import RadialPL

/-!
# The radial map of Freedman's Lemma 7.1 on one cone line

Freedman 1982, §7, pp. 418–419. Levels `V_1 ⊆ ⋯ ⊆ V_n` with radius functions `r 1 < ⋯ < r n < 1`, balls
`B_j` of radius `j/n`. On the cone line over `z`, `g` is piecewise linear with breakpoints
`b j = min (max (r j) (j/n)) (r n)` mapped to `c j = min (j/n) (r n)`, and the identity beyond `r n`
(so `g` is fixed off `V_n` and carries `V_j ∪ B_j` onto `B_j` for the active levels). This file
verifies the `PLData` axioms for these breakpoints and proves the two radial estimates used in the
proof: Freedman's Claim (a point of `B_m ∖ V_m` is moved radially by less than `1/n`) and the
pair estimate `pl t' - pl t ≤ |t' - t| + 2/n` for two points of one element of the decomposition.
Everything here is about a fixed direction; the radius functions `r j` are the values at that
direction, so `r : ℕ → ℝ`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Finset Function PL

/-- Fixed-top breakpoints `a j = max (r j) (j/n)` (and `a 0 = 0`). -/
def levelA (n : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ := max (r j) ((j : ℝ) / n)

/-- Breakpoints of Freedman's `g`: the fixed-top breakpoints cut off at the top level `r n`. -/
def levelB (n : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ := min (levelA n r j) (r n)

/-- Values of Freedman's `g` at the breakpoints: the ball radii `j/n` cut off at `r n`. -/
def levelC (n : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ := min ((j : ℝ) / n) (r n)

/-- Hypotheses on the radius values at one direction: `0 < r 1 < ⋯ < r n < 1`. -/
structure LevelData (n : ℕ) (r : ℕ → ℝ) : Prop where
  one_le : 1 ≤ n
  zero : r 0 = 0
  pos : 0 < r 1
  step : ∀ j, 1 ≤ j → j < n → r j < r (j + 1)
  lt_one : r n < 1

variable {n : ℕ} {r : ℕ → ℝ}

namespace LevelData

theorem n_pos (h : LevelData n r) : (0 : ℝ) < n := by exact_mod_cast h.one_le

theorem mono (h : LevelData n r) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : r i ≤ r j := by
  induction hij with
  | refl => exact le_rfl
  | @step k hle ih =>
    have hle' : i ≤ k := hle
    exact (ih (by omega)).trans (h.step k (by omega) (by omega)).le

theorem pos' (h : LevelData n r) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < r j :=
  h.pos.trans_le (h.mono le_rfl hj1 hjn)

theorem lt_top (h : LevelData n r) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) : r j < r n := by
  calc r j ≤ r (n - 1) := h.mono hj1 (by omega) (by omega)
    _ < r (n - 1 + 1) := h.step _ (by omega) (by omega)
    _ = r n := by congr 1; omega

theorem top_pos (h : LevelData n r) : 0 < r n := h.pos' h.one_le le_rfl

end LevelData

theorem levelA_zero (h : LevelData n r) : levelA n r 0 = 0 := by
  simp [levelA, h.zero]

theorem levelA_of_pos (r : ℕ → ℝ) {j : ℕ} (_hj : 0 < j) :
    levelA n r j = max (r j) ((j : ℝ) / n) := rfl

theorem levelA_ge (r : ℕ → ℝ) (j : ℕ) : (j : ℝ) / n ≤ levelA n r j := le_max_right _ _

theorem levelA_lt_succ (h : LevelData n r) {j : ℕ} (hj : j < n) : levelA n r j < levelA n r (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · show levelA n r 0 < levelA n r 1
    rw [levelA_zero h, levelA_of_pos r one_pos]
    exact lt_max_of_lt_left h.pos
  · rw [levelA_of_pos r hj0, levelA_of_pos r (by omega)]
    refine max_lt_max (h.step j hj0 hj) ?_
    have : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
    exact div_lt_div_of_pos_right this h.n_pos

theorem levelA_mono (h : LevelData n r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    levelA n r i ≤ levelA n r j := by
  induction hij with
  | refl => exact le_rfl
  | @step k hle ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (levelA_lt_succ h (j := k) hj).le

theorem levelA_top (h : LevelData n r) : levelA n r n = 1 := by
  rw [levelA_of_pos r h.one_le, div_self h.n_pos.ne', max_eq_right h.lt_one.le]

theorem levelA_lt_top (h : LevelData n r) {j : ℕ} (hj : j < n) (hjn : (j : ℝ) / n < r n) :
    levelA n r j < r n := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [levelA_zero h]; exact h.top_pos
  · rw [levelA_of_pos r hj0]; exact max_lt (h.lt_top hj0 hj) hjn

theorem levelB_top (h : LevelData n r) : levelB n r n = r n := by
  rw [levelB, levelA_top h]; exact min_eq_right h.lt_one.le

theorem levelC_top (h : LevelData n r) : levelC n r n = r n := by
  rw [levelC, div_self h.n_pos.ne']; exact min_eq_right h.lt_one.le

theorem levelC_mono (h : LevelData n r) {i j : ℕ} (hij : i ≤ j) : levelC n r i ≤ levelC n r j := by
  unfold levelC
  refine min_le_min_right _ ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact div_le_div_of_nonneg_right this h.n_pos.le

/-- The breakpoint data of Freedman's `g` on one cone line. -/
theorem levelData (h : LevelData n r) : PLData n (levelB n r) (levelC n r) where
  one_le := h.one_le
  b_zero := by rw [levelB, levelA_zero h]; exact min_eq_left h.top_pos.le
  c_zero := by
    rw [levelC]; simp only [Nat.cast_zero, zero_div]; exact min_eq_left h.top_pos.le
  top_eq := by rw [levelC_top h, levelB_top h]
  top_pos := by rw [levelB_top h]; exact h.top_pos
  b_mono := fun j hj => min_le_min_right _ (levelA_lt_succ h hj).le
  c_mono := fun j _ => levelC_mono h (Nat.le_succ j)
  strict := by
    intro j hj hb
    by_contra hc
    push Not at hc
    -- `c j = c (j+1)` forces `r n ≤ j/n`, hence `b j = b (j+1) = r n`
    have hjn : r n ≤ (j : ℝ) / n := by
      by_contra hlt
      push Not at hlt
      have e1 : levelC n r j = (j : ℝ) / n := min_eq_left hlt.le
      have e2 : (j : ℝ) / n < levelC n r (j + 1) := by
        rw [levelC]
        refine lt_min ?_ hlt
        have : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
        exact div_lt_div_of_pos_right this h.n_pos
      linarith
    have hA : r n ≤ levelA n r j := hjn.trans (levelA_ge r j)
    have e1 : levelB n r j = r n := min_eq_right hA
    have e2 : levelB n r (j + 1) = r n := min_eq_right (hA.trans (levelA_lt_succ h hj).le)
    rw [e1, e2] at hb
    exact lt_irrefl _ hb
  deg := by
    intro j hj hb
    by_contra hc
    have hlt : (j : ℝ) / n < r n := by
      by_contra hge
      push Not at hge
      have e1 : levelC n r j = r n := min_eq_right hge
      have e2 : levelC n r (j + 1) = r n := by
        refine min_eq_right (hge.trans ?_)
        have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        exact div_le_div_of_nonneg_right this h.n_pos.le
      exact hc (e1.trans e2.symm)
    have hAj : levelA n r j < r n := levelA_lt_top h hj hlt
    have e1 : levelB n r j = levelA n r j := min_eq_left hAj.le
    have e2 : levelA n r j < levelB n r (j + 1) := lt_min (levelA_lt_succ h hj) hAj
    rw [e1] at hb
    exact absurd hb (ne_of_lt e2)

/-! ### Radial estimates -/

/-- Points of the fibre over a direction: `pl` never exceeds `max t (r n)`. -/
theorem pl_le_max (h : LevelData n r) {t : ℝ} :
    pl n (levelB n r) (levelC n r) t ≤ max t (r n) := by
  have hd := levelData h
  rcases le_or_gt (r n) t with ht | ht
  · rw [pl_of_top_le hd (by rwa [levelB_top h])]; exact le_max_left _ _
  · have := pl_monotone hd (show t ≤ levelB n r n by rw [levelB_top h]; exact ht.le)
    rw [pl_breakpoint hd le_rfl, levelC_top h] at this
    exact this.trans (le_max_right _ _)

/-- `pl t ≤ t + 1/n` for `t ≥ 0`. -/
theorem pl_le_add (h : LevelData n r) {t : ℝ} (ht : 0 ≤ t) :
    pl n (levelB n r) (levelC n r) t ≤ t + 1 / n := by
  have hd := levelData h
  have hn := h.n_pos
  rcases le_or_gt (r n) t with htop | htop
  · rw [pl_of_top_le hd (by rwa [levelB_top h])]; linarith [one_div_pos.2 hn]
  · obtain ⟨i, hi, h1, h2⟩ := exists_piece hd ht (by rwa [levelB_top h])
    have hup := (pl_piece_bounds hd hi h1 h2.le).2
    have hc : levelC n r (i + 1) ≤ ((i : ℝ) + 1) / n := by
      rw [levelC]; push_cast; exact min_le_left _ _
    -- `b i = levelA i ≥ i/n` since `t < r n` forces `b i < r n`
    have hbi : (i : ℝ) / n ≤ t := by
      have : levelB n r i ≤ t := h1
      rw [levelB] at this
      rcases le_total (levelA n r i) (r n) with hA | hA
      · rw [min_eq_left hA] at this; exact (levelA_ge r i).trans this
      · rw [min_eq_right hA] at this; linarith
    have e : ((i : ℝ) + 1) / n = i / n + 1 / n := by ring
    linarith

/-- Freedman's Claim (p. 418): a point of `B_m ∖ V_m` (`r m ≤ t < m/n`) is moved radially by less
than `1/n`. -/
theorem displacement_lt (h : LevelData n r) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {t : ℝ}
    (hrt : r m ≤ t) (htm : t < (m : ℝ) / n) : t - pl n (levelB n r) (levelC n r) t < 1 / n := by
  have hd := levelData h
  have hn := h.n_pos
  have ht0 : 0 ≤ t := (h.pos' hm1 hmn).le.trans hrt
  rcases le_or_gt (r n) t with htop | htop
  · rw [pl_of_top_le hd (by rwa [levelB_top h])]; simpa using one_div_pos.2 hn
  obtain ⟨i, hi, h1, h2⟩ := exists_piece hd ht0 (by rwa [levelB_top h])
  have hlow := (pl_piece_bounds hd hi h1 h2.le).1
  -- `b i < r n`, so `b i = levelA i`
  have hbi : levelB n r i = levelA n r i := by
    have h1' : min (levelA n r i) (r n) ≤ t := h1
    rcases le_total (levelA n r i) (r n) with hA | hA
    · exact min_eq_left hA
    · rw [min_eq_right hA] at h1'; linarith
  have hiA : levelA n r i ≤ t := hbi ▸ h1
  -- `i < m`: otherwise `levelA i ≥ i/n ≥ m/n > t`
  have him : i < m := by
    by_contra hcon
    push Not at hcon
    have : (m : ℝ) / n ≤ (i : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcon) hn.le
    linarith [levelA_ge (n := n) r i]
  -- `t < (i+1)/n`: `t < b (i+1) ≤ levelA (i+1) = max (r (i+1)) ((i+1)/n)` and `r (i+1) ≤ r m ≤ t`
  have hri : r (i + 1) ≤ t := (h.mono (by omega) (by omega) hmn).trans hrt
  have hlt : t < ((i : ℝ) + 1) / n := by
    have : t < levelA n r (i + 1) := lt_of_lt_of_le h2 (min_le_left _ _)
    rw [levelA_of_pos r (by omega)] at this
    rcases lt_max_iff.1 this with hh | hh
    · exact absurd hh (not_lt.2 hri)
    · push_cast at hh; exact hh
  -- `c i = i/n` since `i/n ≤ t < r n`
  have hci : levelC n r i = (i : ℝ) / n := by
    rw [levelC]
    refine min_eq_left ?_
    have : (i : ℝ) / n ≤ t := (levelA_ge r i).trans hiA
    linarith
  rw [hci] at hlow
  have e : ((i : ℝ) + 1) / n = i / n + 1 / n := by ring
  linarith

/-- Lower bound for points above the breakpoint `levelA m` that are still moved. -/
theorem pl_ge_of_le (h : LevelData n r) {m : ℕ} (hmn : m ≤ n) {t : ℝ} (hA : levelA n r m ≤ t)
    (htop : t < r n) : (m : ℝ) / n ≤ pl n (levelB n r) (levelC n r) t := by
  have hd := levelData h
  have hb : levelB n r m ≤ t := (min_le_left _ _).trans hA
  have := pl_monotone hd hb
  rw [pl_breakpoint hd hmn, levelC] at this
  have hmt : (m : ℝ) / n ≤ t := (levelA_ge r m).trans hA
  rcases le_total ((m : ℝ) / n) (r n) with hh | hh
  · rwa [min_eq_left hh] at this
  · linarith

/-- Upper bound for points below the level `r (m+2)`. -/
theorem pl_le_of_lt (h : LevelData n r) {m : ℕ} (hm : m + 2 ≤ n) {t : ℝ} (ht : t < r (m + 2)) :
    pl n (levelB n r) (levelC n r) t ≤ ((m : ℝ) + 2) / n := by
  have hd := levelData h
  have htop : t < r n := lt_of_lt_of_le ht (h.mono (by omega) hm le_rfl)
  have hb : t ≤ levelB n r (m + 2) := by
    rw [levelB, levelA_of_pos r (by omega)]
    exact le_min (le_max_of_le_left ht.le) htop.le
  have := pl_monotone hd hb
  rw [pl_breakpoint hd hm, levelC] at this
  refine this.trans ?_
  push_cast
  exact min_le_left _ _

/-- The pair estimate for two points of one element lying in `V_{m+2} ∖ V_m`
(`V_{n+1}` being the unit ball): `pl t' - pl t ≤ |t' - t| + 2/n`. -/
theorem pl_pair_estimate {r r' : ℕ → ℝ} (h : LevelData n r) (h' : LevelData n r') {m : ℕ}
    (hm : m + 1 ≤ n) {t t' : ℝ} (ht0 : 0 ≤ t) (ht0' : 0 ≤ t')
    (hlow : 1 ≤ m → r m ≤ t)
    (hup : (m + 2 ≤ n ∧ t' < r' (m + 2)) ∨ (m + 2 = n + 1 ∧ t' < 1)) :
    pl n (levelB n r') (levelC n r') t' - pl n (levelB n r) (levelC n r) t ≤ |t' - t| + 2 / n := by
  have hd := levelData h
  have hd' := levelData h'
  have hn := h.n_pos
  have h1n : 0 < 1 / (n : ℝ) := one_div_pos.2 hn
  have hup1 : pl n (levelB n r') (levelC n r') t' ≤ t' + 1 / n := pl_le_add h' ht0'
  have habs : t' - t ≤ |t' - t| := le_abs_self _
  have e2 : 2 / (n : ℝ) = 1 / n + 1 / n := by ring
  -- Case A: `t` is beyond the top level, hence fixed
  rcases le_or_gt (r n) t with htop | htop
  · rw [pl_of_top_le hd (by rwa [levelB_top h])]
    linarith
  -- Case B1: small displacement
  rcases le_or_gt (t - pl n (levelB n r) (levelC n r) t) (1 / n) with hsmall | hbig
  · linarith
  -- Case B2: large displacement. For `m = 0` the bounds `0 ≤ pl t`, `pl t' ≤ 2/n` suffice.
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    have hl := pl_nonneg hd ht0
    have habs0 := abs_nonneg (t' - t)
    rcases hup with ⟨h2n, ht2⟩ | ⟨h2n, ht1⟩
    · have := pl_le_of_lt h' h2n ht2
      norm_num at this
      linarith
    · have hn1 : n = 1 := by omega
      have := pl_le_max h' (t := t')
      have hmax : max t' (r' n) < 1 := max_lt ht1 h'.lt_one
      have e1 : (1 : ℝ) / n = 1 := by rw [hn1]; simp
      linarith
  have hrt : r m ≤ t := hlow hm1
  have htm : (m : ℝ) / n ≤ t := by
    by_contra hcon
    push Not at hcon
    have := displacement_lt h hm1 (by omega) hrt hcon
    linarith
  have hA : levelA n r m ≤ t := by
    rw [levelA_of_pos r (by omega)]; exact max_le hrt htm
  have hlowpl := pl_ge_of_le h (by omega) hA htop
  rcases hup with ⟨h2n, ht2⟩ | ⟨h2n, ht1⟩
  · have := pl_le_of_lt h' h2n ht2
    have e : ((m : ℝ) + 2) / n = m / n + 2 / n := by ring
    linarith [abs_nonneg (t' - t)]
  · have hmn : (m : ℝ) = n - 1 := by
      have : (m : ℝ) + 2 = (n : ℝ) + 1 := by exact_mod_cast h2n
      linarith
    have := pl_le_max h' (t := t')
    have hmax : max t' (r' n) < 1 := max_lt ht1 h'.lt_one
    have e : ((n : ℝ) - 1) / n = 1 - 1 / n := by field_simp
    rw [hmn, e] at hlowpl
    linarith [abs_nonneg (t' - t)]

end Poincare4D.BingShrinking

end
