import BoxShrink

/-!
# Joint continuity of the piecewise-linear profile family

`scale l r` and `scaleInv l r` (`BoxShrink`) are the radial factors of the box shrink with contraction factor `l`.
The contractions fixing a disk (Lemma 8.1, Diagram 8.2) use a factor `l` that varies continuously with the other
coordinates, so the factors are needed as continuous functions of the pair `(l, r)`: `scale` on all of `ℝ × ℝ`,
`scaleInv` on `{0 < l ≤ 1}` (it involves `1 / l` and `1 / (2 - l)`). For `l = 1` both factors are `1`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Topology

/-- `scale` is jointly continuous in `(l, r)`. -/
theorem continuous_scale₂ : Continuous fun q : ℝ × ℝ => scale q.1 q.2 := by
  unfold scale
  refine Continuous.if_le continuous_fst ?_ continuous_snd continuous_const fun q hq => ?_
  · refine Continuous.if_le ?_ continuous_const continuous_snd continuous_const fun q hq => ?_
    · exact ((continuous_fst.div_const _).add ((continuous_const.sub continuous_fst).mul
        (continuous_snd.sub continuous_const))).div (continuous_snd.max continuous_const)
        fun q => (lt_max_of_lt_right (by norm_num)).ne'
    · rw [hq, max_eq_left (by norm_num)]
      ring
  · rw [hq]
    have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    simp only [h1, ↓reduceIte, sub_self, mul_zero, add_zero, max_self]
    ring

theorem scale_one (r : ℝ) : scale 1 r = 1 := by
  unfold scale
  rcases le_or_gt r (1 / 2) with h | h
  · simp only [h, ↓reduceIte]
  · have h' : ¬ r ≤ 1 / 2 := not_le.2 h
    have hr0 : r ≠ 0 := by linarith
    rcases le_or_gt r 1 with h1 | h1
    · simp only [h', h1, ↓reduceIte, max_eq_left h.le]
      field_simp
      ring
    · have h1' : ¬ r ≤ 1 := not_le.2 h1
      simp only [h', h1', ↓reduceIte]

/-- `scaleInv` is jointly continuous in `(l, r)` on `{0 < l ≤ 1}`. -/
theorem continuousOn_scaleInv₂ :
    ContinuousOn (fun q : ℝ × ℝ => scaleInv q.1 q.2) {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ 1} := by
  unfold scaleInv
  set U : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 ≤ 1}
  have hU : ∀ q ∈ U, 0 < q.1 ∧ q.1 ≤ 1 := fun q hq => hq
  have h1 : ContinuousOn (fun q : ℝ × ℝ => 1 / q.1) U :=
    continuousOn_const.div continuous_fst.continuousOn fun q hq => (hU q hq).1.ne'
  have h2 : ContinuousOn (fun q : ℝ × ℝ => (1 / 2 + (q.2 - q.1 / 2) / (2 - q.1)) / max q.2 (q.1 / 2)) U := by
    refine ContinuousOn.div (continuousOn_const.add (ContinuousOn.div (continuous_snd.continuousOn.sub
      (continuous_fst.continuousOn.div_const _)) (continuousOn_const.sub continuous_fst.continuousOn)
      fun q hq => ?_)) (continuous_snd.max (continuous_fst.div_const _)).continuousOn fun q hq => ?_
    · have := (hU q hq).2; linarith
    · have := (hU q hq).1
      exact (lt_max_of_lt_right (by linarith)).ne'
  refine ContinuousOn.if ?_ (h1.mono inter_subset_left) ?_
  · rintro q ⟨hq, hfr⟩
    have hfr' : q.2 = q.1 / 2 := by
      have := frontier_le_subset_eq continuous_snd (continuous_fst.div_const (2 : ℝ)) hfr
      simpa using this
    have hl := (hU q hq).1
    have hl1 := (hU q hq).2
    have hle : q.2 ≤ 1 := by rw [hfr']; linarith
    simp only [hle, ↓reduceIte]
    rw [hfr', sub_self, zero_div, add_zero, max_self]
    field_simp
  · refine ContinuousOn.if ?_ (h2.mono fun q hq => hq.1.1) ?_
    · rintro q ⟨⟨hq, _⟩, hfr⟩
      have hfr' : q.2 = 1 := by
        have := frontier_le_subset_eq continuous_snd continuous_const hfr
        simpa using this
      have hl := (hU q hq).1
      have hl1 := (hU q hq).2
      have h2l : (2 : ℝ) - q.1 ≠ 0 := by linarith
      show (1 / 2 + (q.2 - q.1 / 2) / (2 - q.1)) / max q.2 (q.1 / 2) = 1
      rw [hfr', max_eq_left (by linarith)]
      field_simp
      ring
    · exact continuousOn_const

theorem scaleInv_one (r : ℝ) : scaleInv 1 r = 1 := by
  unfold scaleInv
  rcases le_or_gt r (1 / 2) with h | h
  · have h' : r ≤ 1 / 2 := by simpa using h
    simp only [h', ↓reduceIte]
    norm_num
  · have h' : ¬ r ≤ 1 / 2 := by simpa using not_le.2 h
    have hr0 : r ≠ 0 := by linarith
    rcases le_or_gt r 1 with h1 | h1
    · simp only [h', h1, ↓reduceIte, max_eq_left h.le]
      field_simp
      ring
    · have h1' : ¬ r ≤ 1 := not_le.2 h1
      simp only [h', h1', ↓reduceIte]

end Poincare4D.BingShrinking.Whitehead

end
