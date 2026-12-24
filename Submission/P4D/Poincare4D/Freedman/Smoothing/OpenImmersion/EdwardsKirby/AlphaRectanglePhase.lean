import Submission.P4D.Port436
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

noncomputable section

/-! An explicit period-eight parametrization of a rectangle boundary.
Only the two endpoints of the original closed phase interval are identified.
No quotient embedding or injectivity certificate is an input. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization.AlphaRectanglePhase
open Set

def upper (l r h s : ℝ) : ℝ × ℝ :=
  if s ≤ 3 then (l, s)
  else if s ≤ 10 / 3 then (l, 3 + (3 * s - 9) * (h - 3))
  else if s ≤ 11 / 3 then (l + (3 * s - 10) * (r - l), h)
  else (r, (12 - 3 * s) * h)

def phase (l r h s : ℝ) : ℝ × ℝ :=
  if 0 ≤ s then upper l r h s
  else ((upper l r h (-s)).1, -(upper l r h (-s)).2)

private theorem upper_central (l r h s : ℝ) (hs : s ≤ 3) :
    upper l r h s = (l, s) := by
  simp only [upper, ite_eq_left hs]

private theorem continuous_upper :
    Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      upper z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have h2 : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      if z.2 ≤ 11 / 3 then
        (z.1.1 + (3 * z.2 - 10) * (z.1.2.1 - z.1.1), z.1.2.2)
      else (z.1.2.1, (12 - 3 * z.2) * z.1.2.2)) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_const (by
      intro z hz
      apply Prod.ext <;> dsimp <;> rw [hz] <;> ring)
  have h1 : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      if z.2 ≤ 10 / 3 then (z.1.1, 3 + (3 * z.2 - 9) * (z.1.2.2 - 3))
      else if z.2 ≤ 11 / 3 then
        (z.1.1 + (3 * z.2 - 10) * (z.1.2.1 - z.1.1), z.1.2.2)
      else (z.1.2.1, (12 - 3 * z.2) * z.1.2.2)) :=
    Continuous.if_le (by fun_prop) h2 continuous_snd continuous_const (by
      intro z hz
      rw [ite_eq_left (show z.2 ≤ 11 / 3 by linarith)]
      apply Prod.ext <;> dsimp <;> rw [hz] <;> ring)
  exact Continuous.if_le (by fun_prop) h1 continuous_snd continuous_const (by
    intro z hz
    change (z.1.1, z.2) = if z.2 ≤ 10 / 3 then _ else _
    rw [ite_eq_left (show z.2 ≤ 10 / 3 by linarith)]
    apply Prod.ext
    · rfl
    · dsimp; rw [hz]; ring)

/-- Continuity is joint in all three rectangle parameters and the real phase. -/
theorem continuous_phase :
    Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      phase z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have hc : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      ((upper z.1.1 z.1.2.1 z.1.2.2 (-z.2)).1,
        -(upper z.1.1 z.1.2.1 z.1.2.2 (-z.2)).2)) := by
    have hu := continuous_upper.comp
      (continuous_fst.prodMk continuous_snd.neg :
        Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1, -z.2)))
    exact hu.fst.prodMk hu.snd.neg
  exact Continuous.if_le continuous_upper hc continuous_const continuous_snd (by
    intro z hz
    have hz0 : z.2 = 0 := hz.symm
    simp [upper, hz0])

/-- The entire central real phase segment is preserved exactly. -/
theorem phase_central (l r h s : ℝ) (hs : |s| ≤ 3) : phase l r h s = (l, s) := by
  have hb := abs_le.mp hs
  by_cases h0 : 0 ≤ s
  · rw [phase, ite_eq_left h0, upper_central l r h s hb.2]
  · rw [phase, ite_eq_right h0, upper_central l r h (-s) (by linarith)]
    simp

theorem phase_four (l r h : ℝ) : phase l r h 4 = (r, 0) := by
  norm_num [phase, upper]

theorem phase_neg_four (l r h : ℝ) : phase l r h (-4) = (r, 0) := by
  norm_num [phase, upper]

private theorem upper_bounds {l r h s : ℝ} (hlr : l < r) (hh : 3 < h)
    (hs : s ∈ Icc (0 : ℝ) 4) :
    l ≤ (upper l r h s).1 ∧ (upper l r h s).1 ≤ r ∧
      0 ≤ (upper l r h s).2 ∧ (upper l r h s).2 ≤ h := by
  rcases hs with ⟨hs0, hs4⟩
  dsimp [upper]
  split_ifs with h3 h10 h11
  · exact ⟨le_rfl, hlr.le, hs0, by linarith⟩
  · dsimp
    refine ⟨le_rfl, hlr.le, ?_, ?_⟩ <;> nlinarith
  · dsimp
    refine ⟨?_, ?_, by linarith, le_rfl⟩ <;> nlinarith
  · dsimp
    refine ⟨hlr.le, le_rfl, ?_, ?_⟩ <;> nlinarith

private theorem upper_boundary {l r h s : ℝ} :
    (upper l r h s).1 = l ∨ (upper l r h s).1 = r ∨
      (upper l r h s).2 = h := by
  dsimp [upper]
  split_ifs <;> simp

private theorem upper_zero_iff {l r h s : ℝ} (hh : 3 < h)
    (hs : s ∈ Icc (0 : ℝ) 4) : (upper l r h s).2 = 0 ↔ s = 0 ∨ s = 4 := by
  rcases hs with ⟨hs0, hs4⟩
  dsimp [upper]
  split_ifs with h3 h10 h11 <;> dsimp
  · constructor
    · exact Or.inl
    · rintro (rfl | he) <;> linarith
  · have hp : 0 < 3 + (3 * s - 9) * (h - 3) := by nlinarith
    constructor
    · intro he; linarith
    · rintro (he | he) <;> linarith
  · constructor
    · intro he; linarith
    · rintro (he | he) <;> linarith
  · constructor
    · intro he
      right
      rcases mul_eq_zero.mp he with he | he <;> linarith
    · rintro (he | rfl)
      · linarith
      · ring

private theorem upper_ne_of_lt {l r h s t : ℝ} (hlr : l < r) (hh : 3 < h)
    (hst : s < t) : upper l r h s ≠ upper l r h t := by
  intro he
  have hp : 0 < h := by linarith
  have hsh : 0 < (t - s) * (h - 3) := mul_pos (sub_pos.mpr hst) (sub_pos.mpr hh)
  have hsr : 0 < (t - s) * (r - l) := mul_pos (sub_pos.mpr hst) (sub_pos.mpr hlr)
  have hsp : 0 < (t - s) * h := mul_pos (sub_pos.mpr hst) hp
  unfold upper at he
  split_ifs at he
  all_goals have hx := congrArg Prod.fst he
  all_goals have hy := congrArg Prod.snd he
  all_goals dsimp at hx hy
  all_goals nlinarith

private theorem upper_injective {l r h s t : ℝ} (hlr : l < r) (hh : 3 < h)
    (he : upper l r h s = upper l r h t) : s = t := by
  rcases lt_trichotomy s t with hst | hst | hst
  · exact False.elim (upper_ne_of_lt hlr hh hst he)
  · exact hst
  · exact False.elim (upper_ne_of_lt hlr hh hst he.symm)

/-- Rectangle bounds for every point of the whole original closed phase interval. -/
theorem phase_mem_rectangle {l r h s : ℝ} (hlr : l < r) (hh : 3 < h)
    (hs : s ∈ Icc (-4 : ℝ) 4) :
    l ≤ (phase l r h s).1 ∧ (phase l r h s).1 ≤ r ∧
      -h ≤ (phase l r h s).2 ∧ (phase l r h s).2 ≤ h := by
  by_cases h0 : 0 ≤ s
  · rw [phase, ite_eq_left h0]
    obtain ⟨hx, hx', hy, hy'⟩ := upper_bounds hlr hh ⟨h0, hs.2⟩
    exact ⟨hx, hx', by linarith, hy'⟩
  · rw [phase, ite_eq_right h0]
    obtain ⟨hx, hx', hy, hy'⟩ := upper_bounds hlr hh
      (s := -s) ⟨by linarith, by linarith [hs.1]⟩
    exact ⟨hx, hx', by dsimp; linarith, by dsimp; linarith⟩

/-- Every phase lies on one of the four actual rectangle edges. -/
theorem phase_mem_boundary (l r h s : ℝ) :
    (phase l r h s).1 = l ∨ (phase l r h s).1 = r ∨
      (phase l r h s).2 = -h ∨ (phase l r h s).2 = h := by
  by_cases h0 : 0 ≤ s
  · rw [phase, ite_eq_left h0]
    rcases upper_boundary (l := l) (r := r) (h := h) (s := s) with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inr he))
  · rw [phase, ite_eq_right h0]
    rcases upper_boundary (l := l) (r := r) (h := h) (s := -s) with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl (by dsimp; linarith)))

private theorem phase_mixed {l r h s t : ℝ} (hlr : l < r) (hh : 3 < h)
    (hs : s ∈ Icc (-4 : ℝ) 4) (ht : t ∈ Icc (-4 : ℝ) 4)
    (hs0 : 0 ≤ s) (ht0 : t < 0) (he : phase l r h s = phase l r h t) :
    s = 4 ∧ t = -4 := by
  simp only [phase, ite_eq_left hs0, ite_eq_right (show ¬0 ≤ t by linarith)] at he
  have hs' : s ∈ Icc (0 : ℝ) 4 := ⟨hs0, hs.2⟩
  have ht' : -t ∈ Icc (0 : ℝ) 4 := ⟨by linarith, by linarith [ht.1]⟩
  have hys := (upper_bounds hlr hh hs').2.2.1
  have hyt := (upper_bounds hlr hh ht').2.2.1
  have hy := congrArg Prod.snd he
  dsimp at hy
  have hsz : (upper l r h s).2 = 0 := by linarith
  have htz : (upper l r h (-t)).2 = 0 := by linarith
  rcases (upper_zero_iff hh hs').mp hsz with hs1 | hs1 <;>
    rcases (upper_zero_iff hh ht').mp htz with ht1 | ht1
  · exfalso; linarith
  · have hx := congrArg Prod.fst he
    rw [hs1, ht1] at hx
    norm_num [upper] at hx
    exact False.elim (hlr.ne hx)
  · exfalso; linarith
  · exact ⟨hs1, by linarith⟩

/-- On the entire original phase interval, the only nontrivial fibre is the
pair of actual endpoints. All other points of all four rectangle edges are retained. -/
theorem phase_eq_iff {l r h s t : ℝ} (hlr : l < r) (hh : 3 < h)
    (hs : s ∈ Icc (-4 : ℝ) 4) (ht : t ∈ Icc (-4 : ℝ) 4) :
    phase l r h s = phase l r h t ↔
      s = t ∨ (s = -4 ∧ t = 4) ∨ (s = 4 ∧ t = -4) := by
  constructor
  · intro he
    by_cases hs0 : 0 ≤ s
    · by_cases ht0 : 0 ≤ t
      · simp only [phase, ite_eq_left hs0, ite_eq_left ht0] at he
        exact Or.inl (upper_injective hlr hh he)
      · exact Or.inr (Or.inr (phase_mixed hlr hh hs ht hs0 (by linarith) he))
    · by_cases ht0 : 0 ≤ t
      · have h := phase_mixed hlr hh ht hs ht0 (by linarith) he.symm
        exact Or.inr (Or.inl ⟨h.2, h.1⟩)
      · simp only [phase, ite_eq_right hs0, ite_eq_right ht0] at he
        have hu : upper l r h (-s) = upper l r h (-t) := by
          apply Prod.ext
          · simpa only [Prod.fst] using congrArg (fun p : ℝ × ℝ => p.1) he
          · have hy := congrArg Prod.snd he
            simpa only [Prod.snd, neg_inj] using hy
        have hst := upper_injective hlr hh hu
        exact Or.inl (by linarith)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [phase_neg_four, phase_four]
    · rw [phase_four, phase_neg_four]

end EdwardsKirbyPeriodization.AlphaRectanglePhase
