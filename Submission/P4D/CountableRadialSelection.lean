import Submission.P4D.Port436
import Submission.P4D.SegmentAvoidance

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual radial-direction selection in the original nonempty open neighborhoods.
Uses the already accepted finite proper-affine-span avoidance lemma; no chosen
configuration or noncollinearity certificate is supplied as input. -/
noncomputable section
set_option autoImplicit false
open Set
namespace CountableRadialSelection
abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem exists_finite_choice {U : Set E4} (hU : IsOpen U) (hUn : U.Nonempty)
    (n : ℕ) (a : ℕ → E4) :
    ∃ q ∈ U, q ≠ 0 ∧ ∀ i < n, q ∉ affineSpan ℝ ({0, a i} : Set E4) := by
  classical
  let S : E4 → Set E4 := fun v => affineSpan ℝ ({0, v} : Set E4)
  have hclosed : ∀ v, IsClosed (S v) := fun v =>
    AffineSubspace.closed_of_finiteDimensional _
  have hint : ∀ v, interior (S v) = ∅ := by
    intro v
    apply Freedman4D.affineSubspace_interior_eq_empty_of_finrank_lt_four
    have := Freedman4D.finrank_direction_affineSpan_two_le (0 : E4) v
    omega
  obtain ⟨q, hqU, hq⟩ := Freedman4D.exists_mem_open_forall_notMem_finset hU hUn
    S hclosed hint (insert 0 ((Finset.range n).image a))
  refine ⟨q, hqU, ?_, ?_⟩
  · intro he
    apply hq 0 (Finset.mem_insert_self _ _)
    rw [he]
    exact subset_affineSpan ℝ ({0, 0} : Set E4) (by simp)
  · intro i hi
    exact hq (a i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hi, rfl⟩))

/-- Countably many actual choices with no two lying on the same line through zero. -/
theorem exists_countable_choices (U : ℕ → Set E4) (hU : ∀ n, IsOpen (U n))
    (hUn : ∀ n, (U n).Nonempty) :
    ∃ q : ℕ → E4, (∀ n, q n ∈ U n) ∧ (∀ n, q n ≠ 0) ∧
      ∀ i j, i < j → q j ∉ affineSpan ℝ ({0, q i} : Set E4) := by
  classical
  choose pick hpU hp0 hpA using fun n (a : ℕ → E4) =>
    exists_finite_choice (hU n) (hUn n) n a
  let f : ℕ → ℕ → E4 := Nat.rec (fun _ => 0)
    (fun n old => Function.update old n (pick n old))
  let q : ℕ → E4 := fun n => pick n (f n)
  have hpast : ∀ n i, i < n → f n i = q i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | he
      · change Function.update (f n) n (pick n (f n)) i = q i
        rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact ih i hlt
      · subst i
        change Function.update (f n) n (pick n (f n)) n = q n
        simp [q]
  refine ⟨q, fun n => hpU n (f n), fun n => hp0 n (f n), ?_⟩
  intro i j hij
  have h := hpA j (f j) i hij
  rwa [hpast j i hij] at h

private theorem not_smul_eq_of_not_mem_span {p q : E4}
    (hq : q ∉ affineSpan ℝ ({0, p} : Set E4))
    {a b : ℝ} (hb : b ≠ 0) : a • p ≠ b • q := by
  intro he
  have hqe : q = (b⁻¹ * a) • p := by
    have h := congrArg (fun x : E4 => b⁻¹ • x) he
    simpa [smul_smul, hb] using h.symm
  apply hq
  rw [hqe]
  have hp : p ∈ affineSpan ℝ ({0, p} : Set E4) := subset_affineSpan ℝ _ (by simp)
  have h0 : (0 : E4) ∈ affineSpan ℝ ({0, p} : Set E4) := subset_affineSpan ℝ _ (by simp)
  simpa using (affineSpan ℝ ({0, p} : Set E4)).smul_vsub_vadd_mem
    (b⁻¹ * a) hp h0 h0

/-- The actual selected positive radial stems are pairwise disjoint, for arbitrary
positive lengths. This supplies radial noncollinearity; local finiteness of stems
still requires the separate original end-control hypothesis. -/
theorem exists_disjoint_positive_stems (U : ℕ → Set E4) (hU : ∀ n, IsOpen (U n))
    (hUn : ∀ n, (U n).Nonempty) :
    ∃ q : ℕ → E4, (∀ n, q n ∈ U n) ∧ (∀ n, q n ≠ 0) ∧
      ∀ i j, i ≠ j → Disjoint
        {x : E4 | ∃ t : ℝ, 0 < t ∧ x = t • q i}
        {x : E4 | ∃ t : ℝ, 0 < t ∧ x = t • q j} := by
  obtain ⟨q, hqU, hq0, hqA⟩ := exists_countable_choices U hU hUn
  refine ⟨q, hqU, hq0, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro x ⟨a, ha, hxa⟩ ⟨b, hb, hxb⟩
  have he : a • q i = b • q j := hxa.symm.trans hxb
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_smul_eq_of_not_mem_span (hqA i j hlt) (ne_of_gt hb) he
  · exact not_smul_eq_of_not_mem_span (hqA j i hgt) (ne_of_gt ha) he.symm
/-- A concrete infinite family with controlled approach to the deleted point.
This calibrates the construction on overlapping original balls, and supplies
the actual finite-outside-each-radius condition used by the punctured-stem consumer.
It does not assert local finiteness at zero in the unpunctured space. -/
theorem exists_small_disjoint_radial_points :
    ∃ q : ℕ → E4, (∀ n, q n ≠ 0) ∧
      (∀ n, ‖q n‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ ε : ℝ, 0 < ε → {n | ε ≤ ‖q n‖}.Finite) ∧
      ∀ i j, i ≠ j → Disjoint
        {x : E4 | ∃ t : ℝ, 0 < t ∧ x = t • q i}
        {x : E4 | ∃ t : ℝ, 0 < t ∧ x = t • q j} := by
  have hr : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := by
    intro n
    positivity
  obtain ⟨q, hqU, hq0, hqd⟩ := exists_disjoint_positive_stems
    (fun n => Metric.ball (0 : E4) (1 / ((n : ℝ) + 1)))
    (fun _ => Metric.isOpen_ball) (fun n => ⟨0, Metric.mem_ball_self (hr n)⟩)
  have hqr : ∀ n, ‖q n‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    simpa only [Metric.mem_ball, dist_zero_right] using hqU n
  refine ⟨q, hq0, hqr, ?_, hqd⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra h
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt h)
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hbound : ε * ((n : ℝ) + 1) < 1 :=
    (lt_div_iff₀ hpos).mp (lt_of_le_of_lt hn (hqr n))
  have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  nlinarith

end CountableRadialSelection
