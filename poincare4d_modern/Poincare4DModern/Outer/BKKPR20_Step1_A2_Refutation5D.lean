import Poincare4DModern.Outer.BKKPR20_Step1_A2_ZigZagCurve5D

/-!
# W2-A2 — Unconditional Concrete Refutation of `W2OneFourPlanHyp5D`

Assembles the concrete smooth bounded-spread 5D Morse countermodel `(a2RefS, a2RefC)` on
`CappedCylinder (Set.univ : Set Euc4)` with `δ ≡ 1 / 8`:
- `W2No05 a2RefS` (all critical points have index `1` or `2`),
- `HasControlledEndPaths5D a2RefS 1`,
- `W2CollarVertical5D a2RefC` (exact unit-vertical field on `t < 1/12` and `t > 11/12`, `β ≡ 0`),
- uniform trajectory spread `R_spread = 10`, and
- `HasIndex1ZigZagTail5D_A2 a2RefS` (infinite index-1 zig-zag chain `p_{2k+1} → p_{2k}, p_{2k+2}`
  at heights `1 - 10/(10k+100)` and `1 - 9/(10k+100)` connected by explicit global integral curves).

Combining with `a2_not_w2SurgeryPlan_pure23_of_zigZag_5d` yields the unconditional refutation
`theorem a2_not_w2OneFourPlanHyp5D : ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical RealInnerProductSpace

private abbrev Euc5 := Euc 5

/-! ## Section 1: Disjoint Slab Tube Gluing and Global Vector Field `a2RefVTotal` -/

section A2SlabTubes

private def a2SlabOdd (m : ℕ) : ℕ := 2 * (m / 2) + 1
private def a2SlabRight (m : ℕ) : Bool := decide (m % 2 = 1)
private def a2SlabEven (m : ℕ) : ℕ := if a2SlabRight m then 2 * (m / 2) + 2 else 2 * (m / 2)
private def a2SlabSgn (m : ℕ) : ℝ := if a2SlabRight m then 1 else -1

private lemma a2SlabRight_even (k : ℕ) : a2SlabRight (2 * k) = false := by
  unfold a2SlabRight; simp

private lemma a2SlabRight_odd (k : ℕ) : a2SlabRight (2 * k + 1) = true := by
  unfold a2SlabRight; simp

private lemma a2SlabOdd_even (k : ℕ) : a2SlabOdd (2 * k) = 2 * k + 1 := by
  unfold a2SlabOdd; omega

private lemma a2SlabOdd_odd (k : ℕ) : a2SlabOdd (2 * k + 1) = 2 * k + 1 := by
  unfold a2SlabOdd; omega

private lemma a2SlabEven_even (k : ℕ) : a2SlabEven (2 * k) = 2 * k := by
  unfold a2SlabEven; rw [a2SlabRight_even]; simp

private lemma a2SlabEven_odd (k : ℕ) : a2SlabEven (2 * k + 1) = 2 * k + 2 := by
  unfold a2SlabEven; rw [a2SlabRight_odd]; dsimp; omega

private lemma a2SlabSgn_even (k : ℕ) : a2SlabSgn (2 * k) = -1 := by
  unfold a2SlabSgn; rw [a2SlabRight_even]; simp

private lemma a2SlabSgn_odd (k : ℕ) : a2SlabSgn (2 * k + 1) = 1 := by
  unfold a2SlabSgn; rw [a2SlabRight_odd]; simp

private lemma a2SlabOdd_mod (m : ℕ) : a2SlabOdd m % 2 ≠ 0 := by
  unfold a2SlabOdd; omega

private lemma a2SlabEven_mod (m : ℕ) : a2SlabEven m % 2 = 0 := by
  unfold a2SlabEven; cases a2SlabRight m <;> dsimp <;> omega

private lemma a2SlabSgn_sq (m : ℕ) : a2SlabSgn m ^ 2 = 1 := by
  unfold a2SlabSgn; cases a2SlabRight m <;> norm_num

private lemma a2Slab_endpoints_eq (m : ℕ) :
    2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * 2 = 2 * (a2SlabEven m : ℝ) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [a2SlabOdd_even, a2SlabEven_even, a2SlabSgn_even]; push_cast; ring
  · rw [a2SlabOdd_odd, a2SlabEven_odd, a2SlabSgn_odd]; push_cast; ring

/-- Local longitudinal coordinate `ξ ∈ (0, 2)` on slab `m` (`x₀ ∈ (2m, 2m + 2)`). -/
private def a2SlabXi (m : ℕ) (x₀ : ℝ) : ℝ :=
  a2SlabSgn m * (x₀ - 2 * (a2SlabOdd m : ℝ))

private lemma a2SlabXi_mem_Ioo_iff (m : ℕ) (x₀ : ℝ) :
    a2SlabXi m x₀ ∈ Set.Ioo (0 : ℝ) 2 ↔ 2 * (m : ℝ) < x₀ ∧ x₀ < 2 * (m : ℝ) + 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · unfold a2SlabXi
    rw [a2SlabSgn_even, a2SlabOdd_even]
    push_cast; simp only [Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · unfold a2SlabXi
    rw [a2SlabSgn_odd, a2SlabOdd_odd]
    push_cast; simp only [Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private lemma a2SlabXi_inv (m : ℕ) (x₀ : ℝ) :
    2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * a2SlabXi m x₀ = x₀ := by
  unfold a2SlabXi
  have hsq : a2SlabSgn m ^ 2 = 1 := a2SlabSgn_sq m
  calc 2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * (a2SlabSgn m * (x₀ - 2 * (a2SlabOdd m : ℝ)))
      = 2 * (a2SlabOdd m : ℝ) + a2SlabSgn m ^ 2 * (x₀ - 2 * (a2SlabOdd m : ℝ)) := by ring
    _ = x₀ := by rw [hsq]; ring

private lemma a2Slab_unique {m₁ m₂ : ℕ} {x₀ : ℝ}
    (h₁ : 2 * (m₁ : ℝ) < x₀ ∧ x₀ < 2 * (m₁ : ℝ) + 2)
    (h₂ : 2 * (m₂ : ℝ) < x₀ ∧ x₀ < 2 * (m₂ : ℝ) + 2) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    linarith [h₁.2, h₂.1]
  · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
    linarith [h₂.2, h₁.1]

/-- Extracted smooth link profile `(a, y₁, z)` on slab `m`. -/
private def a2SlabA (m : ℕ) : ℝ :=
  Classical.choose (a2_exists_link_profile (m / 2) (a2SlabRight m))

private def a2SlabY1 (m : ℕ) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (a2_exists_link_profile (m / 2) (a2SlabRight m)))

private def a2SlabZ (m : ℕ) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (a2_exists_link_profile (m / 2) (a2SlabRight m))))

private lemma a2Slab_profile_spec (m : ℕ) :
    0 < a2SlabA m ∧ a2SlabA m < 1 / 100 ∧
    ContDiffOn ℝ ∞ (a2SlabY1 m) (Set.Ioo 0 2) ∧
    ContDiffOn ℝ ∞ (a2SlabZ m) (Set.Ioo 0 2) ∧
    (∀ ξ ∈ Set.Ioc (0 : ℝ) (a2SlabA m), a2SlabY1 m ξ = 0 ∧
      a2SlabZ m ξ = a2SiteShift (a2SlabOdd m) + 3 * a2RefDelta / 4 + ξ ^ 2) ∧
    (∀ ξ ∈ Set.Ico (2 - a2SlabA m) (2 : ℝ), a2SlabY1 m ξ = 0 ∧
      a2SlabZ m ξ = a2SiteShift (a2SlabEven m) + 3 * a2RefDelta / 4 - (2 - ξ) ^ 2) ∧
    (∀ ξ ∈ Set.Ioo (0 : ℝ) 2, |a2SlabY1 m ξ| ≤ 1 / 4 ∧ |a2SlabZ m ξ - 1| ≤ 1 / 5) ∧
    (∀ ξ ∈ Set.Ioo (0 : ℝ) 2,
      let γ : ℝ → Euc5 := fun t => mkEuc5 (2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * t) (a2SlabY1 m t) 0 0 (a2SlabZ m t)
      let γ' : Euc5 := mkEuc5 (a2SlabSgn m) (deriv (a2SlabY1 m) ξ) 0 0 (deriv (a2SlabZ m) ξ)
      HasDerivAt γ γ' ξ ∧ 0 < ⟪a2RefGradF0 (γ ξ), γ'⟫) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (a2_exists_link_profile (m / 2) (a2SlabRight m))))

private def a2SlabGamma (m : ℕ) (ξ : ℝ) : Euc5 :=
  mkEuc5 (2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * ξ) (a2SlabY1 m ξ) 0 0 (a2SlabZ m ξ)

private def a2SlabGamma' (m : ℕ) (ξ : ℝ) : Euc5 :=
  mkEuc5 (a2SlabSgn m) (deriv (a2SlabY1 m) ξ) 0 0 (deriv (a2SlabZ m) ξ)

private lemma contDiffOn_a2SlabGamma (m : ℕ) : ContDiffOn ℝ ∞ (a2SlabGamma m) (Set.Ioo 0 2) := by
  have hspec := a2Slab_profile_spec m
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  · exact hspec.2.2.1
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hspec.2.2.2.1

private lemma contDiffOn_a2SlabGamma' (m : ℕ) : ContDiffOn ℝ ∞ (a2SlabGamma' m) (Set.Ioo 0 2) := by
  have hspec := a2Slab_profile_spec m
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiffOn_const
  · exact hspec.2.2.1.deriv_of_isOpen isOpen_Ioo (by simp)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hspec.2.2.2.1.deriv_of_isOpen isOpen_Ioo (by simp)

private lemma a2Slab_contOn_Phi (m : ℕ) :
    ContinuousOn (fun p : ℝ × Euc5 => ⟪a2RefGradF0 (a2SlabGamma m p.1 + p.2), a2SlabGamma' m p.1⟫)
      (Set.Ioo (0 : ℝ) 2 ×ˢ (Set.univ : Set Euc5)) := by
  have h1 : ContinuousOn (fun p : ℝ × Euc5 => a2SlabGamma m p.1 + p.2)
      (Set.Ioo (0 : ℝ) 2 ×ˢ (Set.univ : Set Euc5)) :=
    ((contDiffOn_a2SlabGamma m).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)).add
      continuous_snd.continuousOn
  have h2 : ContinuousOn (fun p : ℝ × Euc5 => a2SlabGamma' m p.1)
      (Set.Ioo (0 : ℝ) 2 ×ˢ (Set.univ : Set Euc5)) :=
    (contDiffOn_a2SlabGamma' m).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact continuous_inner.comp_continuousOn ((contDiff_a2RefGradF0.continuous.comp_continuousOn h1).prodMk h2)

private lemma a2_tube_pos_on_Icc {a b : ℝ} {Φ : ℝ × Euc5 → ℝ}
    (hcont : ContinuousOn Φ (Set.Ioo (0 : ℝ) 2 ×ˢ (Set.univ : Set Euc5)))
    (hab : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2)
    (hpos : ∀ ξ ∈ Set.Icc a b, 0 < Φ (ξ, 0)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ξ ∈ Set.Icc a b, ∀ w : Euc5, ‖w‖ ≤ η → 0 < Φ (ξ, w) := by
  have hloc : ∀ ξ : ℝ, ξ ∈ Set.Icc a b → ∃ δ : ℝ, 0 < δ ∧
      ∀ ξ' : ℝ, |ξ' - ξ| < δ → ∀ w : Euc5, ‖w‖ < δ → 0 < Φ (ξ', w) := by
    intro ξ hξ
    obtain ⟨δ, hδ, hδ_prop⟩ :=
      Metric.continuousOn_iff.mp hcont (ξ, 0) ⟨hab hξ, trivial⟩ (Φ (ξ, 0)) (hpos ξ hξ)
    let δ' : ℝ := min δ (min ξ (2 - ξ))
    have hδ'_pos : 0 < δ' := lt_min hδ (lt_min (hab hξ).1 (by linarith [(hab hξ).2]))
    refine ⟨δ', hδ'_pos, fun ξ' hξ' w hw => ?_⟩
    have hmem : (ξ', w) ∈ Set.Ioo (0 : ℝ) 2 ×ˢ (Set.univ : Set Euc5) := by
      have h1 : δ' ≤ ξ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ' ≤ 2 - ξ := (min_le_right _ _).trans (min_le_right _ _)
      have h3 := abs_lt.mp hξ'
      exact ⟨⟨by linarith, by linarith⟩, trivial⟩
    have hdist : dist (ξ', w) (ξ, (0 : Euc5)) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]
      exact max_lt (hξ'.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
    have hbd := hδ_prop (ξ', w) hmem hdist
    rw [Real.dist_eq, abs_lt] at hbd
    linarith
  let rad : ℝ → ℝ := fun ξ => if h : ξ ∈ Set.Icc a b then Classical.choose (hloc ξ h) else 1
  have hrad_pos : ∀ ξ ∈ Set.Icc a b, 0 < rad ξ := fun ξ hξ => by
    dsimp [rad]; rw [dite_eq_left hξ]; exact (Classical.choose_spec (hloc ξ hξ)).1
  have hrad_prop : ∀ ξ ∈ Set.Icc a b, ∀ ξ' : ℝ, |ξ' - ξ| < rad ξ →
      ∀ w : Euc5, ‖w‖ < rad ξ → 0 < Φ (ξ', w) := fun ξ hξ => by
    dsimp [rad]; rw [dite_eq_left hξ]; exact (Classical.choose_spec (hloc ξ hξ)).2
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := Set.Icc a b) (c := fun ξ => Metric.ball ξ (rad ξ)) (fun _ _ => Metric.isOpen_ball)
    (fun ξ hξ => Set.mem_biUnion hξ (Metric.mem_ball_self (hrad_pos ξ hξ)))
  let sf : Finset ℝ := hs_fin.toFinset
  by_cases hs : sf.Nonempty
  · let rmin : ℝ := sf.inf' hs rad
    have hrmin_pos : 0 < rmin :=
      (Finset.lt_inf'_iff hs).mpr fun c hc => hrad_pos c (hs_sub (hs_fin.mem_toFinset.mp hc))
    refine ⟨min (rmin / 2) (1 / 10), lt_min (half_pos hrmin_pos) (by norm_num), min_le_right _ _, ?_⟩
    intro ξ hξ w hw
    obtain ⟨c, hc, hξc⟩ := Set.mem_iUnion₂.mp (hs_cov hξ)
    have hrc : rmin ≤ rad c := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hc)
    rw [Metric.mem_ball, Real.dist_eq] at hξc
    exact hrad_prop c (hs_sub hc) ξ hξc w (lt_of_le_of_lt (hw.trans (min_le_left _ _)) (by linarith))
  · refine ⟨1 / 10, by norm_num, le_rfl, fun ξ hξ _ _ => ?_⟩
    obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.mp (hs_cov hξ)
    exact (hs ⟨c, hs_fin.mem_toFinset.mpr hc⟩).elim

/-- Existence of a positive tube radius `η ≤ 1 / 10` around the core arc `γ_m` on
`[a_m / 2, 2 - a_m / 2]` on which `⟪a2RefGradF0 (γ_m ξ + w), γ_m' ξ⟫ > 0`. -/
private lemma a2Slab_exists_eta (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ξ ∈ Set.Icc (a2SlabA m / 2) (2 - a2SlabA m / 2),
        ∀ w : Euc5, ‖w‖ ≤ η → 0 < ⟪a2RefGradF0 (a2SlabGamma m ξ + w), a2SlabGamma' m ξ⟫ := by
  have hspec := a2Slab_profile_spec m
  have ha := hspec.1
  exact a2_tube_pos_on_Icc (a2Slab_contOn_Phi m)
    (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    (fun ξ hξ => by
      have hξ_ioo : ξ ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      dsimp only
      rw [add_zero]
      exact (hspec.2.2.2.2.2.2.2 ξ hξ_ioo).2)

private def a2SlabEta (m : ℕ) : ℝ := Classical.choose (a2Slab_exists_eta m)

private lemma a2SlabEta_spec (m : ℕ) :
    0 < a2SlabEta m ∧ a2SlabEta m ≤ 1 / 10 ∧
    ∀ ξ ∈ Set.Icc (a2SlabA m / 2) (2 - a2SlabA m / 2),
      ∀ w : Euc5, ‖w‖ ≤ a2SlabEta m → 0 < ⟪a2RefGradF0 (a2SlabGamma m ξ + w), a2SlabGamma' m ξ⟫ :=
  Classical.choose_spec (a2Slab_exists_eta m)

/-- Longitudinal tube cutoff equal to `0` on `(-∞, a_m / 2] ∪ [2 - a_m / 2, ∞)` and `1` on
`[a_m, 2 - a_m]`. -/
private def a2SlabChiLong (m : ℕ) (ξ : ℝ) : ℝ :=
  Real.smoothTransition ((ξ - a2SlabA m / 2) / (a2SlabA m / 2)) *
    Real.smoothTransition (((2 - a2SlabA m / 2) - ξ) / (a2SlabA m / 2))

private lemma contDiff_a2SlabChiLong (m : ℕ) : ContDiff ℝ ∞ (a2SlabChiLong m) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma a2SlabChiLong_mem_Icc (m : ℕ) (ξ : ℝ) : a2SlabChiLong m ξ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold a2SlabChiLong
  have h1 := Real.smoothTransition.nonneg ((ξ - a2SlabA m / 2) / (a2SlabA m / 2))
  have h2 := Real.smoothTransition.le_one ((ξ - a2SlabA m / 2) / (a2SlabA m / 2))
  have h3 := Real.smoothTransition.nonneg (((2 - a2SlabA m / 2) - ξ) / (a2SlabA m / 2))
  have h4 := Real.smoothTransition.le_one (((2 - a2SlabA m / 2) - ξ) / (a2SlabA m / 2))
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

private lemma a2SlabChiLong_zero_of_le (m : ℕ) {ξ : ℝ} (hξ : ξ ≤ a2SlabA m / 2) :
    a2SlabChiLong m ξ = 0 := by
  have ha := (a2Slab_profile_spec m).1
  unfold a2SlabChiLong
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]

private lemma a2SlabChiLong_zero_of_ge (m : ℕ) {ξ : ℝ} (hξ : 2 - a2SlabA m / 2 ≤ ξ) :
    a2SlabChiLong m ξ = 0 := by
  have ha := (a2Slab_profile_spec m).1
  unfold a2SlabChiLong
  rw [Real.smoothTransition.zero_of_nonpos (x := ((2 - a2SlabA m / 2) - ξ) / (a2SlabA m / 2))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]

private lemma a2SlabChiLong_one_of_mem_Icc (m : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (a2SlabA m) (2 - a2SlabA m)) : a2SlabChiLong m ξ = 1 := by
  have ha := (a2Slab_profile_spec m).1
  unfold a2SlabChiLong
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith [hξ.1]),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith [hξ.2]), mul_one]

/-- Squared transverse distance from `z` to `a2SlabGamma m (a2SlabXi m (z 0))`. -/
private def a2SlabDistSq (m : ℕ) (z : Euc5) : ℝ :=
  (z 1 - a2SlabY1 m (a2SlabXi m (z 0))) ^ 2 + z 2 ^ 2 + z 3 ^ 2 +
    (z 4 - a2SlabZ m (a2SlabXi m (z 0))) ^ 2

/-- Tube cutoff `χ_tube_m z` supported inside `{z | a_m/2 < ξ < 2 - a_m/2 ∧ distSq < η_m^2}`. -/
private def a2SlabChiTube (m : ℕ) (z : Euc5) : ℝ :=
  let ξ := a2SlabXi m (z 0)
  a2SlabChiLong m ξ *
    Real.smoothTransition ((a2SlabEta m ^ 2 - a2SlabDistSq m z) / (a2SlabEta m ^ 2 / 2))

private lemma a2SlabChiTube_mem_Icc (m : ℕ) (z : Euc5) : a2SlabChiTube m z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold a2SlabChiTube; dsimp only
  have h1 := a2SlabChiLong_mem_Icc m (a2SlabXi m (z 0))
  have h2 := Real.smoothTransition.nonneg ((a2SlabEta m ^ 2 - a2SlabDistSq m z) / (a2SlabEta m ^ 2 / 2))
  have h3 := Real.smoothTransition.le_one ((a2SlabEta m ^ 2 - a2SlabDistSq m z) / (a2SlabEta m ^ 2 / 2))
  exact ⟨mul_nonneg h1.1 h2, by nlinarith [h1.1, h1.2]⟩

private lemma a2SlabChiTube_zero_of_dist_ge (m : ℕ) {z : Euc5} (h : a2SlabEta m ^ 2 ≤ a2SlabDistSq m z) :
    a2SlabChiTube m z = 0 := by
  have hη := (a2SlabEta_spec m).1
  unfold a2SlabChiTube; dsimp only
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]

private lemma a2SlabChiTube_on_gamma (m : ℕ) (ξ : ℝ) :
    a2SlabChiTube m (a2SlabGamma m ξ) = a2SlabChiLong m ξ := by
  have hη := (a2SlabEta_spec m).1
  have hxi : a2SlabXi m ((a2SlabGamma m ξ) 0) = ξ := by
    unfold a2SlabXi a2SlabGamma; simp only [mkEuc5_zero]
    have hsq := a2SlabSgn_sq m
    calc a2SlabSgn m * (2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * ξ - 2 * (a2SlabOdd m : ℝ))
        = a2SlabSgn m ^ 2 * ξ := by ring
      _ = ξ := by rw [hsq, one_mul]
  have hds : a2SlabDistSq m (a2SlabGamma m ξ) = 0 := by
    unfold a2SlabDistSq; rw [hxi]; simp [a2SlabGamma]
  unfold a2SlabChiTube; dsimp only; rw [hxi, hds, sub_zero]
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hη]), mul_one]

/-- Global total vector field `a2RefVTotal : Euc5 → Euc5` gluing every connecting tube onto
`a2RefVBirth`. -/
def a2RefVTotal (z : Euc5) : Euc5 :=
  if h : ∃ m : ℕ, 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2 then
    let m := Classical.choose h
    let ξ := a2SlabXi m (z 0)
    let χ := a2SlabChiTube m z
    (1 - χ) • a2RefVBirth z + χ • a2SlabGamma' m ξ
  else a2RefVBirth z

lemma a2RefVTotal_eq_in_slab {m : ℕ} {z : Euc5}
    (hm : 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2) :
    a2RefVTotal z = (1 - a2SlabChiTube m z) • a2RefVBirth z +
      a2SlabChiTube m z • a2SlabGamma' m (a2SlabXi m (z 0)) := by
  have hex : ∃ n : ℕ, 2 * (n : ℝ) < z 0 ∧ z 0 < 2 * (n : ℝ) + 2 := ⟨m, hm⟩
  unfold a2RefVTotal
  rw [dite_eq_left hex]
  have heq : Classical.choose hex = m := a2Slab_unique (Classical.choose_spec hex) hm
  rw [heq]

lemma a2RefVTotal_eq_vBirth_of_not_slab {z : Euc5}
    (hz : ∀ m : ℕ, ¬ (2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2)) :
    a2RefVTotal z = a2RefVBirth z := by
  unfold a2RefVTotal
  have hneg : ¬ ∃ m : ℕ, 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2 := fun ⟨m, hm⟩ => hz m hm
  rw [dite_eq_right hneg]

private lemma a2SlabChiTube_zero_of_out {m : ℕ} {z : Euc5}
    (hm : 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2)
    (hout : 1 / 4 < z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ∨ z 4 ≤ 1 / 2 ∨ 3 / 2 ≤ z 4) :
    a2SlabChiTube m z = 0 := by
  have hξ : a2SlabXi m (z 0) ∈ Set.Ioo (0 : ℝ) 2 := (a2SlabXi_mem_Ioo_iff m (z 0)).mpr hm
  have hbds := (a2Slab_profile_spec m).2.2.2.2.2.2.1 (a2SlabXi m (z 0)) hξ
  have hη_le := (a2SlabEta_spec m).2.1
  have hη_pos := (a2SlabEta_spec m).1
  apply a2SlabChiTube_zero_of_dist_ge m
  unfold a2SlabDistSq
  rcases hout with htrans | hlo | hhi
  · have hy1 : |a2SlabY1 m (a2SlabXi m (z 0))| ≤ 1 / 4 := hbds.1
    by_contra hlt; push Not at hlt
    have h1 : (z 1 - a2SlabY1 m (a2SlabXi m (z 0))) ^ 2 < 1 / 100 := by
      have : a2SlabEta m ^ 2 ≤ 1 / 100 := by nlinarith
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4 - a2SlabZ m (a2SlabXi m (z 0)))]
    have hz1_abs : |z 1 - a2SlabY1 m (a2SlabXi m (z 0))| < 1 / 10 := by
      rw [abs_lt]; constructor <;> nlinarith
    have hz1_le : |z 1| < 7 / 20 := by
      have h1 := abs_le.mp hy1
      have h2 := abs_lt.mp hz1_abs
      rw [abs_lt]; constructor <;> linarith
    have hz1_sq : z 1 ^ 2 < 49 / 400 := by
      have := abs_lt.mp hz1_le; nlinarith
    have hz23 : z 2 ^ 2 + z 3 ^ 2 < 1 / 100 := by
      have : a2SlabEta m ^ 2 ≤ 1 / 100 := by nlinarith
      nlinarith [sq_nonneg (z 1 - a2SlabY1 m (a2SlabXi m (z 0))), sq_nonneg (z 4 - a2SlabZ m (a2SlabXi m (z 0)))]
    linarith
  · have hz_b := abs_le.mp hbds.2
    have hdiff : 3 / 10 ≤ a2SlabZ m (a2SlabXi m (z 0)) - z 4 := by linarith
    have : a2SlabEta m ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith [sq_nonneg (z 1 - a2SlabY1 m (a2SlabXi m (z 0))), sq_nonneg (z 2), sq_nonneg (z 3)]
  · have hz_b := abs_le.mp hbds.2
    have hdiff : 3 / 10 ≤ z 4 - a2SlabZ m (a2SlabXi m (z 0)) := by linarith
    have : a2SlabEta m ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith [sq_nonneg (z 1 - a2SlabY1 m (a2SlabXi m (z 0))), sq_nonneg (z 2), sq_nonneg (z 3)]

lemma a2RefVTotal_eq_six_e4_of_out {z : Euc5}
    (hz : z 0 ≤ -(1 / 2 : ℝ) ∨ 1 / 4 < z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ∨ z 4 ≤ 1 / 2 ∨ 3 / 2 ≤ z 4) :
    a2RefVTotal z = mkEuc5 0 0 0 0 6 := by
  have hvB : a2RefVBirth z = mkEuc5 0 0 0 0 6 := by
    apply a2RefVBirth_eq_six_e4_of_out
    rcases hz with hx0 | htrans | hlo | hhi
    · left; intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [abs_of_neg (by linarith)]; unfold a2RefRho; linarith
    · exact Or.inr (Or.inl htrans)
    · exact Or.inr (Or.inr (Or.inl hlo))
    · exact Or.inr (Or.inr (Or.inr hhi))
  by_cases hex : ∃ m : ℕ, 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2
  · obtain ⟨m, hm⟩ := hex
    rw [a2RefVTotal_eq_in_slab hm]
    rcases hz with hx0 | hrest
    · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith [hm.1]
    · rw [a2SlabChiTube_zero_of_out hm hrest, sub_zero, one_smul, zero_smul, add_zero, hvB]
  · rw [a2RefVTotal_eq_vBirth_of_not_slab (fun m hm => hex ⟨m, hm⟩), hvB]

lemma contDiff_a2RefVTotal : ContDiff ℝ ∞ a2RefVTotal := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hex : ∃ m : ℕ, 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2
  · obtain ⟨m, hm⟩ := hex
    have hopen : IsOpen {w : Euc5 | 2 * (m : ℝ) < w 0 ∧ w 0 < 2 * (m : ℝ) + 2} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous).inter
        (isOpen_lt (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous continuous_const)
    have hev : a2RefVTotal =ᶠ[𝓝 z] fun w =>
        (1 - a2SlabChiTube m w) • a2RefVBirth w + a2SlabChiTube m w • a2SlabGamma' m (a2SlabXi m (w 0)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hm) fun w hw => a2RefVTotal_eq_in_slab hw
    have hxi_cd : ContDiff ℝ ∞ (fun w : Euc5 => a2SlabXi m (w 0)) :=
      contDiff_const.mul ((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).contDiff.sub contDiff_const)
    have hxi_mem : a2SlabXi m (z 0) ∈ Set.Ioo (0 : ℝ) 2 := (a2SlabXi_mem_Ioo_iff m (z 0)).mpr hm
    have hspec := a2Slab_profile_spec m
    have hy1_at : ContDiffAt ℝ ∞ (fun w : Euc5 => a2SlabY1 m (a2SlabXi m (w 0))) z :=
      (hspec.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hxi_mem)).comp z hxi_cd.contDiffAt
    have hz_at : ContDiffAt ℝ ∞ (fun w : Euc5 => a2SlabZ m (a2SlabXi m (w 0))) z :=
      (hspec.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hxi_mem)).comp z hxi_cd.contDiffAt
    have hc : ∀ i : Fin 5, ContDiffAt ℝ ∞ (fun w : Euc5 => w i) z := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt
    have hds_at : ContDiffAt ℝ ∞ (a2SlabDistSq m) z :=
      ((((hc 1).sub hy1_at).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2) |>.add (((hc 4).sub hz_at).pow 2)
    have hchi_at : ContDiffAt ℝ ∞ (a2SlabChiTube m) z :=
      ((contDiff_a2SlabChiLong m).comp hxi_cd).contDiffAt.mul
        ((Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).contDiffAt.comp z hds_at)
    have hgp_at : ContDiffAt ℝ ∞ (fun w : Euc5 => a2SlabGamma' m (a2SlabXi m (w 0))) z :=
      ContDiffAt.comp (g := a2SlabGamma' m) (f := fun w : Euc5 => a2SlabXi m (w 0)) z
        ((contDiffOn_a2SlabGamma' m).contDiffAt (isOpen_Ioo.mem_nhds hxi_mem)) hxi_cd.contDiffAt
    have htot : ContDiffAt ℝ ∞ (fun w =>
        (1 - a2SlabChiTube m w) • a2RefVBirth w + a2SlabChiTube m w • a2SlabGamma' m (a2SlabXi m (w 0))) z :=
      ((contDiffAt_const.sub hchi_at).smul contDiff_a2RefVBirth.contDiffAt).add (hchi_at.smul hgp_at)
    exact htot.congr_of_eventuallyEq hev
  · have hnot : ∀ m : ℕ, ¬ (2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2) := fun m hm => hex ⟨m, hm⟩
    by_cases hneg : z 0 < 0
    · have hopen : IsOpen {w : Euc5 | w 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous continuous_const
      have hev : a2RefVTotal =ᶠ[𝓝 z] a2RefVBirth :=
        Filter.eventually_of_mem (hopen.mem_nhds hneg) fun w hw =>
          a2RefVTotal_eq_vBirth_of_not_slab fun m hm => by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hw' : w 0 < 0 := hw; linarith [hm.1]
      exact contDiff_a2RefVBirth.contDiffAt.congr_of_eventuallyEq hev
    · push Not at hneg
      let n : ℕ := Nat.floor (z 0 / 2)
      have hn_eq : z 0 = 2 * (n : ℝ) := by
        have hle : (n : ℝ) ≤ z 0 / 2 := Nat.floor_le (by linarith)
        have hlt : z 0 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (z 0 / 2)
        have hnotn := hnot n
        by_contra hne
        exact hnotn ⟨by linarith [lt_of_le_of_ne (by linarith : 2 * (n : ℝ) ≤ z 0) (Ne.symm hne)], by linarith⟩
      let r : ℝ := if n = 0 then a2SlabA 0 / 4 else min (a2SlabA (n - 1) / 4) (a2SlabA n / 4)
      have hr_pos : 0 < r := by
        dsimp [r]; split_ifs
        · exact div_pos (a2Slab_profile_spec 0).1 (by norm_num)
        · exact lt_min (div_pos (a2Slab_profile_spec (n - 1)).1 (by norm_num))
            (div_pos (a2Slab_profile_spec n).1 (by norm_num))
      have hopen : IsOpen {w : Euc5 | |w 0 - z 0| < r} :=
        isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous.sub continuous_const))
          continuous_const
      have hev : a2RefVTotal =ᶠ[𝓝 z] a2RefVBirth :=
        Filter.eventually_of_mem (hopen.mem_nhds (by change |z 0 - z 0| < r; simpa using hr_pos)) fun w hw => by
          by_cases hmw : ∃ m : ℕ, 2 * (m : ℝ) < w 0 ∧ w 0 < 2 * (m : ℝ) + 2
          · obtain ⟨m, hm⟩ := hmw
            rw [a2RefVTotal_eq_in_slab hm]
            have hrbd : r < 1 / 2 := by
              dsimp [r]; split_ifs
              · linarith [(a2Slab_profile_spec 0).2.1]
              · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [(a2Slab_profile_spec n).2.1])
            have hw_abs : |w 0 - 2 * (n : ℝ)| < r := by
              simpa only [hn_eq] using (show |w 0 - z 0| < r from hw)
            have hcase : m = n ∨ (n ≠ 0 ∧ m = n - 1) := by
              have h1 := (abs_lt.mp hw_abs).1
              have h2 := (abs_lt.mp hw_abs).2
              by_cases hmn : m = n
              · exact Or.inl hmn
              · right
                have hm_lt : m < n := by
                  by_contra hge; push Not at hge
                  have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (lt_of_le_of_ne hge (Ne.symm hmn))
                  linarith [hm.1]
                refine ⟨by omega, ?_⟩
                by_contra hne'
                have : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show m + 2 ≤ n by omega)
                linarith [hm.2]
            have hchi0 : a2SlabChiLong m (a2SlabXi m (w 0)) = 0 := by
              rcases hcase with hmn | ⟨hn0, hmn⟩
              · rw [hmn]
                have hr_le : r ≤ a2SlabA n / 4 := by
                  dsimp [r]; split_ifs with h0
                  · rw [h0]
                  · exact min_le_right _ _
                rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
                · rw [hk] at hr_le ⊢
                  apply a2SlabChiLong_zero_of_ge (2 * k)
                  unfold a2SlabXi; rw [a2SlabSgn_even, a2SlabOdd_even]
                  have h2 := (abs_lt.mp hw_abs).2; rw [hk] at h2; push_cast at h2 ⊢
                  linarith [(a2Slab_profile_spec (2 * k)).1]
                · rw [hk] at hr_le ⊢
                  apply a2SlabChiLong_zero_of_le (2 * k + 1)
                  unfold a2SlabXi; rw [a2SlabSgn_odd, a2SlabOdd_odd]
                  have h2 := (abs_lt.mp hw_abs).2; rw [hk] at h2; push_cast at h2 ⊢
                  linarith [(a2Slab_profile_spec (2 * k + 1)).1]
              · rw [hmn]
                have hr_le : r ≤ a2SlabA (n - 1) / 4 := by
                  dsimp [r]; rw [ite_eq_right hn0]; exact min_le_left _ _
                have hn_eq1 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
                  have : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
                  exact_mod_cast this.symm
                rcases Nat.even_or_odd' (n - 1) with ⟨k, hk | hk⟩
                · rw [hk] at hr_le ⊢
                  apply a2SlabChiLong_zero_of_le (2 * k)
                  unfold a2SlabXi; rw [a2SlabSgn_even, a2SlabOdd_even]
                  have h1 := (abs_lt.mp hw_abs).1; rw [hn_eq1, hk] at h1; push_cast at h1 ⊢
                  linarith [(a2Slab_profile_spec (2 * k)).1]
                · rw [hk] at hr_le ⊢
                  apply a2SlabChiLong_zero_of_ge (2 * k + 1)
                  unfold a2SlabXi; rw [a2SlabSgn_odd, a2SlabOdd_odd]
                  have h1 := (abs_lt.mp hw_abs).1; rw [hn_eq1, hk] at h1; push_cast at h1 ⊢
                  linarith [(a2Slab_profile_spec (2 * k + 1)).1]
            have hct0 : a2SlabChiTube m w = 0 := by unfold a2SlabChiTube; dsimp only; rw [hchi0, zero_mul]
            rw [hct0, sub_zero, one_smul, zero_smul, add_zero]
          · exact a2RefVTotal_eq_vBirth_of_not_slab (fun m hm => hmw ⟨m, hm⟩)
      exact contDiff_a2RefVBirth.contDiffAt.congr_of_eventuallyEq hev

lemma a2RefVTotal_inner_nonneg (z : Euc5) :
    0 ≤ ⟪a2RefGradF0 z, a2RefVTotal z⟫ ∧
    (0 < ⟪a2RefGradF0 z, a2RefVTotal z⟫ ↔ ∀ n : ℕ, z ≠ a2RefP n ∧ z ≠ a2RefQ n) := by
  have hvB := a2RefVBirth_inner_nonneg z
  by_cases hex : ∃ m : ℕ, 2 * (m : ℝ) < z 0 ∧ z 0 < 2 * (m : ℝ) + 2
  · obtain ⟨m, hm⟩ := hex
    rw [a2RefVTotal_eq_in_slab hm, inner_add_right, inner_smul_right, inner_smul_right]
    have hchi := a2SlabChiTube_mem_Icc m z
    have hne_all : ∀ n : ℕ, z ≠ a2RefP n ∧ z ≠ a2RefQ n := fun n => by
      constructor <;> intro heq <;> subst heq
      · have h0 : (a2RefP n) 0 = 2 * (n : ℝ) := by simp [a2RefP]
        rw [h0] at hm
        have hlt : m < n := by exact_mod_cast (by linarith [hm.1] : (m : ℝ) < (n : ℝ))
        have hgt : n < m + 1 := by exact_mod_cast (by push_cast; linarith [hm.2] : (n : ℝ) < ((m + 1 : ℕ) : ℝ))
        omega
      · have h0 : (a2RefQ n) 0 = 2 * (n : ℝ) := by simp [a2RefQ]
        rw [h0] at hm
        have hlt : m < n := by exact_mod_cast (by linarith [hm.1] : (m : ℝ) < (n : ℝ))
        have hgt : n < m + 1 := by exact_mod_cast (by push_cast; linarith [hm.2] : (n : ℝ) < ((m + 1 : ℕ) : ℝ))
        omega
    have hvB_pos : 0 < ⟪a2RefGradF0 z, a2RefVBirth z⟫ := hvB.2.mpr hne_all
    by_cases hchi0 : a2SlabChiTube m z = 0
    · rw [hchi0, sub_zero, one_mul, zero_mul, add_zero]
      exact ⟨hvB_pos.le, ⟨fun _ => hne_all, fun _ => hvB_pos⟩⟩
    · have hchi_pos : 0 < a2SlabChiTube m z := lt_of_le_of_ne hchi.1 (Ne.symm hchi0)
      have hξ_in : a2SlabXi m (z 0) ∈ Set.Icc (a2SlabA m / 2) (2 - a2SlabA m / 2) := by
        constructor
        · by_contra hlt; push Not at hlt
          have h0 : a2SlabChiTube m z = 0 := by
            unfold a2SlabChiTube; dsimp only; rw [a2SlabChiLong_zero_of_le m hlt.le, zero_mul]
          exact hchi0 h0
        · by_contra hgt; push Not at hgt
          have h0 : a2SlabChiTube m z = 0 := by
            unfold a2SlabChiTube; dsimp only; rw [a2SlabChiLong_zero_of_ge m hgt.le, zero_mul]
          exact hchi0 h0
      have hds_lt : a2SlabDistSq m z < a2SlabEta m ^ 2 := by
        by_contra hge; push Not at hge
        exact hchi0 (a2SlabChiTube_zero_of_dist_ge m hge)
      let w : Euc5 := z - a2SlabGamma m (a2SlabXi m (z 0))
      have hw_norm : ‖w‖ ≤ a2SlabEta m := by
        have hsq : ‖w‖ ^ 2 = a2SlabDistSq m z := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
          have h0 : w 0 = 0 := by
            simp only [w, a2SlabGamma, PiLp.sub_apply, mkEuc5_zero]
            rw [a2SlabXi_inv]; ring
          rw [h0]
          unfold a2SlabDistSq
          simp only [w, a2SlabGamma, PiLp.sub_apply, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four,
            Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, sub_zero]
        nlinarith [norm_nonneg w, (a2SlabEta_spec m).1]
      have hgp_pos : 0 < ⟪a2RefGradF0 z, a2SlabGamma' m (a2SlabXi m (z 0))⟫ := by
        have h1 := (a2SlabEta_spec m).2.2 (a2SlabXi m (z 0)) hξ_in w hw_norm
        rwa [show a2SlabGamma m (a2SlabXi m (z 0)) + w = z from add_sub_cancel _ _] at h1
      have hpos : 0 < (1 - a2SlabChiTube m z) * ⟪a2RefGradF0 z, a2RefVBirth z⟫ +
          a2SlabChiTube m z * ⟪a2RefGradF0 z, a2SlabGamma' m (a2SlabXi m (z 0))⟫ :=
        add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hchi.2]) hvB_pos.le) (mul_pos hchi_pos hgp_pos)
      exact ⟨hpos.le, ⟨fun _ => hne_all, fun _ => hpos⟩⟩
  · rw [a2RefVTotal_eq_vBirth_of_not_slab (fun m hm => hex ⟨m, hm⟩)]
    exact hvB

end A2SlabTubes

/-! ## Section 2: Explicit Global Connecting Integral Curves `a2RefAlpha` and `a2RefBeta` -/

section A2SlabIntegralCurves

/-- Along the core arc `γ_m(ξ)` near `ξ = 0`, `a2RefVBirth` is collinear with `γ_m'` with speed `2 ξ`. -/
private lemma a2RefVBirth_on_slabGamma_left (m : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) (a2SlabA m)) :
    a2RefVBirth (a2SlabGamma m ξ) = (2 * ξ) • a2SlabGamma' m ξ := by
  have hspec := a2Slab_profile_spec m
  have ha_lt := hspec.2.1
  have hend := hspec.2.2.2.2.1
  have hξ_tiny : ξ < 1 / 100 := hξ.2.trans ha_lt
  have hsite : |(a2SlabGamma m ξ) 0 - 2 * (a2SlabOdd m : ℝ)| < 1 / 2 := by
    unfold a2SlabGamma; simp only [mkEuc5_zero, add_sub_cancel_left, abs_mul]
    have hsgn : |a2SlabSgn m| = 1 := by unfold a2SlabSgn; cases a2SlabRight m <;> norm_num
    rw [hsgn, one_mul, abs_of_pos hξ.1]; linarith
  rw [a2RefVBirth_eq_at_site hsite]
  have hy1_eq : a2SlabY1 m ξ = 0 := (hend ξ ⟨hξ.1, hξ.2.le⟩).1
  have hz_eq : a2SlabZ m ξ = a2SiteShift (a2SlabOdd m) + 3 * a2RefDelta / 4 + ξ ^ 2 :=
    (hend ξ ⟨hξ.1, hξ.2.le⟩).2
  have hcoord : a2SiteCoord (a2SlabOdd m) (a2SlabGamma m ξ) =
      mkEuc5 0 (a2SlabSgn m * ξ) 0 0 (3 * a2RefDelta / 4 + ξ ^ 2) := by
    unfold a2SiteCoord a2SlabGamma; rw [a2SiteRot_odd (a2SlabOdd_mod m)]
    apply euc5_ext <;> simp [hy1_eq, hz_eq]; ring
  rw [hcoord]
  have hrp : a2Birth12RPerpSq (mkEuc5 0 (a2SlabSgn m * ξ) 0 0 (3 * a2RefDelta / 4 + ξ ^ 2)) = ξ ^ 2 := by
    unfold a2Birth12RPerpSq; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three]
    have hsq := a2SlabSgn_sq m; nlinarith
  have hxs : a2Birth12XShift (mkEuc5 0 (a2SlabSgn m * ξ) 0 0 (3 * a2RefDelta / 4 + ξ ^ 2)) / a2RefDelta = 3 / 4 := by
    unfold a2Birth12XShift; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have hsq := a2SlabSgn_sq m
    have h1 : 3 * a2RefDelta / 4 + ξ ^ 2 + 0 ^ 2 - ((a2SlabSgn m * ξ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 3 * a2RefDelta / 4 := by
      nlinarith
    rw [h1]; field_simp [a2RefDelta_pos.ne']
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  have hbl := a2Birth12BlendedVF_eq_loc a2RefRho_pos a2RefDelta_pos
    (y := mkEuc5 0 (a2SlabSgn m * ξ) 0 0 (3 * a2RefDelta / 4 + ξ ^ 2))
    (by rw [hrp, hρ2]; nlinarith [hξ.1])
    (by simp only [mkEuc5_four]; rw [abs_of_pos (by have := a2RefDelta_pos; positivity), hρ2]; nlinarith [a2RefDelta_pos, hξ.1])
  rw [hbl]
  have hbd0 : 1 + birthDerivShift (3 / 4) = 0 := (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
  have hdy1 : deriv (a2SlabY1 m) ξ = 0 := by
    have hev : a2SlabY1 m =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht => (hend t ⟨ht.1, ht.2.le⟩).1
    rw [hev.deriv_eq, deriv_const]
  have hdz : deriv (a2SlabZ m) ξ = 2 * ξ := by
    have hev : a2SlabZ m =ᶠ[𝓝 ξ] fun t => a2SiteShift (a2SlabOdd m) + 3 * a2RefDelta / 4 + t ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht => (hend t ⟨ht.1, ht.2.le⟩).2
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ => a2SiteShift (a2SlabOdd m) + 3 * a2RefDelta / 4 + t ^ 2) (2 * ξ) ξ := by
      simpa using ((hasDerivAt_pow 2 ξ).const_add (a2SiteShift (a2SlabOdd m) + 3 * a2RefDelta / 4))
    exact hd.deriv
  unfold a2Birth12LocVF a2SlabGamma'
  rw [hxs, hbd0, hrp, a2SiteRot_odd (a2SlabOdd_mod m), hdy1, hdz]
  apply euc5_ext <;> simp <;> ring

/-- Along the core arc `γ_m(ξ)` near `ξ = 2`, `a2RefVBirth` is collinear with `γ_m'` with speed `2 (2 - ξ)`. -/
private lemma a2RefVBirth_on_slabGamma_right (m : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (2 - a2SlabA m) 2) :
    a2RefVBirth (a2SlabGamma m ξ) = (2 * (2 - ξ)) • a2SlabGamma' m ξ := by
  have hspec := a2Slab_profile_spec m
  have ha_lt := hspec.2.1
  have hend := hspec.2.2.2.2.2.1
  have hu_pos : 0 < 2 - ξ := by linarith [hξ.2]
  have hu_tiny : 2 - ξ < 1 / 100 := by linarith [hξ.1]
  have hdx : (a2SlabGamma m ξ) 0 - 2 * (a2SlabEven m : ℝ) = -(a2SlabSgn m) * (2 - ξ) := by
    unfold a2SlabGamma; simp only [mkEuc5_zero]; linarith [a2Slab_endpoints_eq m]
  have hsite : |(a2SlabGamma m ξ) 0 - 2 * (a2SlabEven m : ℝ)| < 1 / 2 := by
    rw [hdx, abs_mul, abs_neg]
    have hsgn : |a2SlabSgn m| = 1 := by unfold a2SlabSgn; cases a2SlabRight m <;> norm_num
    rw [hsgn, one_mul, abs_of_pos hu_pos]; linarith
  rw [a2RefVBirth_eq_at_site hsite]
  have hy1_eq : a2SlabY1 m ξ = 0 := (hend ξ ⟨hξ.1.le, hξ.2⟩).1
  have hz_eq : a2SlabZ m ξ = a2SiteShift (a2SlabEven m) + 3 * a2RefDelta / 4 - (2 - ξ) ^ 2 :=
    (hend ξ ⟨hξ.1.le, hξ.2⟩).2
  have hcoord : a2SiteCoord (a2SlabEven m) (a2SlabGamma m ξ) =
      mkEuc5 (-(a2SlabSgn m) * (2 - ξ)) 0 0 0 (3 * a2RefDelta / 4 - (2 - ξ) ^ 2) := by
    unfold a2SiteCoord; rw [a2SiteRot_even (a2SlabEven_mod m)]
    apply euc5_ext
    · simpa only [PiLp.sub_apply, mkEuc5_zero] using hdx
    · simp [a2SlabGamma, hy1_eq]
    · simp [a2SlabGamma]
    · simp [a2SlabGamma]
    · simp [a2SlabGamma, hz_eq]; ring
  rw [hcoord]
  have hrp : a2Birth12RPerpSq (mkEuc5 (-(a2SlabSgn m) * (2 - ξ)) 0 0 0 (3 * a2RefDelta / 4 - (2 - ξ) ^ 2)) =
      (2 - ξ) ^ 2 := by
    unfold a2Birth12RPerpSq; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three]
    have hsq := a2SlabSgn_sq m; nlinarith
  have hxs : a2Birth12XShift (mkEuc5 (-(a2SlabSgn m) * (2 - ξ)) 0 0 0 (3 * a2RefDelta / 4 - (2 - ξ) ^ 2)) / a2RefDelta =
      3 / 4 := by
    unfold a2Birth12XShift; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have hsq := a2SlabSgn_sq m
    have h1 : 3 * a2RefDelta / 4 - (2 - ξ) ^ 2 + (-(a2SlabSgn m) * (2 - ξ)) ^ 2 - (0 ^ 2 + 0 ^ 2 + 0 ^ 2) =
        3 * a2RefDelta / 4 := by nlinarith
    rw [h1]; field_simp [a2RefDelta_pos.ne']
  have hρ2 : a2RefRho ^ 2 = 1 / 100 := by unfold a2RefRho; norm_num
  have hbl := a2Birth12BlendedVF_eq_loc a2RefRho_pos a2RefDelta_pos
    (y := mkEuc5 (-(a2SlabSgn m) * (2 - ξ)) 0 0 0 (3 * a2RefDelta / 4 - (2 - ξ) ^ 2))
    (by rw [hrp, hρ2]; nlinarith)
    (by simp only [mkEuc5_four]; rw [abs_le, hρ2]; constructor <;> nlinarith [a2RefDelta_pos])
  rw [hbl]
  have hbd0 : 1 + birthDerivShift (3 / 4) = 0 := (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
  have hdy1 : deriv (a2SlabY1 m) ξ = 0 := by
    have hev : a2SlabY1 m =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht => (hend t ⟨ht.1.le, ht.2⟩).1
    rw [hev.deriv_eq, deriv_const]
  have hdz : deriv (a2SlabZ m) ξ = 2 * (2 - ξ) := by
    have hev : a2SlabZ m =ᶠ[𝓝 ξ] fun t => a2SiteShift (a2SlabEven m) + 3 * a2RefDelta / 4 - (2 - t) ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht => (hend t ⟨ht.1.le, ht.2⟩).2
    rw [hev.deriv_eq]
    have hd_sub : HasDerivAt (fun t : ℝ => 2 - t) (-1 : ℝ) ξ := by simpa using (hasDerivAt_id ξ).const_sub 2
    have hd_sq : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (-(2 * (2 - ξ))) ξ :=
      (hd_sub.pow 2).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ => a2SiteShift (a2SlabEven m) + 3 * a2RefDelta / 4 - (2 - t) ^ 2)
        (2 * (2 - ξ)) ξ :=
      (hd_sq.const_sub (a2SiteShift (a2SlabEven m) + 3 * a2RefDelta / 4)).congr_deriv (by ring)
    exact hd.deriv
  unfold a2Birth12LocVF a2SlabGamma'
  rw [hxs, hbd0, hrp, a2SiteRot_even (a2SlabEven_mod m), hdy1, hdz]
  apply euc5_ext <;> simp <;> ring

/-- Exact positive speed scalar `λ_m(ξ)` satisfying `a2RefVTotal (γ_m ξ) = λ_m(ξ) • γ_m'(ξ)` on `(0, 2)`. -/
private def a2SlabSpeed (m : ℕ) (ξ : ℝ) : ℝ :=
  if ξ < 1 then (1 - a2SlabChiLong m ξ) * (2 * ξ) + a2SlabChiLong m ξ
  else (1 - a2SlabChiLong m ξ) * (2 * (2 - ξ)) + a2SlabChiLong m ξ

private lemma contDiffOn_a2SlabSpeed (m : ℕ) : ContDiffOn ℝ ∞ (a2SlabSpeed m) (Set.Ioo 0 2) := by
  have ha_lt := (a2Slab_profile_spec m).2.1
  intro ξ hξ
  by_cases hL : ξ < 1 / 2
  · have hev : a2SlabSpeed m =ᶠ[𝓝 ξ] fun t => (1 - a2SlabChiLong m t) * (2 * t) + a2SlabChiLong m t :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hL) fun t ht => by
        dsimp [a2SlabSpeed]; rw [ite_eq_left (by linarith [show t < 1 / 2 from ht])]
    exact (((contDiff_const.sub (contDiff_a2SlabChiLong m)).mul (contDiff_const.mul contDiff_id)).add
      (contDiff_a2SlabChiLong m)).contDiffAt.congr_of_eventuallyEq hev |>.contDiffWithinAt
  · by_cases hR : 3 / 2 < ξ
    · have hev : a2SlabSpeed m =ᶠ[𝓝 ξ] fun t => (1 - a2SlabChiLong m t) * (2 * (2 - t)) + a2SlabChiLong m t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR) fun t ht => by
          dsimp [a2SlabSpeed]; rw [ite_eq_right (by linarith [show (3 / 2 : ℝ) < t from ht])]
      exact (((contDiff_const.sub (contDiff_a2SlabChiLong m)).mul
        (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
        (contDiff_a2SlabChiLong m)).contDiffAt.congr_of_eventuallyEq hev |>.contDiffWithinAt
    · push Not at hL hR
      have ha_lt := (a2Slab_profile_spec m).2.1
      have hev : a2SlabSpeed m =ᶠ[𝓝 ξ] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨(by linarith : (1 / 4 : ℝ) < ξ), (by linarith : ξ < 7 / 4)⟩)
          fun t ht => by
            have h1 := a2SlabChiLong_one_of_mem_Icc m (ξ := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
            dsimp [a2SlabSpeed]; split_ifs <;> rw [h1] <;> ring
      exact contDiffAt_const.congr_of_eventuallyEq hev |>.contDiffWithinAt

private lemma a2SlabSpeed_pos (m : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 2) : 0 < a2SlabSpeed m ξ := by
  have hχ := a2SlabChiLong_mem_Icc m ξ
  unfold a2SlabSpeed; split_ifs with h1
  · by_cases hc : a2SlabChiLong m ξ = 0
    · rw [hc]; linarith [hξ.1]
    · have hcp : 0 < a2SlabChiLong m ξ := lt_of_le_of_ne hχ.1 (Ne.symm hc)
      nlinarith [hξ.1, hχ.2]
  · by_cases hc : a2SlabChiLong m ξ = 0
    · rw [hc]; linarith [hξ.2]
    · have hcp : 0 < a2SlabChiLong m ξ := lt_of_le_of_ne hχ.1 (Ne.symm hc)
      nlinarith [hξ.2, hχ.2]

private lemma a2RefVTotal_on_slabGamma (m : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 2) :
    a2RefVTotal (a2SlabGamma m ξ) = a2SlabSpeed m ξ • a2SlabGamma' m ξ := by
  have hspec := a2Slab_profile_spec m
  have ha_lt := hspec.2.1
  have hxi : a2SlabXi m ((a2SlabGamma m ξ) 0) = ξ := by
    unfold a2SlabXi a2SlabGamma; simp only [mkEuc5_zero]
    have hsq := a2SlabSgn_sq m
    calc a2SlabSgn m * (2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * ξ - 2 * (a2SlabOdd m : ℝ))
        = a2SlabSgn m ^ 2 * ξ := by ring
      _ = ξ := by rw [hsq, one_mul]
  have hslab : 2 * (m : ℝ) < (a2SlabGamma m ξ) 0 ∧ (a2SlabGamma m ξ) 0 < 2 * (m : ℝ) + 2 :=
    (a2SlabXi_mem_Ioo_iff m ((a2SlabGamma m ξ) 0)).mp (by rw [hxi]; exact hξ)
  rw [a2RefVTotal_eq_in_slab hslab, a2SlabChiTube_on_gamma m ξ, hxi]
  by_cases hL : ξ < a2SlabA m
  · rw [a2RefVBirth_on_slabGamma_left m ⟨hξ.1, hL⟩]
    unfold a2SlabSpeed; rw [ite_eq_left (by linarith)]; module
  · by_cases hR : 2 - a2SlabA m < ξ
    · rw [a2RefVBirth_on_slabGamma_right m ⟨hR, hξ.2⟩]
      unfold a2SlabSpeed; rw [ite_eq_right (by linarith)]; module
    · push Not at hL hR
      have h1 := a2SlabChiLong_one_of_mem_Icc m ⟨hL, hR⟩
      rw [h1, sub_self, zero_smul, zero_add, one_smul]
      unfold a2SlabSpeed; split_ifs <;> rw [h1] <;> simp

/-- Interior membership of `a2FromZ (a2RefP n)` in `a2GlobChart.target`. -/
private lemma a2FromZ_a2RefP_mem_target (n : ℕ) : a2FromZ (a2RefP n) ∈ a2GlobChart.target := by
  rw [a2GlobChart_target]
  have hsh := abs_le.mp (a2SiteShift_close_one n)
  have hδ := a2RefDelta_pos; have hδ_le := a2RefDelta_le
  change ((a2SiteShift n + 3 * a2RefDelta / 4) + 1 / 2) / 6 ∈ Set.Ioo (0 : ℝ) 1
  exact ⟨by linarith, by linarith⟩

/-- Interior membership of `a2FromZ (a2RefQ n)` in `a2GlobChart.target`. -/
private lemma a2FromZ_a2RefQ_mem_target (n : ℕ) : a2FromZ (a2RefQ n) ∈ a2GlobChart.target := by
  rw [a2GlobChart_target]
  have hsh := abs_le.mp (a2SiteShift_close_one n)
  have hδ := a2RefDelta_pos; have hδ_le := a2RefDelta_le
  change ((a2SiteShift n - 3 * a2RefDelta / 4) + 1 / 2) / 6 ∈ Set.Ioo (0 : ℝ) 1
  exact ⟨by linarith, by linarith⟩

/-- Exact global `a2LiftVF a2RefVTotal`-integral curve on slab `m` flowing from `a2RefP (a2SlabOdd m)`
at `-∞` to `a2RefP (a2SlabEven m)` at `+∞`. -/
private lemma a2_exists_slab_integral_curve (m : ℕ) :
    ∃ α : ℝ → CappedInterior (Set.univ : Set Euc4),
      (a2LiftVF a2RefVTotal contDiff_a2RefVTotal).IsIntegralCurve α Set.univ ∧
      Tendsto α atBot (𝓝 (a2GlobChart.symm (a2FromZ (a2RefP (a2SlabOdd m))))) ∧
      Tendsto α atTop (𝓝 (a2GlobChart.symm (a2FromZ (a2RefP (a2SlabEven m))))) := by
  have hspec := a2Slab_profile_spec m
  have ha := hspec.1
  have ha_lt := hspec.2.1
  let invLam : ℝ → ℝ := fun ξ => (a2SlabSpeed m ξ)⁻¹
  have hinv_cd : ContDiffOn ℝ ∞ invLam (Set.Ioo 0 2) :=
    (contDiffOn_a2SlabSpeed m).inv fun ξ hξ => (a2SlabSpeed_pos m hξ).ne'
  let T : ℝ → ℝ := fun ξ => ∫ s in (1 : ℝ)..ξ, invLam s
  have hint_on : ∀ a b : ℝ, a ∈ Set.Ioo (0 : ℝ) 2 → b ∈ Set.Ioo (0 : ℝ) 2 →
      IntervalIntegrable invLam volume a b := fun a b ha_m hb_m =>
    (hinv_cd.continuousOn.mono (by
      rcases le_total a b with hle | hge
      · rw [Set.uIcc_of_le hle]; exact fun t ht => ⟨lt_of_lt_of_le ha_m.1 ht.1, lt_of_le_of_lt ht.2 hb_m.2⟩
      · rw [Set.uIcc_of_ge hge]; exact fun t ht => ⟨lt_of_lt_of_le hb_m.1 ht.1, lt_of_le_of_lt ht.2 ha_m.2⟩)).intervalIntegrable
  have hT_d : ∀ ξ ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt T (invLam ξ) ξ ∧ 0 < invLam ξ := fun ξ hξ => by
    let ε : ℝ := min (ξ / 2) ((2 - ξ) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith [hξ.1]) (by linarith [hξ.2])
    let g : ℝ → ℝ := fun t => invLam (max (ξ - ε) (min (ξ + ε) t))
    have hg_cont : Continuous g :=
      hinv_cd.continuousOn.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) fun t => by
          have h1 : ξ - ε ≤ max (ξ - ε) (min (ξ + ε) t) := le_max_left _ _
          have h2 : max (ξ - ε) (min (ξ + ε) t) ≤ ξ + ε := max_le (by linarith) (min_le_left _ _)
          have h3 : ε ≤ ξ / 2 := min_le_left _ _
          have h4 : ε ≤ (2 - ξ) / 2 := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
    have hg_eq : ∀ t ∈ Set.Ioo (ξ - ε) (ξ + ε), g t = invLam t := fun t ht => by
      dsimp [g]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    have h1 : HasDerivAt (fun u => T ξ + ∫ s in ξ..u, g s) (g ξ) ξ :=
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) ξ ξ)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hg_cont.continuousAt).const_add (T ξ)
    have hT_ev : T =ᶠ[𝓝 ξ] fun u => T ξ + ∫ s in ξ..u, g s := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨(by linarith : ξ - ε < ξ), (by linarith : ξ < ξ + ε)⟩] with u hu
      have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 2 := by
        have h3 : ε ≤ ξ / 2 := min_le_left _ _
        have h4 : ε ≤ (2 - ξ) / 2 := min_le_right _ _
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_on 1 ξ ⟨by norm_num, by norm_num⟩ hξ) (hint_on ξ u hξ hu_ioo)
      have hcongr : EqOn invLam g (uIcc ξ u) := fun s hs => by
        refine (hg_eq s ?_).symm
        rcases le_total ξ u with hle | hge
        · rw [Set.uIcc_of_le hle] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hu.2⟩
        · rw [Set.uIcc_of_ge hge] at hs; exact ⟨lt_of_lt_of_le hu.1 hs.1, by linarith [hs.2]⟩
      change T ξ + ∫ s in ξ..u, invLam s = T u at hadd
      rw [← hadd, intervalIntegral.integral_congr hcongr]
    rw [hg_eq ξ ⟨by linarith, by linarith⟩] at h1
    exact ⟨h1.congr_of_eventuallyEq hT_ev, inv_pos.mpr (a2SlabSpeed_pos m hξ)⟩
  have hT_cd : ContDiffOn ℝ ∞ T (Set.Ioo 0 2) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.mpr (continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun ⟨ξ, hξ⟩ => (hT_d ξ hξ).1.continuousAt.comp continuous_subtype_val.continuousAt))
    | succ k _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun ξ hξ => (hT_d ξ hξ).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (hinv_cd.of_le (by simp)).congr fun ξ hξ => (hT_d ξ hξ).1.deriv
  have hT_bot : Tendsto T (𝓝[>] (0 : ℝ)) atBot := by
    set c := a2SlabA m / 2
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < 1 := by dsimp [c]; linarith
    have hev : T =ᶠ[𝓝[>] (0 : ℝ)] fun ξ => T c + (1 / 2 : ℝ) * (Real.log ξ - Real.log c) := by
      filter_upwards [Ioo_mem_nhdsGT hc_pos] with ξ hξ
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_on 1 c ⟨by norm_num, by norm_num⟩ ⟨hc_pos, by linarith⟩)
        (hint_on c ξ ⟨hc_pos, by linarith⟩ ⟨hξ.1, by linarith [hξ.2]⟩)
      have hcongr : EqOn invLam (fun s => (1 / 2 : ℝ) * s⁻¹) (uIcc c ξ) := fun s hs => by
        rw [Set.uIcc_of_ge hξ.2.le] at hs
        have h0 := a2SlabChiLong_zero_of_le m hs.2
        have hs_pos : 0 < s := lt_of_lt_of_le hξ.1 hs.1
        unfold invLam a2SlabSpeed; rw [ite_eq_left (by linarith [hs.2]), h0]; field_simp [hs_pos.ne']; ring
      have hint_s : IntervalIntegrable (fun s : ℝ => (1 / 2 : ℝ) * s⁻¹) volume c ξ :=
        ((continuousOn_const.mul (continuousOn_inv₀.mono (fun s hs => by
          rw [Set.uIcc_of_ge hξ.2.le] at hs; exact (lt_of_lt_of_le hξ.1 hs.1).ne')))).intervalIntegrable
      have hftc : ∫ s in c..ξ, (1 / 2 : ℝ) * s⁻¹ = (1 / 2 : ℝ) * Real.log ξ - (1 / 2 : ℝ) * Real.log c :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
          rw [Set.uIcc_of_ge hξ.2.le] at hs
          exact (Real.hasDerivAt_log (lt_of_lt_of_le hξ.1 hs.1).ne').const_mul (1 / 2 : ℝ)) hint_s
      change T c + ∫ s in c..ξ, invLam s = T ξ at hadd
      rw [← hadd, intervalIntegral.integral_congr hcongr, hftc]; ring
    refine Filter.Tendsto.congr' hev.symm ?_
    rw [Filter.tendsto_atBot]
    intro B
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
      (Filter.eventually_le_atBot (2 * (B - T c) + Real.log c))] with ξ hξ
    linarith
  have hT_top : Tendsto T (𝓝[<] (2 : ℝ)) atTop := by
    set c := 2 - a2SlabA m / 2
    have hc_gt : 1 < c := by dsimp [c]; linarith
    have hc_lt : c < 2 := by dsimp [c]; linarith
    have hev : T =ᶠ[𝓝[<] (2 : ℝ)] fun ξ => T c + (1 / 2 : ℝ) * (Real.log (2 - c) - Real.log (2 - ξ)) := by
      filter_upwards [Ioo_mem_nhdsLT hc_lt] with ξ hξ
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_on 1 c ⟨by norm_num, by norm_num⟩ ⟨by linarith, hc_lt⟩)
        (hint_on c ξ ⟨by linarith, hc_lt⟩ ⟨by linarith [hξ.1], hξ.2⟩)
      have hcongr : EqOn invLam (fun s => (1 / 2 : ℝ) * (2 - s)⁻¹) (uIcc c ξ) := fun s hs => by
        rw [Set.uIcc_of_le hξ.1.le] at hs
        have h0 := a2SlabChiLong_zero_of_ge m hs.1
        have h2s : 0 < 2 - s := by linarith [hs.2, hξ.2]
        unfold invLam a2SlabSpeed; rw [ite_eq_right (by linarith [hs.1]), h0]; field_simp [h2s.ne']; ring
      have hint_s : IntervalIntegrable (fun s : ℝ => (1 / 2 : ℝ) * (2 - s)⁻¹) volume c ξ :=
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ (fun s hs => by
          rw [Set.uIcc_of_le hξ.1.le] at hs; exact (by linarith [hs.2, hξ.2] : 2 - s ≠ 0))))).intervalIntegrable
      have hftc : ∫ s in c..ξ, (1 / 2 : ℝ) * (2 - s)⁻¹ =
          (-(1 / 2 : ℝ) * Real.log (2 - ξ)) - (-(1 / 2 : ℝ) * Real.log (2 - c)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
          rw [Set.uIcc_of_le hξ.1.le] at hs
          have h2s : 2 - s ≠ 0 := by linarith [hs.2, hξ.2]
          have hd_sub : HasDerivAt (fun t : ℝ => 2 - t) (-1 : ℝ) s := by simpa using (hasDerivAt_id s).const_sub 2
          have hd_log : HasDerivAt (fun t : ℝ => Real.log (2 - t)) (-(2 - s)⁻¹) s := by
            simpa only [Function.comp_def] using ((Real.hasDerivAt_log h2s).comp s hd_sub).congr_deriv (by ring)
          exact (hd_log.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)) hint_s
      change T c + ∫ s in c..ξ, invLam s = T ξ at hadd
      rw [← hadd, intervalIntegral.integral_congr hcongr, hftc]; ring
    refine Filter.Tendsto.congr' hev.symm ?_
    have h2sub : Tendsto (fun ξ : ℝ => 2 - ξ) (𝓝[<] (2 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun ξ hξ => Set.mem_Ioi.mpr (sub_pos.mpr hξ)⟩
      have hcont : ContinuousAt (fun ξ : ℝ => 2 - ξ) 2 := (continuous_const.sub continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(Real.tendsto_log_nhdsGT_zero.comp h2sub).eventually
      (Filter.eventually_le_atBot (Real.log (2 - c) - 2 * (B - T c)))] with ξ hξ
    change Real.log (2 - ξ) ≤ Real.log (2 - c) - 2 * (B - T c) at hξ
    linarith
  obtain ⟨φ, hφ_mem, _, hφ_d, hφ_bot, hφ_top⟩ :=
    a2_exists_smooth_inv_univ (by norm_num : (0 : ℝ) < 2) hT_cd hT_d hT_bot hT_top
  let γ_z : ℝ → Euc5 := fun t => a2SlabGamma m (φ t)
  have hγ_bd : ∀ t : ℝ, γ_z t 4 ∈ Set.Ioo (-(1 / 2 : ℝ)) (11 / 2) := fun t => by
    have hb := abs_le.mp (hspec.2.2.2.2.2.2.1 (φ t) (hφ_mem t)).2
    change a2SlabZ m (φ t) ∈ Set.Ioo (-(1 / 2 : ℝ)) (11 / 2)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_z (a2RefVTotal (γ_z t)) t := fun t => by
    have hd_g : HasDerivAt (a2SlabGamma m) (a2SlabGamma' m (φ t)) (φ t) :=
      (hspec.2.2.2.2.2.2.2 (φ t) (hφ_mem t)).1
    have hinv_eq : 1 / invLam (φ t) = a2SlabSpeed m (φ t) := by simp [invLam]
    have hd_phi : HasDerivAt φ (a2SlabSpeed m (φ t)) t := hinv_eq ▸ hφ_d t
    have hcomp := hd_g.scomp t hd_phi
    simpa only [γ_z, Function.comp_def, a2RefVTotal_on_slabGamma m (hφ_mem t)] using hcomp
  refine ⟨fun t => a2GlobChart.symm (a2FromZ (γ_z t)),
    a2LiftVF_isIntegralCurve_of_z contDiff_a2RefVTotal hγ_bd hγ_deriv, ?_, ?_⟩
  · have hlim_z : Tendsto γ_z atBot (𝓝 (a2RefP (a2SlabOdd m))) := by
      let gL : ℝ → Euc5 := fun ξ =>
        mkEuc5 (2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * ξ) 0 0 0
          (a2SiteShift (a2SlabOdd m) + 3 * a2RefDelta / 4 + ξ ^ 2)
      have hgL_cont : Continuous gL := by
        let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
          (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
        refine toEuc.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const.add (continuous_const.mul continuous_id)
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.add (continuous_id.pow 2)
      have hgL0 : gL 0 = a2RefP (a2SlabOdd m) := by apply euc5_ext <;> simp [gL, a2RefP]
      have hev : γ_z =ᶠ[atBot] fun t => gL (φ t) := by
        filter_upwards [hφ_bot.eventually (Iio_mem_nhds ha)] with t ht
        have hmem := hφ_mem t
        have hend := hspec.2.2.2.2.1 (φ t) ⟨hmem.1, ht.le⟩
        change a2SlabGamma m (φ t) = gL (φ t)
        unfold a2SlabGamma; rw [hend.1, hend.2]
      exact ((hgL0 ▸ hgL_cont.continuousAt.tendsto).comp hφ_bot).congr' hev.symm
    have hcont_symm : ContinuousAt (fun z => a2GlobChart.symm (a2FromZ z)) (a2RefP (a2SlabOdd m)) :=
      (a2GlobChart.continuousOn_symm.continuousAt
        (a2GlobChart.open_target.mem_nhds (a2FromZ_a2RefP_mem_target (a2SlabOdd m)))).comp
        contDiff_a2FromZ.continuous.continuousAt
    exact hcont_symm.tendsto.comp hlim_z
  · have hlim_z : Tendsto γ_z atTop (𝓝 (a2RefP (a2SlabEven m))) := by
      let gR : ℝ → Euc5 := fun ξ =>
        mkEuc5 (2 * (a2SlabOdd m : ℝ) + a2SlabSgn m * ξ) 0 0 0
          (a2SiteShift (a2SlabEven m) + 3 * a2RefDelta / 4 - (2 - ξ) ^ 2)
      have hgR_cont : Continuous gR := by
        let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
          (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
        refine toEuc.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const.add (continuous_const.mul continuous_id)
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.sub ((continuous_const.sub continuous_id).pow 2)
      have hgR2 : gR 2 = a2RefP (a2SlabEven m) := by
        apply euc5_ext
        · simp [gR, a2RefP, a2Slab_endpoints_eq m]
        · simp [gR, a2RefP]
        · simp [gR, a2RefP]
        · simp [gR, a2RefP]
        · simp [gR, a2RefP]
      have hev : γ_z =ᶠ[atTop] fun t => gR (φ t) := by
        filter_upwards [hφ_top.eventually (Ioi_mem_nhds (by linarith : 2 - a2SlabA m < 2))] with t ht
        have hmem := hφ_mem t
        have hend := hspec.2.2.2.2.2.1 (φ t) ⟨ht.le, hmem.2⟩
        change a2SlabGamma m (φ t) = gR (φ t)
        unfold a2SlabGamma; rw [hend.1, hend.2]
      exact ((hgR2 ▸ hgR_cont.continuousAt.tendsto).comp hφ_top).congr' hev.symm
    have hcont_symm : ContinuousAt (fun z => a2GlobChart.symm (a2FromZ z)) (a2RefP (a2SlabEven m)) :=
      (a2GlobChart.continuousOn_symm.continuousAt
        (a2GlobChart.open_target.mem_nhds (a2FromZ_a2RefP_mem_target (a2SlabEven m)))).comp
        contDiff_a2FromZ.continuous.continuousAt
    exact hcont_symm.tendsto.comp hlim_z

end A2SlabIntegralCurves

/-! ## Section 3: Uniform Trajectory Spread Bound `|r_sm (γ b) - r_sm (γ a)| ≤ 7` -/

section A2UniformSpread

/-- 1D weak upper barrier: if `g' ≤ 0` whenever `|g t - L| ≤ η` and `g a < L`, then `g t < L` on `[a, b]`. -/
private lemma a2_upper_barrier_Icc {g : ℝ → ℝ} {a b L η : ℝ} (_hab : a ≤ b) (hη : 0 < η)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_neg : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
    (ha : g a < L) : ∀ t ∈ Set.Icc a b, g t < L := by
  intro t ht
  by_contra hge; push Not at hge
  let A : Set ℝ := Set.Icc a b ∩ g ⁻¹' Set.Ici L
  have hA_cpt : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      Set.inter_subset_left
  obtain ⟨t₀, ht₀A, ht₀_min⟩ := hA_cpt.exists_isMinOn ⟨t, ht, hge⟩ continuousOn_id
  have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀A.1.1 fun hEq => by
    have hLa : L ≤ g a := hEq ▸ ht₀A.2
    linarith
  have hgt₀_eq : g t₀ = L := by
    refine le_antisymm ?_ ht₀A.2
    by_contra hgt; push Not at hgt
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hg_cont t₀ ht₀A.1).eventually (Ioi_mem_nhds hgt)))
    let s := max a (t₀ - r / 2)
    have hs_lt : s < t₀ := max_lt ht₀_gt (by linarith)
    have hs_Icc : s ∈ Set.Icc a b := ⟨le_max_left _ _, le_trans hs_lt.le ht₀A.1.2⟩
    have hs_dist : dist s t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right a (t₀ - r / 2)]
    exact not_lt.mpr (ht₀_min ⟨hs_Icc, (hr hs_dist hs_Icc).le⟩) hs_lt
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hg_cont t₀ ht₀A.1).eventually (Metric.ball_mem_nhds (g t₀) hη)))
  let t₁ := max ((a + t₀) / 2) (t₀ - r / 2)
  have ht₁_gt : a < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (by linarith) (by linarith)
  have ht₁_Icc : t₁ ∈ Set.Icc a b := ⟨ht₁_gt.le, le_trans ht₁_lt.le ht₀A.1.2⟩
  have hgt₁_lt : g t₁ < L := by
    by_contra hge1; push Not at hge1; exact not_lt.mpr (ht₀_min ⟨ht₁_Icc, hge1⟩) ht₁_lt
  have hsub : Set.Icc t₁ t₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc ht₁_gt.le ht₀A.1.2
  have hball_on : ∀ c ∈ Set.Ioo t₁ t₀, c ∈ Set.Ioo a b ∧ |g c - L| ≤ η := fun c hc => by
    refine ⟨⟨lt_trans ht₁_gt hc.1, lt_of_lt_of_le hc.2 ht₀A.1.2⟩, ?_⟩
    have hc_dist : dist c t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]; linarith [le_max_right ((a + t₀) / 2) (t₀ - r / 2), hc.1]
    have hb := hr hc_dist (hsub ⟨hc.1.le, hc.2.le⟩)
    rw [Real.dist_eq, hgt₀_eq] at hb; exact hb.le
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => deriv g x) ht₁_lt (hg_cont.mono hsub)
    (fun c hc => by
      obtain ⟨d, _, hd⟩ := hg_neg c (hball_on c hc).1 (hball_on c hc).2
      rwa [hd.deriv])
  obtain ⟨d, hd_le, hd⟩ := hg_neg c (hball_on c hc).1 (hball_on c hc).2
  rw [hd.deriv] at hslope
  have hpos : 0 < (g t₀ - g t₁) / (t₀ - t₁) := div_pos (by linarith) (sub_pos.mpr ht₁_lt)
  linarith

/-- 1D weak lower barrier by negating `a2_upper_barrier_Icc`. -/
private lemma a2_lower_barrier_Icc {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_pos : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t)
    (ha : L < g a) : ∀ t ∈ Set.Icc a b, L < g t := by
  intro t ht
  have h := a2_upper_barrier_Icc (g := fun s => -g s) (L := -L) hab hη hg_cont.neg
    (fun s hs hball => by
      have hball' : |g s - L| ≤ η := by
        have heq : -g s - -L = -(g s - L) := by ring
        rwa [heq, abs_neg] at hball
      obtain ⟨d, hd_nn, hd⟩ := hg_pos s hs hball'
      exact ⟨-d, by linarith, hd.neg⟩)
    (by linarith) t ht
  linarith

private lemma a2RefVTotal_coord0_le_zero_even (k : ℕ) {z : Euc5}
    (hz : |z 0 - (4 * (k : ℝ) + 1)| ≤ 1 / 2) : (a2RefVTotal z) 0 ≤ 0 := by
  have habs := abs_le.mp hz
  have hm : 2 * ((2 * k : ℕ) : ℝ) < z 0 ∧ z 0 < 2 * ((2 * k : ℕ) : ℝ) + 2 := by
    push_cast; exact ⟨by linarith, by linarith⟩
  have hvB : a2RefVBirth z = mkEuc5 0 0 0 0 6 := by
    apply a2RefVBirth_eq_six_e4_of_out; left; intro n
    unfold a2RefRho
    rcases le_or_gt n (2 * k) with hle | hgt
    · have hn : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hle
      rw [abs_of_pos (by linarith)]; linarith
    · have hn : 2 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_neg (by linarith)]; linarith
  rw [a2RefVTotal_eq_in_slab hm, hvB]
  have hchi := (a2SlabChiTube_mem_Icc (2 * k) z).1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc5_zero, mul_zero, zero_add,
    a2SlabGamma', a2SlabSgn_even]
  linarith

private lemma a2RefVTotal_coord0_ge_zero_odd (k : ℕ) {z : Euc5}
    (hz : |z 0 - (4 * (k : ℝ) + 3)| ≤ 1 / 2) : 0 ≤ (a2RefVTotal z) 0 := by
  have habs := abs_le.mp hz
  have hm : 2 * ((2 * k + 1 : ℕ) : ℝ) < z 0 ∧ z 0 < 2 * ((2 * k + 1 : ℕ) : ℝ) + 2 := by
    push_cast; exact ⟨by linarith, by linarith⟩
  have hvB : a2RefVBirth z = mkEuc5 0 0 0 0 6 := by
    apply a2RefVBirth_eq_six_e4_of_out; left; intro n
    unfold a2RefRho
    rcases le_or_gt n (2 * k + 1) with hle | hgt
    · have hn : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hle
      rw [abs_of_pos (by linarith)]; linarith
    · have hn : 2 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_neg (by linarith)]; linarith
  rw [a2RefVTotal_eq_in_slab hm, hvB]
  have hchi := (a2SlabChiTube_mem_Icc (2 * k + 1) z).1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc5_zero, mul_zero, zero_add,
    a2SlabGamma', a2SlabSgn_odd]
  linarith

/-- Uniform spread bound `|a2Euc4Rsm (γ b) - a2Euc4Rsm (γ a)| ≤ 10` along every positive-collinear
curve of `a2LiftVF a2RefVTotal contDiff_a2RefVTotal`. -/
lemma a2RefX_spread_le_ten {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior (Set.univ : Set Euc4)}
    (hγ : IsPosCollinearCurve (a2LiftVF a2RefVTotal contDiff_a2RefVTotal) γ a b) :
    |a2Euc4Rsm (γ b).1 - a2Euc4Rsm (γ a).1| ≤ 10 := by
  let X := a2LiftVF a2RefVTotal contDiff_a2RefVTotal
  let gz : ℝ → Euc5 := fun t => a2ToZ (a2GlobChart (γ t))
  have hgz_cont : ContinuousOn gz (Set.Icc a b) :=
    contDiff_a2ToZ.continuous.comp_continuousOn
      (a2GlobChart.continuousOn.comp hγ.1 fun _ _ => by simp [a2GlobChart_source])
  have hgz_d : ∀ t ∈ Set.Ioo a b, ∃ c : ℝ, 0 < c ∧ HasDerivAt gz (c • a2RefVTotal (gz t)) t := fun t ht => by
    obtain ⟨c, hc, hd⟩ := hγ.2 t ht
    have hsrc : γ t ∈ a2GlobChart.source := by simp [a2GlobChart_source]
    have htgt : a2GlobChart (γ t) ∈ a2GlobChart.target := a2GlobChart.map_source hsrc
    have hd_g := hd a2GlobChart a2GlobChart_mem_maximalAtlas hsrc
    rw [a2LiftVF_chartVec_glob a2RefVTotal contDiff_a2RefVTotal htgt] at hd_g
    have hcomp := (hasFDerivAt_a2ToZ (a2GlobChart (γ t))).comp_hasDerivAt t hd_g
    have hcomp' : HasDerivAt gz (a2ToZLin (c • a2ToZLin.symm (a2RefVTotal (gz t)))) t := hcomp
    rw [map_smul, a2ToZLin.apply_symm_apply] at hcomp'
    exact ⟨c, hc, hcomp'⟩
  have hcoord_d : ∀ (i : Fin 5) {t : ℝ}, t ∈ Set.Ioo a b →
      ∃ c : ℝ, 0 < c ∧ HasDerivAt (fun s => gz s i) (c * (a2RefVTotal (gz t)) i) t := fun i t ht => by
    obtain ⟨c, hc, hd⟩ := hgz_d t ht
    refine ⟨c, hc, ?_⟩
    have hpr : HasDerivAt (fun s => gz s i) ((c • a2RefVTotal (gz t)) i) t :=
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
    simpa only [PiLp.smul_apply, smul_eq_mul] using hpr
  have hcoord_cont : ∀ i : Fin 5, ContinuousOn (fun s => gz s i) (Set.Icc a b) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp_continuousOn hgz_cont
  -- Step 1: Bound `|gz b 0 - gz a 0| ≤ 8`.
  have hx0_bd : |gz b 0 - gz a 0| ≤ 8 := by
    by_cases hneg : gz a 0 < -1
    · have hlt : ∀ t ∈ Set.Icc a b, gz t 0 < -1 :=
        a2_upper_barrier_Icc (L := -1) (η := 1 / 2) hab (by norm_num) (hcoord_cont 0)
          (fun t ht hb => by
            obtain ⟨c, _, hd⟩ := hcoord_d 0 ht
            have hv := a2RefVTotal_eq_six_e4_of_out (z := gz t) (Or.inl (by linarith [(abs_le.mp hb).2]))
            rw [hv] at hd; simp only [mkEuc5_zero, mul_zero] at hd
            exact ⟨0, le_rfl, hd⟩) hneg
      have hconst : gz b 0 = gz a 0 := by
        rcases eq_or_lt_of_le hab with rfl | hlt_ab
        · rfl
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => gz s 0) (fun _ => (0 : ℝ))
            hlt_ab (hcoord_cont 0) (fun s hs => by
              obtain ⟨c, _, hd⟩ := hcoord_d 0 hs
              have hlt_s := hlt s ⟨hs.1.le, hs.2.le⟩
              have hv := a2RefVTotal_eq_six_e4_of_out (z := gz s) (Or.inl (by linarith))
              rw [hv] at hd; simpa only [mkEuc5_zero, mul_zero] using hd)
          have h0 : (gz b 0 - gz a 0) / (b - a) = 0 := hslope.symm
          exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hlt_ab.ne'))
      rw [hconst, sub_self, abs_zero]; norm_num
    · push Not at hneg
      -- Upper bound: `gz b 0 < 4 * k_hi + 1 ≤ gz a 0 + 8`
      let k_hi : ℕ := Nat.floor ((gz a 0 + 3) / 4) + 1
      have hk_hi_gt : gz a 0 < 4 * (k_hi : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one ((gz a 0 + 3) / 4)
        dsimp [k_hi]; push_cast; linarith
      have hk_hi_le : 4 * (k_hi : ℝ) + 1 ≤ gz a 0 + 8 := by
        have hle := Nat.floor_le (by linarith : (0 : ℝ) ≤ (gz a 0 + 3) / 4)
        dsimp [k_hi]; push_cast; linarith
      have hup : gz b 0 < 4 * (k_hi : ℝ) + 1 :=
        a2_upper_barrier_Icc (L := 4 * (k_hi : ℝ) + 1) (η := 1 / 2) hab (by norm_num) (hcoord_cont 0)
          (fun t ht hb => by
            obtain ⟨c, hc, hd⟩ := hcoord_d 0 ht
            exact ⟨c * (a2RefVTotal (gz t)) 0,
              mul_nonpos_of_nonneg_of_nonpos hc.le (a2RefVTotal_coord0_le_zero_even k_hi hb), hd⟩)
          hk_hi_gt b (Set.right_mem_Icc.mpr hab)
      -- Lower bound: `gz a 0 - 8 ≤ gz b 0`
      have hlo : gz a 0 - 8 ≤ gz b 0 := by
        by_cases hgt3 : 3 < gz a 0
        · let k_lo : ℕ := Nat.floor ((gz a 0 - 3) / 4)
          have hk_lo_lt : 4 * (k_lo : ℝ) + 3 ≤ gz a 0 := by
            have hle := Nat.floor_le (by linarith : (0 : ℝ) ≤ (gz a 0 - 3) / 4)
            dsimp [k_lo]; linarith
          have hk_lo_ge : gz a 0 - 4 < 4 * (k_lo : ℝ) + 3 := by
            have hlt := Nat.lt_floor_add_one ((gz a 0 - 3) / 4)
            dsimp [k_lo]; linarith
          by_cases heq : 4 * (k_lo : ℝ) + 3 = gz a 0
          · -- Step one barrier left (or use `-1` if `k_lo = 0`)
            by_cases hk0 : k_lo = 0
            · have ha3 : gz a 0 = 3 := by rw [hk0] at heq; norm_num at heq; linarith
              have hlow := a2_lower_barrier_Icc (L := -1) (η := 1 / 2) hab (by norm_num) (hcoord_cont 0)
                (fun t ht hb => by
                  obtain ⟨c, _, hd⟩ := hcoord_d 0 ht
                  have hv := a2RefVTotal_eq_six_e4_of_out (z := gz t) (Or.inl (by linarith [(abs_le.mp hb).2]))
                  rw [hv] at hd; simp only [mkEuc5_zero, mul_zero] at hd; exact ⟨0, le_rfl, hd⟩)
                (by linarith) b (Set.right_mem_Icc.mpr hab)
              linarith
            · have hkl1 : (4 * ((k_lo - 1 : ℕ) : ℝ) + 3) < gz a 0 := by
                have : ((k_lo - 1 : ℕ) : ℝ) + 1 = (k_lo : ℝ) := by exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
                linarith
              have hlow := a2_lower_barrier_Icc (L := 4 * ((k_lo - 1 : ℕ) : ℝ) + 3) (η := 1 / 2) hab (by norm_num)
                (hcoord_cont 0) (fun t ht hb => by
                  obtain ⟨c, hc, hd⟩ := hcoord_d 0 ht
                  exact ⟨c * (a2RefVTotal (gz t)) 0,
                    mul_nonneg hc.le (a2RefVTotal_coord0_ge_zero_odd (k_lo - 1) hb), hd⟩)
                hkl1 b (Set.right_mem_Icc.mpr hab)
              have : ((k_lo - 1 : ℕ) : ℝ) + 1 = (k_lo : ℝ) := by exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
              linarith
          · have hlow := a2_lower_barrier_Icc (L := 4 * (k_lo : ℝ) + 3) (η := 1 / 2) hab (by norm_num)
              (hcoord_cont 0) (fun t ht hb => by
                obtain ⟨c, hc, hd⟩ := hcoord_d 0 ht
                exact ⟨c * (a2RefVTotal (gz t)) 0,
                  mul_nonneg hc.le (a2RefVTotal_coord0_ge_zero_odd k_lo hb), hd⟩)
              (lt_of_le_of_ne hk_lo_lt heq) b (Set.right_mem_Icc.mpr hab)
            linarith
        · push Not at hgt3
          have hlow := a2_lower_barrier_Icc (L := -(3 / 2 : ℝ)) (η := 1 / 2) hab (by norm_num) (hcoord_cont 0)
            (fun t ht hb => by
              obtain ⟨c, _, hd⟩ := hcoord_d 0 ht
              have hv := a2RefVTotal_eq_six_e4_of_out (z := gz t) (Or.inl (by linarith [(abs_le.mp hb).2]))
              rw [hv] at hd; simp only [mkEuc5_zero, mul_zero] at hd; exact ⟨0, le_rfl, hd⟩)
            (by linarith) b (Set.right_mem_Icc.mpr hab)
          linarith
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  -- Step 2: Bound transverse displacement `√((Δx₁)² + (Δx₂)² + (Δx₃)²) ≤ 2`.
  let gT : ℝ → ℝ := fun t => gz t 1 ^ 2 + gz t 2 ^ 2 + gz t 3 ^ 2
  have hgT_cont : ContinuousOn gT (Set.Icc a b) :=
    (((hcoord_cont 1).pow 2).add ((hcoord_cont 2).pow 2)).add ((hcoord_cont 3).pow 2)
  have hgT_zero : ∀ t ∈ Set.Ioo a b, 1 / 4 < gT t → HasDerivAt gT 0 t ∧
      HasDerivAt (fun s => gz s 1) 0 t ∧ HasDerivAt (fun s => gz s 2) 0 t ∧ HasDerivAt (fun s => gz s 3) 0 t :=
    fun t ht hgt => by
      obtain ⟨c, _, hd1⟩ := hcoord_d 1 ht
      obtain ⟨c2, _, hd2⟩ := hcoord_d 2 ht
      obtain ⟨c3, _, hd3⟩ := hcoord_d 3 ht
      have hv := a2RefVTotal_eq_six_e4_of_out (z := gz t) (Or.inr (Or.inl hgt))
      rw [hv] at hd1 hd2 hd3
      simp only [mkEuc5_one, mkEuc5_two, mkEuc5_three, mul_zero] at hd1 hd2 hd3
      have hdg : HasDerivAt gT 0 t := by
        convert (((hd1.pow 2).add (hd2.pow 2)).add (hd3.pow 2)) using 1; ring
      exact ⟨hdg, hd1, hd2, hd3⟩
  have htrans_sq : (gz b 1 - gz a 1) ^ 2 + (gz b 2 - gz a 2) ^ 2 + (gz b 3 - gz a 3) ^ 2 ≤ 4 := by
    by_cases hgt : 1 / 4 < gT a
    · let L := 1 / 4 + (gT a - 1 / 4) / 2
      have hL_gt : 1 / 4 < L := by dsimp [L]; linarith
      have hL_lt : L < gT a := by dsimp [L]; linarith
      have hall_gt : ∀ t ∈ Set.Icc a b, L < gT t :=
        a2_lower_barrier_Icc (L := L) (η := (L - 1 / 4) / 2) hab (by linarith) hgT_cont
          (fun t ht hb => ⟨0, le_rfl, (hgT_zero t ht (by linarith [(abs_le.mp hb).1])).1⟩) hL_lt
      have hci : ∀ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3) → gz b i = gz a i := fun i hi => by
        rcases eq_or_lt_of_le hab with rfl | hlt_ab
        · rfl
        · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => gz s i) (fun _ => (0 : ℝ))
            hlt_ab (hcoord_cont i) (fun s hs => by
              have h0 := hgT_zero s hs (lt_trans hL_gt (hall_gt s ⟨hs.1.le, hs.2.le⟩))
              rcases hi with rfl | rfl | rfl
              · exact h0.2.1
              · exact h0.2.2.1
              · exact h0.2.2.2)
          exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt_ab.ne'))
      rw [hci 1 (Or.inl rfl), hci 2 (Or.inr (Or.inl rfl)), hci 3 (Or.inr (Or.inr rfl))]; norm_num
    · push Not at hgt
      have hup : gT b < 1 / 3 :=
        a2_upper_barrier_Icc (L := 1 / 3) (η := 1 / 20) hab (by norm_num) hgT_cont
          (fun t ht hb => ⟨0, le_rfl, (hgT_zero t ht (by linarith [(abs_le.mp hb).1])).1⟩)
          (by linarith) b (Set.right_mem_Icc.mpr hab)
      have hcs : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by nlinarith [sq_nonneg (u + v)]
      have h1 := hcs (gz b 1) (gz a 1)
      have h2 := hcs (gz b 2) (gz a 2)
      have h3 := hcs (gz b 3) (gz a 3)
      dsimp [gT] at hgt hup
      linarith
  -- Step 3: Combine via `a2Euc4Rsm_lipschitz`.
  have hnorm_le : ‖(γ b).1.1.1 - (γ a).1.1.1‖ ≤ 10 := by
    have hsq : ‖(γ b).1.1.1 - (γ a).1.1.1‖ ^ 2 =
        (gz b 0 - gz a 0) ^ 2 + (gz b 1 - gz a 1) ^ 2 + (gz b 2 - gz a 2) ^ 2 + (gz b 3 - gz a 3) ^ 2 := by
      have hc0 : ∀ t : ℝ, (γ t).1.1.1 0 = gz t 0 := fun _ => rfl
      have hc1 : ∀ t : ℝ, (γ t).1.1.1 1 = gz t 1 := fun _ => rfl
      have hc2 : ∀ t : ℝ, (γ t).1.1.1 2 = gz t 2 := fun _ => rfl
      have hc3 : ∀ t : ℝ, (γ t).1.1.1 3 = gz t 3 := fun _ => rfl
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc0, hc1, hc2, hc3]
    have hx0_sq : (gz b 0 - gz a 0) ^ 2 ≤ 64 := by have := abs_le.mp hx0_bd; nlinarith
    nlinarith [norm_nonneg ((γ b).1.1.1 - (γ a).1.1.1)]
  exact (a2Euc4Rsm_lipschitz (γ b).1 (γ a).1).trans hnorm_le

end A2UniformSpread

/-! ## Section 4: Countermodel Assembly `(a2RefS, a2RefC)` and Unconditional Refutation -/

section A2CountermodelAndRefutation

/-- Final reparametrized Euclidean height function `F_z = a2HeightReparam a2RefC0 ∘ a2RefF0`. -/
def a2RefF (z : Euc5) : ℝ := a2HeightReparam a2RefC0 (a2RefF0 z)

/-- Euclidean gradient of `a2RefF`. -/
def a2RefGradF (z : Euc5) : Euc5 :=
  a2HeightReparamDeriv a2RefC0 (a2RefF0 z) • a2RefGradF0 z

private lemma contDiff_a2RefF : ContDiff ℝ ∞ a2RefF :=
  (contDiff_a2HeightReparam a2RefC0).comp contDiff_a2RefF0

private lemma hasFDerivAt_a2RefF (z : Euc5) :
    HasFDerivAt a2RefF (innerSL ℝ (a2RefGradF z)) z := by
  have hcomp := (hasDerivAt_a2HeightReparam a2RefC0 (a2RefF0 z)).comp_hasFDerivAt z (hasFDerivAt_a2RefF0 z)
  refine hcomp.congr_fderiv ?_
  ext v; simp [a2RefGradF, innerSL_apply_apply]

private lemma a2RefF_critical_iff (z : Euc5) :
    fderiv ℝ a2RefF z = 0 ↔ ∃ n : ℕ, z = a2RefP n ∨ z = a2RefQ n := by
  rw [(hasFDerivAt_a2RefF z).fderiv]
  have hderiv_pos : 0 < a2HeightReparamDeriv a2RefC0 (a2RefF0 z) :=
    lt_of_lt_of_le (by norm_num) (a2HeightReparamDeriv_ge_half a2RefC0_pos a2RefC0_le _)
  constructor
  · intro h0
    have hg0 : a2RefGradF z = 0 := (InnerProductSpace.toDual ℝ Euc5).injective (by rw [map_zero]; exact h0)
    have h0' : a2RefGradF0 z = 0 := (smul_eq_zero.mp hg0).resolve_left hderiv_pos.ne'
    exact (a2RefF0_critical_iff z).mp h0'
  · intro hex
    have h0' : a2RefGradF0 z = 0 := (a2RefF0_critical_iff z).mpr hex
    rw [show a2RefGradF z = 0 by simp [a2RefGradF, h0'], map_zero]

/-- Exact values of `a2RefF` at `a2RefP (2k)`, `a2RefP (2k + 1)`, and `a2RefQ n`. -/
private lemma a2RefF_at_P_even (k : ℕ) : a2RefF (a2RefP (2 * k)) = a2ZigZagHeightEven k := by
  have hprops := a2HeightReparam_properties a2RefC0_pos a2RefC0_le
  have hF0 := a2RefF0_at_P (2 * k)
  have hbd := a2RefH'_bounds (2 * k)
  have hε := a2RefEps_pos
  have hmem : a2RefF0 (a2RefP (2 * k)) ∈ Set.Icc (1 - 4 * (a2RefC0 / 4) / 5) 1 := by
    rw [hF0]; change a2RefH' (2 * k) ∈ Set.Icc (1 - 4 * a2RefEps / 5) 1
    exact ⟨by linarith [hbd.1], hbd.2.le⟩
  unfold a2RefF; rw [hprops.2.1 _ hmem, hF0, a2RefH'_even]; unfold a2ZigZagHeightEven
  change 1 + 1 / (5 * a2RefEps) * (1 - 5 * a2RefEps * (9 / (10 * (k : ℝ) + 100)) - 1) = _
  field_simp [hε.ne']; ring

private lemma a2RefF_at_P_odd (k : ℕ) : a2RefF (a2RefP (2 * k + 1)) = a2ZigZagHeightOdd k := by
  have hprops := a2HeightReparam_properties a2RefC0_pos a2RefC0_le
  have hF0 := a2RefF0_at_P (2 * k + 1)
  have hbd := a2RefH'_bounds (2 * k + 1)
  have hε := a2RefEps_pos
  have hmem : a2RefF0 (a2RefP (2 * k + 1)) ∈ Set.Icc (1 - 4 * (a2RefC0 / 4) / 5) 1 := by
    rw [hF0]; change a2RefH' (2 * k + 1) ∈ Set.Icc (1 - 4 * a2RefEps / 5) 1
    exact ⟨by linarith [hbd.1], hbd.2.le⟩
  unfold a2RefF; rw [hprops.2.1 _ hmem, hF0, a2RefH'_odd]; unfold a2ZigZagHeightOdd
  change 1 + 1 / (5 * a2RefEps) * (1 - 5 * a2RefEps * (10 / (10 * (k : ℝ) + 100)) - 1) = _
  field_simp [hε.ne']; ring

private lemma a2RefF_at_Q_bounds (n : ℕ) :
    a2RefF (a2RefQ n) ∈ Set.Ioo (7 / 4 : ℝ) (9 / 4) := by
  have hprops := a2HeightReparam_properties a2RefC0_pos a2RefC0_le
  have hF0 := a2RefF0_at_Q n
  have hbd := a2RefH'_bounds n
  have hε := a2RefEps_pos; have hε_le := a2RefEps_le
  have hc0 : a2RefC0 = 4 * a2RefEps := by unfold a2RefEps; ring
  have hdiv : a2RefC0 / 4 = a2RefEps := rfl
  have hmem : a2RefF0 (a2RefQ n) ∈ Set.Icc (1 + 3 * (a2RefC0 / 4)) (1 + 5 * (a2RefC0 / 4)) := by
    rw [hdiv, hF0, hc0]
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  unfold a2RefF; rw [hprops.2.2.1 _ hmem, hdiv, hF0, hc0]
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

private lemma a2RefF_eq_z4_of_le_zero_or_ge_five {z : Euc5} (hz : z 4 ≤ 0 ∨ 5 ≤ z 4) :
    a2RefF z = z 4 := by
  have hprops := a2HeightReparam_properties a2RefC0_pos a2RefC0_le
  rcases hz with hle | hge
  · have h0 : a2RefF0 z = z 4 := a2RefF0_eq_z4_of_out (Or.inr (Or.inl (by linarith)))
    unfold a2RefF; rw [h0]; exact hprops.1 (z 4) hle
  · have h0 : a2RefF0 z = z 4 := a2RefF0_eq_z4_of_out (Or.inr (Or.inr (by linarith)))
    unfold a2RefF; rw [h0]; exact hprops.2.2.2 (z 4) hge

private lemma a2RefF_int_bounds {z : Euc5} (hz : -(1 / 2 : ℝ) < z 4 ∧ z 4 < 11 / 2) :
    -(1 / 2 : ℝ) < a2RefF z ∧ a2RefF z < 11 / 2 := by
  have h0_bd : -(1 / 2 : ℝ) < a2RefF0 z ∧ a2RefF0 z < 11 / 2 := by
    by_cases hmid : z 4 ≤ 1 / 2 ∨ 3 / 2 ≤ z 4
    · rw [a2RefF0_eq_z4_of_out (Or.inr hmid)]; exact hz
    · push Not at hmid
      by_cases hex : ∃ n : ℕ, |z 0 - 2 * (n : ℝ)| < 1 / 2
      · obtain ⟨n, hn⟩ := hex
        rw [a2RefF0_eq_at_site hn]; unfold a2LocalBirth12Fun; rw [a2SiteCoord_four]
        have hb0 := Real.smoothTransition.nonneg ((a2RefRho ^ 2 - a2Birth12RPerpSq (a2SiteCoord n z)) / (a2RefRho ^ 2 / 2))
        have hb1 := Real.smoothTransition.le_one ((a2RefRho ^ 2 - a2Birth12RPerpSq (a2SiteCoord n z)) / (a2RefRho ^ 2 / 2))
        have hbd := abs_le.mp (abs_birthDelta_le_four (a2Birth12XShift (a2SiteCoord n z) / a2RefDelta))
        have hδ := a2RefDelta_pos; have hδ_le := a2RefDelta_le
        have hprod : |birthRadBump a2RefRho (a2Birth12RPerpSq (a2SiteCoord n z)) *
            (a2RefDelta * birthDelta (a2Birth12XShift (a2SiteCoord n z) / a2RefDelta))| ≤ 4 * a2RefDelta := by
          unfold birthRadBump
          rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_pos hδ]
          have h1 : |birthDelta (a2Birth12XShift (a2SiteCoord n z) / a2RefDelta)| ≤ 4 :=
            abs_birthDelta_le_four _
          have h2 : a2RefDelta * |birthDelta (a2Birth12XShift (a2SiteCoord n z) / a2RefDelta)| ≤ 4 * a2RefDelta := by
            nlinarith
          have h3 : 0 ≤ a2RefDelta * |birthDelta (a2Birth12XShift (a2SiteCoord n z) / a2RefDelta)| :=
            mul_nonneg hδ.le (abs_nonneg _)
          nlinarith
        have hpa := abs_le.mp hprod
        exact ⟨by linarith [hmid.1, hpa.1], by linarith [hmid.2, hpa.2]⟩
      · unfold a2RefF0; rw [dite_eq_right hex]; exact hz
  have hmono := a2HeightReparam_strictMono a2RefC0_pos a2RefC0_le
  have hprops := a2HeightReparam_properties a2RefC0_pos a2RefC0_le
  unfold a2RefF
  exact ⟨by simpa only [hprops.1 (-(1 / 2)) (by norm_num)] using hmono h0_bd.1,
    by simpa only [hprops.2.2.2 (11 / 2) (by norm_num)] using hmono h0_bd.2⟩

/-- Diagonal Hessian derivative of `a2RefGradF` at `a2RefP n` and `a2RefQ n`. -/
private lemma hasFDerivAt_a2RefGradF_crit (n : ℕ) (isP : Bool) :
    let p : Euc5 := if isP then a2RefP n else a2RefQ n
    let scale : ℝ := if isP then 1 / (5 * a2RefEps) else 1
    let c4 : ℝ := if isP then 8 / a2RefDelta else -(8 / a2RefDelta)
    let d : Fin 5 → ℝ := fun i =>
      scale * if i = 0 then (if n % 2 = 0 then -2 else 2)
      else if i = 1 then (if n % 2 = 0 then 2 else -2)
      else if i = 4 then c4 else 2
    HasFDerivAt a2RefGradF
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Euc5 => mkEuc5 (d 0 * v 0) (d 1 * v 1) (d 2 * v 2) (d 3 * v 3) (d 4 * v 4)
           map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
           map_smul' := fun (r : ℝ) v => by apply euc5_ext <;> simp <;> ring } : Euc5 →ₗ[ℝ] Euc5)) p := by
  intro p scale c4 d
  have hprops := a2HeightReparam_properties a2RefC0_pos a2RefC0_le
  have hε := a2RefEps_pos
  have hp_site : |p 0 - 2 * (n : ℝ)| < 1 / 2 := by dsimp [p]; cases isP <;> simp [a2RefP, a2RefQ]
  have hopen_site : IsOpen {z : Euc5 | |z 0 - 2 * (n : ℝ)| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous.sub continuous_const))
      continuous_const
  -- Near `p`, `a2RefF =ᶠ fun z => const + scale * a2RefF0 z`, so `a2RefGradF =ᶠ scale • a2RefGradF0`.
  have hgrad_ev : a2RefGradF =ᶠ[𝓝 p] fun z => scale • a2SiteRot n (a2GradLocalBirth12Fun a2RefRho a2RefDelta (a2SiteCoord n z)) := by
    have hderiv_ev : ∀ᶠ z in 𝓝 p, a2HeightReparamDeriv a2RefC0 (a2RefF0 z) = scale := by
      cases isP
      · simp only [Bool.false_eq_true, ↓reduceIte, p, scale]
        have hF0 := a2RefF0_at_Q n
        have hbd := a2RefH'_bounds n
        have hc0 : a2RefC0 = 4 * a2RefEps := by unfold a2RefEps; ring
        have hmem : a2RefF0 (a2RefQ n) ∈ Set.Ioo (1 + 3 * a2RefEps) (1 + 5 * a2RefEps) := by
          rw [hF0, hc0]; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
        filter_upwards [(contDiff_a2RefF0.continuous.continuousAt (x := a2RefQ n)).eventually
          (isOpen_Ioo.mem_nhds hmem)] with z hz
        have hlin : a2HeightReparam a2RefC0 =ᶠ[𝓝 (a2RefF0 z)] fun s => 2 + (s - (1 + 3 * a2RefEps)) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun s hs =>
            hprops.2.2.1 s ⟨hs.1.le, hs.2.le⟩
        rw [← (hasDerivAt_a2HeightReparam a2RefC0 (a2RefF0 z)).deriv, hlin.deriv_eq]
        have hd : HasDerivAt (fun s : ℝ => 2 + (s - (1 + 3 * a2RefEps))) 1 (a2RefF0 z) := by
          simpa using ((hasDerivAt_id (a2RefF0 z)).sub_const (1 + 3 * a2RefEps)).const_add 2
        exact hd.deriv
      · simp only [↓reduceIte, p, scale]
        have hF0 := a2RefF0_at_P n
        have hbd := a2RefH'_bounds n
        have hmem : a2RefF0 (a2RefP n) ∈ Set.Ioo (1 - 4 * a2RefEps / 5) 1 := by
          rw [hF0]; exact ⟨by linarith [hbd.1], hbd.2⟩
        filter_upwards [(contDiff_a2RefF0.continuous.continuousAt (x := a2RefP n)).eventually
          (isOpen_Ioo.mem_nhds hmem)] with z hz
        have hlin : a2HeightReparam a2RefC0 =ᶠ[𝓝 (a2RefF0 z)] fun s => 1 + (1 / (5 * a2RefEps)) * (s - 1) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun s hs =>
            hprops.2.1 s ⟨hs.1.le, hs.2.le⟩
        rw [← (hasDerivAt_a2HeightReparam a2RefC0 (a2RefF0 z)).deriv, hlin.deriv_eq]
        have hd : HasDerivAt (fun s : ℝ => 1 + (1 / (5 * a2RefEps)) * (s - 1)) (1 / (5 * a2RefEps)) (a2RefF0 z) := by
          simpa using (((hasDerivAt_id (a2RefF0 z)).sub_const 1).const_mul (1 / (5 * a2RefEps))).const_add 1
        exact hd.deriv
    filter_upwards [hderiv_ev, hopen_site.mem_nhds hp_site] with z hz_d hz_site
    unfold a2RefGradF; rw [hz_d, a2RefGradF0_eq_at_site hz_site]
  let s : ℝ := if isP then 3 / 4 else -(3 / 4)
  have hs : s = 3 / 4 ∨ s = -(3 / 4) := by dsimp [s]; cases isP <;> simp
  have hcoord_p : a2SiteCoord n p = mkEuc5 0 0 0 0 (s * a2RefDelta) := by
    dsimp [p, s]; cases isP
    · simp only [Bool.false_eq_true, ↓reduceIte, a2SiteCoord_a2RefQ, a2Birth12_p2]
      apply euc5_ext <;> (simp; try ring)
    · simp only [↓reduceIte, a2SiteCoord_a2RefP, a2Birth12_p1]
      apply euc5_ext <;> (simp; try ring)
  have hloc_fd := hasFDerivAt_a2GradLocalBirth12Fun_crit a2RefRho_pos a2RefDelta_pos hs
  rw [← hcoord_p] at hloc_fd
  have hcomp := (((a2SiteRot n).toContinuousLinearEquiv.hasFDerivAt.comp _
    (hloc_fd.comp p (hasFDerivAt_a2SiteCoord n p))).const_smul scale)
  refine (hcomp.congr_of_eventuallyEq hgrad_ev).congr_fderiv ?_
  ext v i
  have hc4_eq : (if s = 3 / 4 then 8 / a2RefDelta else -(8 / a2RefDelta)) = c4 := by
    dsimp [s, c4]; cases isP <;> simp; norm_num
  by_cases he : n % 2 = 0
  · fin_cases i <;>
      simp [d, he, a2SiteRot_even he, hc4_eq] <;> ring
  · fin_cases i <;>
      simp [d, he, a2SiteRot_odd he, hc4_eq] <;> ring

private def a2RefW_P (n : ℕ) : CappedInterior (Set.univ : Set Euc4) :=
  a2GlobChart.symm (a2FromZ (a2RefP n))

private def a2RefW_Q (n : ℕ) : CappedInterior (Set.univ : Set Euc4) :=
  a2GlobChart.symm (a2FromZ (a2RefQ n))

private lemma a2ToZ_a2RefW_P (n : ℕ) : a2ToZ (a2GlobChart (a2RefW_P n)) = a2RefP n := by
  unfold a2RefW_P; rw [a2GlobChart.right_inv (a2FromZ_a2RefP_mem_target n), a2ToZ_a2FromZ]

private lemma a2ToZ_a2RefW_Q (n : ℕ) : a2ToZ (a2GlobChart (a2RefW_Q n)) = a2RefQ n := by
  unfold a2RefW_Q; rw [a2GlobChart.right_inv (a2FromZ_a2RefQ_mem_target n), a2ToZ_a2FromZ]

private lemma a2RefP_ne_Q (m n : ℕ) : a2RefP m ≠ a2RefQ n := by
  intro h
  have h0 := congrArg (fun z : Euc5 => z 0) h
  have h4 := congrArg (fun z : Euc5 => z 4) h
  simp only [a2RefP, a2RefQ, mkEuc5_zero, mkEuc5_four] at h0 h4
  have hmn : m = n := by exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  subst hmn; linarith [a2RefDelta_pos]

private lemma a2_diag_bijective {d0 d1 d2 d3 d4 : ℝ}
    (h0 : d0 ≠ 0) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (h4 : d4 ≠ 0) :
    Function.Bijective
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Euc5 => mkEuc5 (d0 * v 0) (d1 * v 1) (d2 * v 2) (d3 * v 3) (d4 * v 4)
           map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
           map_smul' := fun (r : ℝ) v => by apply euc5_ext <;> simp <;> ring } : Euc5 →ₗ[ℝ] Euc5)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun u : Euc5 => mkEuc5 (u 0 / d0) (u 1 / d1) (u 2 / d2) (u 3 / d3) (u 4 / d4),
      fun v => by
        apply euc5_ext <;> simp [mul_div_cancel_left₀ _ h0, mul_div_cancel_left₀ _ h1,
          mul_div_cancel_left₀ _ h2, mul_div_cancel_left₀ _ h3, mul_div_cancel_left₀ _ h4],
      fun u => by
        apply euc5_ext <;> simp [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h1,
          mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h4]⟩

private lemma a2RefF_isMorse :
    IsMorse 5 (a2LiftFun a2RefF ∘ (Subtype.val : CappedInterior (Set.univ : Set Euc4) → CappedCylinder (Set.univ : Set Euc4))) := by
  intro w _ hw
  rw [a2LiftFun_isNondegenerateCrit_iff contDiff_a2RefF w]
  have hfd0 : fderiv ℝ a2RefF (a2ToZ (a2GlobChart w)) = 0 :=
    (a2LiftFun_isCriticalPt_iff contDiff_a2RefF w).mp hw
  refine ⟨hfd0, ?_⟩
  obtain ⟨n, hP | hQ⟩ := (a2RefF_critical_iff _).mp hfd0
  · have hhess := hasFDerivAt_a2RefGradF_crit n true
    dsimp only [↓reduceIte] at hhess
    have hfd_eq : fderiv ℝ a2RefF = fun z => innerSL ℝ (a2RefGradF z) :=
      funext fun z => (hasFDerivAt_a2RefF z).fderiv
    rw [hfd_eq, hP]
    have hdual : HasFDerivAt (fun z => innerSL ℝ (a2RefGradF z))
        ((InnerProductSpace.toDual ℝ Euc5).toContinuousLinearEquiv.toContinuousLinearMap.comp _) (a2RefP n) :=
      (InnerProductSpace.toDual ℝ Euc5).toContinuousLinearEquiv.hasFDerivAt.comp (a2RefP n) hhess
    rw [hdual.fderiv]
    refine (InnerProductSpace.toDual ℝ Euc5).bijective.comp (a2_diag_bijective ?_ ?_ ?_ ?_ ?_) <;>
      (by_cases he : n % 2 = 0 <;> simp [he, a2RefEps_pos.ne', a2RefDelta_pos.ne'])
  · have hhess := hasFDerivAt_a2RefGradF_crit n false
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hhess
    have hfd_eq : fderiv ℝ a2RefF = fun z => innerSL ℝ (a2RefGradF z) :=
      funext fun z => (hasFDerivAt_a2RefF z).fderiv
    rw [hfd_eq, hQ]
    have hdual : HasFDerivAt (fun z => innerSL ℝ (a2RefGradF z))
        ((InnerProductSpace.toDual ℝ Euc5).toContinuousLinearEquiv.toContinuousLinearMap.comp _) (a2RefQ n) :=
      (InnerProductSpace.toDual ℝ Euc5).toContinuousLinearEquiv.hasFDerivAt.comp (a2RefQ n) hhess
    rw [hdual.fderiv]
    refine (InnerProductSpace.toDual ℝ Euc5).bijective.comp (a2_diag_bijective ?_ ?_ ?_ ?_ ?_) <;>
      (by_cases he : n % 2 = 0 <;> simp [he, a2RefDelta_pos.ne'])

/-- Concrete bounded-spread Morse countermodel structure on `CappedCylinder (Set.univ : Set Euc4)`. -/
def a2RefS :
    BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta where
  Wctrl := a2Euc4Wctrl
  r_sm := a2Euc4Rsm
  F_self := a2LiftFun a2RefF
  X_self := a2LiftVF a2RefVTotal contDiff_a2RefVTotal
  critIdx := fun w => if ∃ n : ℕ, a2ToZ (a2GlobChart w) = a2RefP n then (1 : Fin 6) else (2 : Fin 6)
  R_spread := 10
  R_spread_pos := by norm_num
  r_sm_continuous := a2Euc4Rsm_continuous
  r_sm_smooth_int := a2Euc4Rsm_smooth_int
  r_sm_close := a2Euc4Rsm_close
  r_sm_proper := a2Euc4Rsm_proper
  F_self_continuous := a2LiftFun_continuous contDiff_a2RefF.continuous
  F_self_bot := fun x => by
    change a2RefF (mkEuc5 (x 0) (x 1) (x 2) (x 3) (6 * (0 : ℝ) - 1 / 2)) = -(1 / 2)
    have h4 : (mkEuc5 (x 0) (x 1) (x 2) (x 3) (6 * (0 : ℝ) - 1 / 2)) 4 = -(1 / 2 : ℝ) := by simp
    rw [a2RefF_eq_z4_of_le_zero_or_ge_five (Or.inl (by rw [h4]; norm_num)), h4]
  F_self_top := fun u => by
    change a2RefF (mkEuc5 (u.1 0) (u.1 1) (u.1 2) (u.1 3) (6 * (1 : ℝ) - 1 / 2)) = 11 / 2
    have h4 : (mkEuc5 (u.1 0) (u.1 1) (u.1 2) (u.1 3) (6 * (1 : ℝ) - 1 / 2)) 4 = 11 / 2 := by simp; norm_num
    rw [a2RefF_eq_z4_of_le_zero_or_ge_five (Or.inr (by rw [h4]; norm_num)), h4]
  F_self_int_bounds := fun w => by
    have h1 : (0 : ℝ) < (w.1.1.2 : ℝ) := w.2.1
    have h2 : (w.1.1.2 : ℝ) < 1 := w.2.2
    unfold a2LiftFun
    exact a2RefF_int_bounds ⟨by simp only [mkEuc5_four]; linarith, by simp only [mkEuc5_four]; linarith⟩
  F_self_smooth_int := a2LiftFun_smooth_int contDiff_a2RefF
  F_self_isMorse := a2RefF_isMorse
  crit_in_sublevel_finite := fun R => by
    let N : ℕ := Nat.floor (max R 0) + 1
    have hsub : {w : CappedInterior (Set.univ : Set Euc4) |
        IsCriticalPt 5 (a2LiftFun a2RefF ∘ Subtype.val) w ∧ a2Euc4Rsm w.1 ≤ R} ⊆
        ((Finset.range N : Finset ℕ) : Set ℕ).image a2RefW_P ∪
          ((Finset.range N : Finset ℕ) : Set ℕ).image a2RefW_Q := by
      intro w ⟨hw_c, hw_r⟩
      obtain ⟨n, hP | hQ⟩ := (a2RefF_critical_iff _).mp ((a2LiftFun_isCriticalPt_iff contDiff_a2RefF w).mp hw_c)
      · have hw_eq : w = a2RefW_P n := by
          unfold a2RefW_P; rw [← hP, a2FromZ_a2ToZ, a2GlobChart.left_inv (by simp [a2GlobChart_source])]
        have hn_lt : n < N := by
          have hnorm : 2 * (n : ℝ) ≤ a2Euc4Rsm w.1 := by
            have h0 : w.1.1.1 0 = 2 * (n : ℝ) := by
              have h := congrArg (fun z : Euc5 => z 0) hP
              simp only [a2ToZ, a2RefP, mkEuc5_zero] at h
              exact h
            have h1 : 2 * (n : ℝ) ≤ ‖w.1.1.1‖ := by
              have h := PiLp.norm_apply_le w.1.1.1 0
              rw [h0, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h; exact h
            unfold a2Euc4Rsm
            calc 2 * (n : ℝ) ≤ ‖w.1.1.1‖ := h1
              _ = Real.sqrt (‖w.1.1.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (‖w.1.1.1‖ ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
          have hle : (n : ℝ) ≤ max R 0 := by linarith [le_max_left R 0]
          exact Nat.lt_of_le_of_lt (Nat.le_floor hle) (Nat.lt_succ_self _)
        exact Or.inl ⟨n, Finset.mem_range.mpr hn_lt, hw_eq.symm⟩
      · have hw_eq : w = a2RefW_Q n := by
          unfold a2RefW_Q; rw [← hQ, a2FromZ_a2ToZ, a2GlobChart.left_inv (by simp [a2GlobChart_source])]
        have hn_lt : n < N := by
          have hnorm : 2 * (n : ℝ) ≤ a2Euc4Rsm w.1 := by
            have h0 : w.1.1.1 0 = 2 * (n : ℝ) := by
              have h := congrArg (fun z : Euc5 => z 0) hQ
              simp only [a2ToZ, a2RefQ, mkEuc5_zero] at h
              exact h
            have h1 : 2 * (n : ℝ) ≤ ‖w.1.1.1‖ := by
              have h := PiLp.norm_apply_le w.1.1.1 0
              rw [h0, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h; exact h
            unfold a2Euc4Rsm
            calc 2 * (n : ℝ) ≤ ‖w.1.1.1‖ := h1
              _ = Real.sqrt (‖w.1.1.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (‖w.1.1.1‖ ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
          have hle : (n : ℝ) ≤ max R 0 := by linarith [le_max_left R 0]
          exact Nat.lt_of_le_of_lt (Nat.le_floor hle) (Nat.lt_succ_self _)
        exact Or.inr ⟨n, Finset.mem_range.mpr hn_lt, hw_eq.symm⟩
    exact (((Finset.finite_toSet _).image a2RefW_P).union ((Finset.finite_toSet _).image a2RefW_Q)).subset hsub
  critIdx_unique := fun p hp k' hk' φ' hps hφ0 hφc hφsc hquad => by
    obtain ⟨n, hP | hQ⟩ := (a2RefF_critical_iff _).mp ((a2LiftFun_isCriticalPt_iff contDiff_a2RefF p).mp hp)
    · have hex : ∃ m : ℕ, a2ToZ (a2GlobChart p) = a2RefP m := ⟨n, hP⟩
      rw [ite_eq_left hex]
      have hhess := hasFDerivAt_a2RefGradF_crit n true
      dsimp only [↓reduceIte] at hhess
      rw [← hP] at hhess
      have hcrit_z : a2RefGradF (a2ToZ (a2GlobChart p)) = 0 := by
        rw [hP]; unfold a2RefGradF; rw [(a2RefF0_critical_iff _).mpr ⟨n, Or.inl rfl⟩, smul_zero]
      let scale := 1 / (5 * a2RefEps)
      let c4 := 8 / a2RefDelta
      let d : Fin 5 → ℝ := fun i =>
        scale * if i = 0 then (if n % 2 = 0 then -2 else 2)
        else if i = 1 then (if n % 2 = 0 then 2 else -2)
        else if i = 4 then c4 else 2
      have hsc_pos : 0 < scale := by dsimp [scale]; positivity [a2RefEps_pos]
      have hc4_pos : 0 < c4 := by dsimp [c4]; positivity [a2RefDelta_pos]
      have hd_ne : ∀ i : Fin 5, d i ≠ 0 := fun i => by
        by_cases he : n % 2 = 0 <;> fin_cases i <;> simp [d, he, hsc_pos.ne', hc4_pos.ne']
      by_cases he : n % 2 = 0
      · exact a2_index_of_diag_hessian contDiff_a2RefF hasFDerivAt_a2RefF hcrit_z hd_ne hhess (k₀ := 1) (by omega)
          (Equiv.refl (Fin 5))
          (fun j hj => by have hj0 : j = 0 := Fin.ext (by omega); subst hj0; simp [d, he]; linarith)
          (fun j hj => by
            fin_cases j
            · simp at hj
            · change 0 < d 1; simp [d, he]; positivity
            · change 0 < d 2; simp [d, he]; positivity
            · change 0 < d 3; simp [d, he]; positivity
            · change 0 < d 4; simp [d, he]; positivity)
          k' hk' φ' hps hφ0 hφc hφsc hquad
      · exact a2_index_of_diag_hessian contDiff_a2RefF hasFDerivAt_a2RefF hcrit_z hd_ne hhess (k₀ := 1) (by omega)
          (Equiv.swap (0 : Fin 5) (1 : Fin 5))
          (fun j hj => by have hj0 : j = 0 := Fin.ext (by omega); subst hj0; simp [d, he]; linarith)
          (fun j hj => by
            fin_cases j
            · simp at hj
            · change 0 < d (Equiv.swap (0 : Fin 5) 1 1); simp [d, he]; positivity
            · change 0 < d (Equiv.swap (0 : Fin 5) 1 2); simp [d, he, Equiv.swap_apply_def]; positivity
            · change 0 < d (Equiv.swap (0 : Fin 5) 1 3); simp [d, he, Equiv.swap_apply_def]; positivity
            · change 0 < d (Equiv.swap (0 : Fin 5) 1 4); simp [d, he, Equiv.swap_apply_def]; positivity)
          k' hk' φ' hps hφ0 hφc hφsc hquad
    · have hnex : ¬ ∃ m : ℕ, a2ToZ (a2GlobChart p) = a2RefP m := by
        rintro ⟨m, hm⟩; exact a2RefP_ne_Q m n (hm.symm.trans hQ)
      rw [ite_eq_right hnex]
      have hhess := hasFDerivAt_a2RefGradF_crit n false
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hhess
      rw [← hQ] at hhess
      have hcrit_z : a2RefGradF (a2ToZ (a2GlobChart p)) = 0 := by
        rw [hQ]; unfold a2RefGradF; rw [(a2RefF0_critical_iff _).mpr ⟨n, Or.inr rfl⟩, smul_zero]
      let c4 := -(8 / a2RefDelta)
      let d : Fin 5 → ℝ := fun i =>
        1 * if i = 0 then (if n % 2 = 0 then -2 else 2)
        else if i = 1 then (if n % 2 = 0 then 2 else -2)
        else if i = 4 then c4 else 2
      have hc4_neg : c4 < 0 := by dsimp [c4]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) a2RefDelta_pos]
      have hd_ne : ∀ i : Fin 5, d i ≠ 0 := fun i => by
        by_cases he : n % 2 = 0 <;> fin_cases i <;> simp [d, he] <;> linarith
      by_cases he : n % 2 = 0
      · exact a2_index_of_diag_hessian contDiff_a2RefF hasFDerivAt_a2RefF hcrit_z hd_ne hhess (k₀ := 2) (by omega)
          (Equiv.swap (1 : Fin 5) (4 : Fin 5))
          (fun j hj => by
            fin_cases j
            · change d (Equiv.swap (1 : Fin 5) 4 0) < 0; simp [d, he, Equiv.swap_apply_def]
            · change d (Equiv.swap (1 : Fin 5) 4 1) < 0; simp [d, he, hc4_neg]
            · simp at hj
            · simp at hj
            · simp at hj)
          (fun j hj => by
            fin_cases j
            · simp at hj
            · simp at hj
            · change 0 < d (Equiv.swap (1 : Fin 5) 4 2); simp [d, he, Equiv.swap_apply_def]
            · change 0 < d (Equiv.swap (1 : Fin 5) 4 3); simp [d, he, Equiv.swap_apply_def]
            · change 0 < d (Equiv.swap (1 : Fin 5) 4 4); simp [d, he])
          k' hk' φ' hps hφ0 hφc hφsc hquad
      · exact a2_index_of_diag_hessian contDiff_a2RefF hasFDerivAt_a2RefF hcrit_z hd_ne hhess (k₀ := 2) (by omega)
          (Equiv.swap (0 : Fin 5) (4 : Fin 5))
          (fun j hj => by
            fin_cases j
            · change d (Equiv.swap (0 : Fin 5) 4 0) < 0; simp [d, he, hc4_neg]
            · change d (Equiv.swap (0 : Fin 5) 4 1) < 0; simp [d, he, Equiv.swap_apply_def]
            · simp at hj
            · simp at hj
            · simp at hj)
          (fun j hj => by
            fin_cases j
            · simp at hj
            · simp at hj
            · change 0 < d (Equiv.swap (0 : Fin 5) 4 2); simp [d, he, Equiv.swap_apply_def]
            · change 0 < d (Equiv.swap (0 : Fin 5) 4 3); simp [d, he, Equiv.swap_apply_def]
            · change 0 < d (Equiv.swap (0 : Fin 5) 4 4); simp [d, he])
          k' hk' φ' hps hφ0 hφc hφsc hquad
  self_indexed := fun w hw => by
    obtain ⟨n, hP | hQ⟩ := (a2RefF_critical_iff _).mp ((a2LiftFun_isCriticalPt_iff contDiff_a2RefF w).mp hw)
    · have hex : ∃ m : ℕ, a2ToZ (a2GlobChart w) = a2RefP m := ⟨n, hP⟩
      rw [ite_eq_left hex]
      have hval : a2LiftFun a2RefF w.1 = a2RefF (a2RefP n) := by
        have h1 := a2LiftFun_comp_globSymm a2RefF (a2GlobChart.map_source (by simp [a2GlobChart_source] : w ∈ a2GlobChart.source))
        rw [a2GlobChart.left_inv (by simp [a2GlobChart_source])] at h1
        simpa only [Function.comp_apply, hP] using h1
      rw [hval]
      simp only [Fin.val_one, Nat.cast_one, Set.mem_Ioo]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [a2RefF_at_P_even]
        exact ⟨by linarith [a2ZigZagHeightOdd_ge_nine_tenths k, a2ZigZagHeightOdd_lt_even k],
          by linarith [a2ZigZagHeightEven_lt_one k]⟩
      · rw [a2RefF_at_P_odd]
        exact ⟨by linarith [a2ZigZagHeightOdd_ge_nine_tenths k], by linarith [a2ZigZagHeightOdd_lt_one k]⟩
    · have hnex : ¬ ∃ m : ℕ, a2ToZ (a2GlobChart w) = a2RefP m := by
        rintro ⟨m, hm⟩; exact a2RefP_ne_Q m n (hm.symm.trans hQ)
      rw [ite_eq_right hnex]
      have hval : a2LiftFun a2RefF w.1 = a2RefF (a2RefQ n) := by
        have h1 := a2LiftFun_comp_globSymm a2RefF (a2GlobChart.map_source (by simp [a2GlobChart_source] : w ∈ a2GlobChart.source))
        rw [a2GlobChart.left_inv (by simp [a2GlobChart_source])] at h1
        simpa only [Function.comp_apply, hQ] using h1
      rw [hval]
      simp only [Fin.val_two, Nat.cast_two, Set.mem_Ioo]
      have hq := a2RefF_at_Q_bounds n
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  X_self_nn := fun w => by
    rw [a2LiftVF_lieDeriv_eq contDiff_a2RefF contDiff_a2RefVTotal w, (hasFDerivAt_a2RefF _).fderiv]
    simp only [innerSL_apply_apply, a2RefGradF, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg (by linarith [a2HeightReparamDeriv_ge_half a2RefC0_pos a2RefC0_le (a2RefF0 (a2ToZ (a2GlobChart w)))])
      (a2RefVTotal_inner_nonneg _).1
  X_self_pos := fun w => by
    rw [a2LiftVF_lieDeriv_eq contDiff_a2RefF contDiff_a2RefVTotal w, (hasFDerivAt_a2RefF _).fderiv,
      a2LiftFun_isCriticalPt_iff contDiff_a2RefF w, a2RefF_critical_iff]
    simp only [innerSL_apply_apply, a2RefGradF, inner_smul_left, RCLike.conj_to_real]
    have hd_pos : 0 < a2HeightReparamDeriv a2RefC0 (a2RefF0 (a2ToZ (a2GlobChart w))) :=
      by linarith [a2HeightReparamDeriv_ge_half a2RefC0_pos a2RefC0_le (a2RefF0 (a2ToZ (a2GlobChart w)))]
    rw [mul_pos_iff_of_pos_left hd_pos, (a2RefVTotal_inner_nonneg _).2]
    push Not; rfl
  X_self_spread := fun _ _ hab _ hγ => a2RefX_spread_le_ten hab hγ

/-- Concrete boundary collar data on `a2RefS` with `V₀ = {t < 1/12}`, `V₁ = {t > 11/12}`, `β ≡ 0`. -/
def a2RefC : BoundedSpreadBoundaryCollar5D a2RefS where
  V₀ := {w : CappedCylinder (Set.univ : Set Euc4) | (w.1.2 : ℝ) < 1 / 12}
  V₁ := {w : CappedCylinder (Set.univ : Set Euc4) | 11 / 12 < (w.1.2 : ℝ)}
  β := fun _ => 0
  hV₀_open := isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  hV₁_open := isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  hV₀₁_disj := Set.disjoint_left.mpr fun _ h0 h1 => by
    change (_ : ℝ) < 1 / 12 at h0; change (11 / 12 : ℝ) < _ at h1; linarith
  hM₀_V₀ := by rintro _ ⟨x, rfl⟩; change (0 : ℝ) < 1 / 12; norm_num
  hM₁_V₁ := by rintro _ ⟨u, rfl⟩; change (11 / 12 : ℝ) < 1; norm_num
  hV₁_sub := fun w hw => ⟨by change (11 / 12 : ℝ) < (w.1.2 : ℝ) at hw; linarith, trivial⟩
  hβ_sm := contDiff_const
  hβ_bound := fun _ => by norm_num
  hF_collar := fun w hw => by
    change a2LiftFun a2RefF w = _
    unfold a2LiftFun
    have h4 : (mkEuc5 (w.1.1 0) (w.1.1 1) (w.1.1 2) (w.1.1 3) (6 * (w.1.2 : ℝ) - 1 / 2)) 4 =
        6 * (w.1.2 : ℝ) - 1 / 2 := by simp
    rcases hw with h0 | h1
    · change (w.1.2 : ℝ) < 1 / 12 at h0
      rw [a2RefF_eq_z4_of_le_zero_or_ge_five (Or.inl (by rw [h4]; linarith)), h4]; ring
    · change (11 / 12 : ℝ) < (w.1.2 : ℝ) at h1
      rw [a2RefF_eq_z4_of_le_zero_or_ge_five (Or.inr (by rw [h4]; linarith)), h4]; ring
  hr_bot_indep := fun _ _ => rfl
  hr_top_indep := fun _ _ _ => rfl
  hr_bot_sm := by
    have hcd : ContDiff ℝ ∞ (fun x : Euc4 => Real.sqrt (‖x‖ ^ 2 + 1 / 100)) :=
      ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x => by positivity
    exact hcd.contMDiff
  hr_top_sm := by
    have hcd : ContDiff ℝ ∞ (fun x : Euc4 => Real.sqrt (‖x‖ ^ 2 + 1 / 100)) :=
      ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x => by positivity
    exact hcd.contMDiff.comp contMDiff_subtype_val

lemma a2RefS_no05 : W2No05 a2RefS := fun w _ => by
  dsimp [a2RefS]; split_ifs <;> norm_num

lemma a2RefS_endPaths : HasControlledEndPaths5D a2RefS 1 :=
  a2Euc4HasControlledEndPaths a2RefS rfl

lemma a2RefC_vertical : W2CollarVertical5D a2RefC := fun w hw => by
  apply a2LiftVF_vertical_of_eq contDiff_a2RefVTotal
  apply a2RefVTotal_eq_six_e4_of_out
  have h4 : (a2ToZ (a2GlobChart w)) 4 = 6 * (w.1.1.2 : ℝ) - 1 / 2 := rfl
  rcases hw with h0 | h1
  · change (w.1.1.2 : ℝ) < 1 / 12 at h0
    exact Or.inr (Or.inr (Or.inl (by linarith)))
  · change (11 / 12 : ℝ) < (w.1.1.2 : ℝ) at h1
    exact Or.inr (Or.inr (Or.inr (by linarith)))

private lemma a2GlobChart_apply_coord0 (w : CappedInterior (Set.univ : Set Euc4)) :
    (a2GlobChart w) 0 = w.1.1.1 0 := rfl

lemma a2RefS_hasZigZag : HasIndex1ZigZagTail5D_A2 a2RefS := by
  refine ⟨0, a2RefW_P,
    fun k => Classical.choose (a2_exists_slab_integral_curve (2 * k)),
    fun k => Classical.choose (a2_exists_slab_integral_curve (2 * k + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _
    change IsCriticalPt 5 (a2LiftFun a2RefF ∘ Subtype.val) (a2RefW_P n)
    rw [a2LiftFun_isCriticalPt_iff contDiff_a2RefF, a2ToZ_a2RefW_P, a2RefF_critical_iff]
    exact ⟨n, Or.inl rfl⟩
  · change Tendsto (fun n => a2Euc4Rsm (a2RefW_P n).1) atTop atTop
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max B 0), fun n hn => ?_⟩
    have h0 : (a2RefW_P n).1.1.1 0 = 2 * (n : ℝ) := by
      have h := congrArg (fun z : Euc5 => z 0) (a2ToZ_a2RefW_P n)
      simp only [a2ToZ, a2RefP, mkEuc5_zero] at h
      rw [a2GlobChart_apply_coord0] at h
      exact h
    have h1 : 2 * (n : ℝ) ≤ ‖(a2RefW_P n).1.1.1‖ := by
      have h := PiLp.norm_apply_le (a2RefW_P n).1.1.1 0
      rw [h0, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h; exact h
    have h2 : 2 * (n : ℝ) ≤ a2Euc4Rsm (a2RefW_P n).1 := by
      unfold a2Euc4Rsm
      calc 2 * (n : ℝ) ≤ ‖(a2RefW_P n).1.1.1‖ := h1
        _ = Real.sqrt (‖(a2RefW_P n).1.1.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖(a2RefW_P n).1.1.1‖ ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
    have h3 : max B 0 ≤ (n : ℝ) := (Nat.le_ceil (max B 0)).trans (by exact_mod_cast hn)
    linarith [le_max_left B 0, le_max_right B 0]
  · intro k _
    have h1 := a2LiftFun_comp_globSymm a2RefF (a2FromZ_a2RefP_mem_target (2 * k))
    change a2LiftFun a2RefF (a2RefW_P (2 * k)).1 = a2ZigZagHeightEven k
    simpa only [Function.comp_apply, a2RefW_P, a2ToZ_a2FromZ, a2RefF_at_P_even] using h1
  · intro k _
    have h1 := a2LiftFun_comp_globSymm a2RefF (a2FromZ_a2RefP_mem_target (2 * k + 1))
    change a2LiftFun a2RefF (a2RefW_P (2 * k + 1)).1 = a2ZigZagHeightOdd k
    simpa only [Function.comp_apply, a2RefW_P, a2ToZ_a2FromZ, a2RefF_at_P_odd] using h1
  · intro k _
    change (a2LiftVF a2RefVTotal contDiff_a2RefVTotal).IsIntegralCurve _ Set.univ ∧
      Tendsto _ atBot (𝓝 (a2RefW_P (2 * k + 1))) ∧ Tendsto _ atTop (𝓝 (a2RefW_P (2 * k)))
    have hs := Classical.choose_spec (a2_exists_slab_integral_curve (2 * k))
    have ho : a2RefW_P (a2SlabOdd (2 * k)) = a2RefW_P (2 * k + 1) := congrArg a2RefW_P (a2SlabOdd_even k)
    have he : a2RefW_P (a2SlabEven (2 * k)) = a2RefW_P (2 * k) := congrArg a2RefW_P (a2SlabEven_even k)
    exact ⟨hs.1, ho ▸ hs.2.1, he ▸ hs.2.2⟩
  · intro k _
    change (a2LiftVF a2RefVTotal contDiff_a2RefVTotal).IsIntegralCurve _ Set.univ ∧
      Tendsto _ atBot (𝓝 (a2RefW_P (2 * k + 1))) ∧ Tendsto _ atTop (𝓝 (a2RefW_P (2 * k + 2)))
    have hs := Classical.choose_spec (a2_exists_slab_integral_curve (2 * k + 1))
    have ho : a2RefW_P (a2SlabOdd (2 * k + 1)) = a2RefW_P (2 * k + 1) := congrArg a2RefW_P (a2SlabOdd_odd k)
    have he : a2RefW_P (a2SlabEven (2 * k + 1)) = a2RefW_P (2 * k + 2) := congrArg a2RefW_P (a2SlabEven_odd k)
    exact ⟨hs.1, ho ▸ hs.2.1, he ▸ hs.2.2⟩

/-- **Unconditional Refutation of `W2OneFourPlanHyp5D`** (W2-A2):
the old universal residual `W2OneFourPlanHyp5D` is FALSE as typed because the concrete smooth
bounded-spread `Euc4` model `(a2RefS, a2RefC)` satisfies every hypothesis of `W2OneFourPlanHyp5D`
(`δ ≤ 1/8`, `W2No05`, `HasControlledEndPaths5D 1`, `W2CollarVertical5D`) while possessing an
infinite index-1 zig-zag tail (`HasIndex1ZigZagTail5D_A2`) obstructing every `W2SurgeryPlan5D`. -/
theorem a2_not_w2OneFourPlanHyp5D : ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D := by
  intro hHyp
  have hPlan : W2SurgeryPlan5D W2Pure23 a2RefS a2RefC :=
    hHyp a2RefS a2RefC a2Euc4Delta_le a2RefS_no05 a2RefS_endPaths a2RefC_vertical
  exact a2_not_w2SurgeryPlan_pure23_of_zigZag_5d a2RefS_hasZigZag hPlan

end A2CountermodelAndRefutation

#print axioms a2RefVTotal_inner_nonneg
#print axioms a2RefX_spread_le_ten
#print axioms a2RefS_hasZigZag
#print axioms a2_not_w2OneFourPlanHyp5D

end Poincare4DModern.Outer
