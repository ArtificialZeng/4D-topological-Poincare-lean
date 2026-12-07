import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B1_MultiSphereRibbonPush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c1_SymStabilityHelpers4D

/-!
# Swarm Whitney 13 — Part 2C2a1: Lipschitz Curve Grid-Pigeonhole & `swarmV5FinalUSegSet` Finiteness

Exports:
1. `swarmW13_part2C_exists_ball_avoid_lipschitz_Icc`: pure elementary `N × N` grid pigeonhole
   showing a finite union of Lipschitz curves `[0, 1] → Euc 2` cannot cover `Metric.ball 0 η`.
2. `swarmW13_part2C_exists_normal_shift_avoid_curves`: local normal-shift avoidance around an
   immersed disc point `(x₀, 0)` against finitely many smooth curves `γ : Fin mC → ℝ → M`.
3. `swarmW13_part2C_finite_USegList`: decomposes `swarmV5FinalUSegSet fb k b` into finitely many
   straight closed line segments `Set.range (closedD2SegPath (a i) (bpt i))`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Elementary `N × N` Grid Pigeonhole in `Euc 2` -/

/-- A finite union of Lipschitz curves `[0, 1] → Euc 2` cannot cover `Metric.ball 0 η` (`η > 0`). -/
theorem swarmW13_part2C_exists_ball_avoid_lipschitz_Icc
    {m : ℕ} (f : Fin m → ℝ → Euc 2) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hLip : ∀ i : Fin m, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f i s - f i t‖ ≤ L * |s - t|) :
    ∃ cv : Euc 2, ‖cv‖ < η ∧ ∀ (i : Fin m) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → f i t ≠ cv := by
  classical
  let K : ℕ := Nat.ceil (4 * L / η)
  have hK : 4 * L ≤ (K : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil (4 * L / η))
  let N : ℕ := m * (K + 1) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let M : ℕ := K * N + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let h : ℝ := η / (2 * (N : ℝ))
  have hh_pos : 0 < h := div_pos hη (by positivity)
  let grid : Fin N × Fin N → Euc 2 := fun p =>
    h • (WithLp.toLp 2 ![(p.1.1 : ℝ), (p.2.1 : ℝ)] : Euc 2)
  have hgrid_norm : ∀ p : Fin N × Fin N, ‖grid p‖ < η := fun p => by
    have hsq : ‖grid p‖ ^ 2 < η ^ 2 := by
      dsimp only [grid]
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le, mul_pow, norm_sq_toLp2]
      have ha : (p.1.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr p.1.2
      have hb : (p.2.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr p.2.2
      have hab : (p.1.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 < 2 * (N : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1, Nat.cast_nonneg (α := ℝ) p.2.1]
      have hhsq : h ^ 2 * (2 * (N : ℝ) ^ 2) = η ^ 2 / 2 := by dsimp only [h]; field_simp
      nlinarith [sq_pos_of_pos hh_pos, sq_pos_of_pos hη]
    nlinarith [norm_nonneg (grid p)]
  have hgrid_sep : ∀ p q : Fin N × Fin N, p ≠ q → h ≤ ‖grid p - grid q‖ := fun p q hpq => by
    have hsq : h ^ 2 ≤ ‖grid p - grid q‖ ^ 2 := by
      dsimp only [grid]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh_pos.le, mul_pow]
      have hd : ‖(WithLp.toLp 2 ![(p.1.1 : ℝ), (p.2.1 : ℝ)] : Euc 2) -
          (WithLp.toLp 2 ![(q.1.1 : ℝ), (q.2.1 : ℝ)] : Euc 2)‖ ^ 2 =
          ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 + ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hd]
      have hge1 : (1 : ℝ) ≤ ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 + ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 := by
        by_cases h1 : p.1.1 = q.1.1
        · have h2 : p.2.1 ≠ q.2.1 := fun h2 => hpq (Prod.ext (Fin.ext h1) (Fin.ext h2))
          have hne : ((p.2.1 : ℤ) - (q.2.1 : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
          have hiz : (1 : ℤ) ≤ ((p.2.1 : ℤ) - (q.2.1 : ℤ)) ^ 2 := by
            rcases lt_or_gt_of_ne hne with hl | hg <;> nlinarith
          have hir : (1 : ℝ) ≤ ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 := by exact_mod_cast hiz
          nlinarith [sq_nonneg ((p.1.1 : ℝ) - (q.1.1 : ℝ))]
        · have hne : ((p.1.1 : ℤ) - (q.1.1 : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
          have hiz : (1 : ℤ) ≤ ((p.1.1 : ℤ) - (q.1.1 : ℤ)) ^ 2 := by
            rcases lt_or_gt_of_ne hne with hl | hg <;> nlinarith
          have hir : (1 : ℝ) ≤ ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 := by exact_mod_cast hiz
          nlinarith [sq_nonneg ((p.2.1 : ℝ) - (q.2.1 : ℝ))]
      nlinarith [sq_nonneg h]
    nlinarith [norm_nonneg (grid p - grid q)]
  have hLM : L / (M : ℝ) < h := by
    rw [div_lt_iff₀ hMR_pos]
    have hM_cast : (M : ℝ) = (K : ℝ) * (N : ℝ) + 1 := by dsimp only [M]; push_cast; ring
    have hprod : h * (M : ℝ) = η * (K : ℝ) / 2 + η / (2 * (N : ℝ)) := by
      dsimp only [h]; rw [hM_cast]; field_simp
    nlinarith [div_pos hη (show (0 : ℝ) < 2 * (N : ℝ) by positivity)]
  let subI : Fin M → Set ℝ := fun j =>
    Set.Icc ((j.1 : ℝ) / (M : ℝ)) (((j.1 : ℝ) + 1) / (M : ℝ))
  have hsubI_sub : ∀ j : Fin M, subI j ⊆ Set.Icc (0 : ℝ) 1 := fun j t ⟨ht0, ht1⟩ =>
    ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hMR_pos.le) ht0,
     ht1.trans ((div_le_one hMR_pos).mpr (by exact_mod_cast j.2))⟩
  have hsubI_uniq : ∀ (i : Fin m) (j : Fin M) (p q : Fin N × Fin N),
      (∃ t ∈ subI j, f i t = grid p) → (∃ t ∈ subI j, f i t = grid q) → p = q := by
    rintro i j p q ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
    by_contra hpq
    have hlen : ((j.1 : ℝ) + 1) / (M : ℝ) - (j.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
    have hdiff : |t₁ - t₂| ≤ 1 / (M : ℝ) := abs_le.mpr
      ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    have hlt : ‖grid p - grid q‖ < h := by
      rw [← h1, ← h2]
      exact (hLip i t₁ (hsubI_sub j ht₁) t₂ (hsubI_sub j ht₂)).trans_lt
        (by calc L * |t₁ - t₂| ≤ L * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hdiff hL
              _ = L / (M : ℝ) := by ring
              _ < h := hLM)
    linarith [hgrid_sep p q hpq]
  let pick : Fin m × Fin M → Finset (Fin N × Fin N) := fun ij =>
    if hex : ∃ p : Fin N × Fin N, ∃ t ∈ subI ij.2, f ij.1 t = grid p then {hex.choose} else ∅
  have hpick_card : ∀ ij, (pick ij).card ≤ 1 := fun ij => by
    dsimp only [pick]; split_ifs <;> simp
  let covered : Finset (Fin N × Fin N) := Finset.univ.biUnion pick
  have hcov_lt : covered.card < (Finset.univ : Finset (Fin N × Fin N)).card := by
    have h1 : covered.card ≤ ∑ ij : Fin m × Fin M, (pick ij).card := Finset.card_biUnion_le
    have h2 : ∑ ij : Fin m × Fin M, (pick ij).card ≤ m * M := by
      calc _ ≤ ∑ _ij : Fin m × Fin M, 1 := Finset.sum_le_sum fun ij _ => hpick_card ij
        _ = m * M := by simp [Fintype.card_prod]
    have h3 : m * M < N * N := by
      have hMN : M ≤ (K + 1) * N := by dsimp only [M]; nlinarith [hN_pos]
      have h4 : m * M ≤ (m * (K + 1)) * N := by
        calc m * M ≤ m * ((K + 1) * N) := Nat.mul_le_mul_left m hMN
          _ = (m * (K + 1)) * N := by ring
      exact lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hN_pos)
    calc covered.card ≤ m * M := h1.trans h2
      _ < N * N := h3
      _ = (Finset.univ : Finset (Fin N × Fin N)).card := by simp [Fintype.card_prod]
  obtain ⟨p₀, _, hp₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_lt
  refine ⟨grid p₀, hgrid_norm p₀, fun i t ⟨ht0, ht1⟩ hEq => hp₀_not ?_⟩
  let jNat : ℕ := min (M - 1) (Nat.floor (t * (M : ℝ)))
  let j : Fin M := ⟨jNat, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)⟩
  have ht_mem : t ∈ subI j := by
    constructor
    · rw [div_le_iff₀ hMR_pos]
      calc (j.1 : ℝ) ≤ (Nat.floor (t * (M : ℝ)) : ℝ) := by exact_mod_cast min_le_right _ _
        _ ≤ t * (M : ℝ) := Nat.floor_le (mul_nonneg ht0 hMR_pos.le)
    · rw [le_div_iff₀ hMR_pos]
      by_cases hfl : Nat.floor (t * (M : ℝ)) ≤ M - 1
      · rw [show j.1 = Nat.floor (t * (M : ℝ)) from min_eq_right hfl]
        exact (Nat.lt_floor_add_one (t * (M : ℝ))).le
      · push Not at hfl
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
        rw [show j.1 = M - 1 from min_eq_left hfl.le, hM1]; nlinarith
  refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
  dsimp only [pick]
  split_ifs with hex
  · rw [hsubI_uniq i j hex.choose p₀ hex.choose_spec ⟨t, ht_mem, hEq⟩]
    exact Finset.mem_singleton_self _
  · exact absurd ⟨p₀, t, ht_mem, hEq⟩ hex

/-! ## Section 2: Local Normal-Shift Avoidance Against Smooth 1D Curves -/

section LocalCurveAvoid

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma exists_ball_lipschitz_of_hasStrictFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {L : E →L[ℝ] F} {x₀ : E} (hg : HasStrictFDerivAt g L x₀) :
    ∃ δ > 0, ∀ a ∈ Metric.ball x₀ δ, ∀ b ∈ Metric.ball x₀ δ,
      ‖g a - g b‖ ≤ (‖L‖ + 1) * ‖a - b‖ := by
  have hbd := hg.isLittleO.bound zero_lt_one
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hbd
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  have h1 : ‖g a - g b - L (a - b)‖ ≤ 1 * ‖a - b‖ :=
    hsub (show (a, b) ∈ Metric.ball (x₀, x₀) δ by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb))
  have htri := norm_add_le (g a - g b - L (a - b)) (L (a - b))
  rw [sub_add_cancel] at htri
  have h2 : ‖L (a - b)‖ ≤ ‖L‖ * ‖a - b‖ := L.le_opNorm (a - b)
  nlinarith

private lemma fold_max_ge {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f ∧ ∀ a ∈ s, f a ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨le_trans ih.1 (le_max_right _ _), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact le_max_left _ _
    · exact (ih.2 b hbs).trans (le_max_right _ _)

omit [SecondCountableTopology M] in
/-- Around an immersed point `(x₀, 0)` of `D`, yields a radius `r_loc ∈ (0, r₀]` where `D.extMap`
is injective on `ball x₀.1 r_loc × ball 0 r_loc`, and for ANY `0 < η' ≤ r_loc / 2` finds a normal
shift `‖cv‖ < η'` such that `D.extMap (u, cv)` misses every smooth curve `γ i` on `[0, 1]` for all
`‖u - x₀.1‖ ≤ r_loc / 2`. -/
theorem swarmW13_part2C_exists_normal_shift_avoid_curves
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x₀ : ClosedD2) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {mC : ℕ} (γ : Fin mC → ℝ → M)
    (hγ_sm : ∀ i : Fin mC, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γ i)) :
    ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r₀ ∧
      Set.InjOn D.extMap (euc2ProdToEuc4 '' (Metric.ball x₀.1 r_loc ×ˢ Metric.ball (0 : Euc 2) r_loc)) ∧
      ∀ {η' : ℝ}, 0 < η' → η' ≤ r_loc / 2 →
        ∃ cv : Euc 2, ‖cv‖ < η' ∧
          ∀ (u : Euc 2), ‖u - x₀.1‖ ≤ r_loc / 2 →
            ∀ (i : Fin mC) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
              D.extMap (euc2ProdToEuc4 (u, cv)) ≠ γ i t := by
  classical
  let p₀ : StandardHandle := (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₀ : Euc4 := handleToEuc4 p₀
  let e := chartAt Euc4 (D.extMap z₀)
  let F : Euc4 → Euc4 := e ∘ D.extMap
  have hF_cd : ContDiffAt ℝ ∞ F z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ (D.contMDiff_extMap z₀))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap (hD_bij p₀)).toContinuousLinearEquiv
  have hL_coe : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := by ext v; rfl
  have hStrict : HasStrictFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hL_coe]; exact hF_cd.hasStrictFDerivAt (by simp)
  let φ := hStrict.toOpenPartialHomeomorph F
  have hinv_st : HasStrictFDerivAt φ.symm (L.symm : Euc4 →L[ℝ] Euc4) (F z₀) :=
    hStrict.to_localInverse
  obtain ⟨δ_inv, hδinv_pos, hinv_lip⟩ := exists_ball_lipschitz_of_hasStrictFDerivAt hinv_st
  have hnhds_z0 : φ.source ∩ (D.extMap ⁻¹' e.source) ∩ (F ⁻¹' Metric.ball (F z₀) δ_inv) ∈ 𝓝 z₀ :=
    Filter.inter_mem
      (Filter.inter_mem (φ.open_source.mem_nhds hStrict.mem_toOpenPartialHomeomorph_source)
        (D.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))))
      (hF_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδinv_pos)))
  obtain ⟨r_z, hrz_pos, hrz_sub⟩ := Metric.mem_nhds_iff.mp hnhds_z0
  let r_loc : ℝ := min r₀ (r_z / 4)
  have hrloc_pos : 0 < r_loc := lt_min hr₀ (by positivity)
  have hbox_sub : euc2ProdToEuc4 '' (Metric.closedBall x₀.1 r_loc ×ˢ Metric.closedBall (0 : Euc 2) r_loc) ⊆
      φ.source ∩ (D.extMap ⁻¹' e.source) ∩ (F ⁻¹' Metric.ball (F z₀) δ_inv) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    refine hrz_sub (Metric.mem_ball.mpr ?_)
    have hu' : ‖u - x₀.1‖ ≤ r_loc := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hw' : ‖w‖ ≤ r_loc := by simpa [Metric.mem_closedBall] using hw
    have hsq : ‖euc2ProdToEuc4 (u, w) - z₀‖ ^ 2 = ‖u - x₀.1‖ ^ 2 + ‖w‖ ^ 2 := by
      change ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (x₀.1, 0)‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    rw [dist_eq_norm]
    have hle : r_loc ≤ r_z / 4 := min_le_right _ _
    have hsq_le : ‖euc2ProdToEuc4 (u, w) - z₀‖ ^ 2 ≤ 2 * r_loc ^ 2 := by
      nlinarith [norm_nonneg (u - x₀.1), norm_nonneg w]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w) - z₀)]
  have hinj : Set.InjOn D.extMap
      (euc2ProdToEuc4 '' (Metric.ball x₀.1 r_loc ×ˢ Metric.ball (0 : Euc 2) r_loc)) := by
    rintro z₁ hz₁ z₂ hz₂ hEq
    have h1 := hbox_sub (Set.image_mono (Set.prod_mono Metric.ball_subset_closedBall
      Metric.ball_subset_closedBall) hz₁)
    have h2 := hbox_sub (Set.image_mono (Set.prod_mono Metric.ball_subset_closedBall
      Metric.ball_subset_closedBall) hz₂)
    exact φ.injOn h1.1.1 h2.1.1 (by change e (D.extMap z₁) = e (D.extMap z₂); rw [hEq])
  let K_box : Set M := D.extMap '' (euc2ProdToEuc4 ''
    (Metric.closedBall x₀.1 (r_loc / 2) ×ˢ Metric.closedBall (0 : Euc 2) (r_loc / 2)))
  have hKbox_cpt : IsCompact K_box :=
    (((isCompact_closedBall x₀.1 (r_loc / 2)).prod (isCompact_closedBall (0 : Euc 2) (r_loc / 2))).image
      euc2ProdToEuc4CLM.continuous).image D.contMDiff_extMap.continuous
  have hKbox_sub : K_box ⊆ e.source ∩ e ⁻¹' (φ.target ∩ Metric.ball (F z₀) δ_inv) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzm := hbox_sub (Set.image_mono (Set.prod_mono
      (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.closedBall_subset_closedBall (by linarith))) hz)
    exact ⟨hzm.1.2, φ.map_source hzm.1.1, hzm.2⟩
  have hPiece_ex : ∀ i : Fin mC, ∃ (k_i : ℕ) (a_i b_i : Fin k_i → ℝ) (L_i : ℝ),
      0 ≤ L_i ∧ (∀ j, a_i j < b_i j) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ i t ∈ K_box → ∃ j, t ∈ Set.Icc (a_i j) (b_i j)) ∧
      (∀ j, ∀ s ∈ Set.Icc (a_i j) (b_i j), ∀ t ∈ Set.Icc (a_i j) (b_i j),
        ‖euc4SndCLM (φ.symm (e (γ i s))) - euc4SndCLM (φ.symm (e (γ i t)))‖ ≤ L_i * |s - t|) := by
    intro i
    let T_i : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ i ⁻¹' K_box
    have hTi_cpt : IsCompact T_i :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (hKbox_cpt.isClosed.preimage (hγ_sm i).continuous)) Set.inter_subset_left
    have hloc : ∀ t₀ : T_i, ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
        ∀ s ∈ Set.Icc (t₀.1 - δ) (t₀.1 + δ), ∀ t ∈ Set.Icc (t₀.1 - δ) (t₀.1 + δ),
          ‖euc4SndCLM (φ.symm (e (γ i s))) - euc4SndCLM (φ.symm (e (γ i t)))‖ ≤ C * |s - t| := by
      intro t₀
      have ht_in := hKbox_sub t₀.2.2
      have hV_open : IsOpen (e.source ∩ e ⁻¹' Metric.ball (F z₀) δ_inv) :=
        e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hcd : ContDiffAt ℝ ∞ (e ∘ γ i) t₀.1 :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds ht_in.1)).comp t₀.1 ((hγ_sm i) t₀.1))
      obtain ⟨δ₁, hδ₁, hlip1⟩ := exists_ball_lipschitz_of_hasStrictFDerivAt (hcd.hasStrictFDerivAt (by simp))
      obtain ⟨δ₂, hδ₂, hsub2⟩ := Metric.isOpen_iff.mp
        ((hγ_sm i).continuous.isOpen_preimage _ hV_open) t₀.1 ⟨ht_in.1, ht_in.2.2⟩
      let δ : ℝ := min δ₁ δ₂ / 2
      have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
      let C : ℝ := ‖euc4SndCLM‖ * (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * (‖fderiv ℝ (e ∘ γ i) t₀.1‖ + 1)
      refine ⟨δ, C, hδ_pos, by positivity, fun s hs t ht => ?_⟩
      have hδ_lt : δ < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
      have hsB : s ∈ Metric.ball t₀.1 (min δ₁ δ₂) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      have htB : t ∈ Metric.ball t₀.1 (min δ₁ δ₂) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have hsV := (hsub2 (Metric.ball_subset_ball (min_le_right _ _) hsB)).2
      have htV := (hsub2 (Metric.ball_subset_ball (min_le_right _ _) htB)).2
      calc ‖euc4SndCLM (φ.symm (e (γ i s))) - euc4SndCLM (φ.symm (e (γ i t)))‖
          = ‖euc4SndCLM (φ.symm (e (γ i s)) - φ.symm (e (γ i t)))‖ := by rw [map_sub]
        _ ≤ ‖euc4SndCLM‖ * ‖φ.symm (e (γ i s)) - φ.symm (e (γ i t))‖ := euc4SndCLM.le_opNorm _
        _ ≤ ‖euc4SndCLM‖ * ((‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖e (γ i s) - e (γ i t)‖) :=
            mul_le_mul_of_nonneg_left (hinv_lip _ hsV _ htV) (norm_nonneg _)
        _ ≤ ‖euc4SndCLM‖ * ((‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1) *
              ((‖fderiv ℝ (e ∘ γ i) t₀.1‖ + 1) * ‖s - t‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hlip1 s (Metric.ball_subset_ball (min_le_left _ _) hsB)
                     t (Metric.ball_subset_ball (min_le_left _ _) htB)) (by positivity)) (norm_nonneg _)
        _ = C * |s - t| := by rw [Real.norm_eq_abs]; dsimp only [C]; ring
    choose δ C hδ_pos hC_nn hC_lip using hloc
    obtain ⟨S, hS⟩ := hTi_cpt.elim_finite_subcover
      (fun t₀ : T_i => Metric.ball t₀.1 (δ t₀)) (fun _ => Metric.isOpen_ball)
      fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos _)⟩
    let eqS : Fin S.card ≃ S := S.equivFin.symm
    have hf := fold_max_ge S C
    refine ⟨S.card, fun j => (eqS j).1.1 - δ (eqS j).1, fun j => (eqS j).1.1 + δ (eqS j).1,
      S.fold max 0 C, hf.1, fun j => by linarith [hδ_pos (eqS j).1], fun t ht htK => ?_, fun j s hs t ht => ?_⟩
    · obtain ⟨t₀, ht₀S, htB⟩ := Set.mem_iUnion₂.mp (hS ⟨ht, htK⟩)
      refine ⟨eqS.symm ⟨t₀, ht₀S⟩, ?_⟩
      have h1 : |t - t₀.1| < δ t₀ := by rwa [Metric.mem_ball, Real.dist_eq] at htB
      rw [abs_lt] at h1; simp only [Equiv.apply_symm_apply]; exact ⟨by linarith, by linarith⟩
    · exact (hC_lip (eqS j).1 s hs t ht).trans
        (mul_le_mul_of_nonneg_right (hf.2 _ (eqS j).2) (abs_nonneg _))
  choose k_i a_i b_i L_i hLi_nn hab_i hcov_i hlip_i using hPiece_ex
  let Idx := Σ i : Fin mC, Fin (k_i i)
  let eqIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let curves : Fin (Fintype.card Idx) → ℝ → Euc 2 := fun n s =>
    let p := eqIdx n
    euc4SndCLM (φ.symm (e (γ p.1 (a_i p.1 p.2 + s * (b_i p.1 p.2 - a_i p.1 p.2)))))
  let L_tot : ℝ := ∑ p : Idx, L_i p.1 * (b_i p.1 p.2 - a_i p.1 p.2)
  have hLtot_nn : 0 ≤ L_tot := Finset.sum_nonneg fun p _ =>
    mul_nonneg (hLi_nn p.1) (sub_nonneg.mpr (hab_i p.1 p.2).le)
  have hcurves_lip : ∀ n s (_ : s ∈ Set.Icc (0 : ℝ) 1) t (_ : t ∈ Set.Icc (0 : ℝ) 1),
      ‖curves n s - curves n t‖ ≤ L_tot * |s - t| := fun n s hs t ht => by
    let p := eqIdx n
    have hlen : 0 < b_i p.1 p.2 - a_i p.1 p.2 := sub_pos.mpr (hab_i p.1 p.2)
    have hsm : a_i p.1 p.2 + s * (b_i p.1 p.2 - a_i p.1 p.2) ∈ Set.Icc (a_i p.1 p.2) (b_i p.1 p.2) :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have htm : a_i p.1 p.2 + t * (b_i p.1 p.2 - a_i p.1 p.2) ∈ Set.Icc (a_i p.1 p.2) (b_i p.1 p.2) :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hdiff : |(a_i p.1 p.2 + s * (b_i p.1 p.2 - a_i p.1 p.2)) -
        (a_i p.1 p.2 + t * (b_i p.1 p.2 - a_i p.1 p.2))| =
        (b_i p.1 p.2 - a_i p.1 p.2) * |s - t| := by
      rw [show (a_i p.1 p.2 + s * (b_i p.1 p.2 - a_i p.1 p.2)) -
          (a_i p.1 p.2 + t * (b_i p.1 p.2 - a_i p.1 p.2)) =
          (b_i p.1 p.2 - a_i p.1 p.2) * (s - t) by ring, abs_mul, abs_of_pos hlen]
    have hterm : L_i p.1 * (b_i p.1 p.2 - a_i p.1 p.2) ≤ L_tot :=
      Finset.single_le_sum (fun q _ => mul_nonneg (hLi_nn q.1) (sub_nonneg.mpr (hab_i q.1 q.2).le))
        (Finset.mem_univ p)
    calc ‖curves n s - curves n t‖
        ≤ L_i p.1 * |(a_i p.1 p.2 + s * (b_i p.1 p.2 - a_i p.1 p.2)) -
            (a_i p.1 p.2 + t * (b_i p.1 p.2 - a_i p.1 p.2))| := hlip_i p.1 p.2 _ hsm _ htm
      _ = (L_i p.1 * (b_i p.1 p.2 - a_i p.1 p.2)) * |s - t| := by rw [hdiff]; ring
      _ ≤ L_tot * |s - t| := mul_le_mul_of_nonneg_right hterm (abs_nonneg _)
  refine ⟨r_loc, hrloc_pos, min_le_left _ _, hinj, fun {η'} hη' hη'_le => ?_⟩
  obtain ⟨cv, hcv_lt, hcv_av⟩ :=
    swarmW13_part2C_exists_ball_avoid_lipschitz_Icc curves hLtot_nn hη' hcurves_lip
  refine ⟨cv, hcv_lt, fun u hu i t ht hEq => ?_⟩
  have hmemK : γ i t ∈ K_box := ⟨euc2ProdToEuc4 (u, cv),
    ⟨(u, cv), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu,
      by simpa [Metric.mem_closedBall] using hcv_lt.le.trans hη'_le⟩, rfl⟩, hEq⟩
  obtain ⟨j, hj⟩ := hcov_i i t ht hmemK
  have hlen : 0 < b_i i j - a_i i j := sub_pos.mpr (hab_i i j)
  let s : ℝ := (t - a_i i j) / (b_i i j - a_i i j)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hj.1) hlen.le, (div_le_one hlen).mpr (by linarith [hj.2])⟩
  have hts : a_i i j + s * (b_i i j - a_i i j) = t := by dsimp only [s]; field_simp; ring
  have hz_src : euc2ProdToEuc4 (u, cv) ∈ φ.source :=
    (hbox_sub ⟨(u, cv), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.trans (by linarith),
      by simpa [Metric.mem_closedBall] using (hcv_lt.le.trans hη'_le).trans (by linarith)⟩, rfl⟩).1.1
  refine hcv_av (eqIdx.symm ⟨i, j⟩) s hs ?_
  dsimp only [curves]; rw [Equiv.apply_symm_apply, hts, ← hEq]
  change euc4SndCLM (φ.symm (φ (euc2ProdToEuc4 (u, cv)))) = cv
  rw [φ.left_inv hz_src]; ext q; fin_cases q <;> rfl

end LocalCurveAvoid

/-! ## Section 3: Finite Segment Decomposition of `swarmV5FinalUSegSet` -/

section FiniteUSeg

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma final_U_inter_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hHit : swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y) :
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2 := by
  have hone : ∀ (k₁ l₁ : fb.B.S3.S.κ) (b₁ b₂ : Bool) (x₁ y₁ : ClosedD2),
      (k₁, b₁, x₁) ≠ (l₁, b₂, y₁) →
      swarmV5FinalUCore fb k₁ b₁ x₁ = swarmV5FinalUCore fb l₁ b₂ y₁ → ‖(x₁ : Euc 2)‖ < 1 / 2 := by
    intro k₁ l₁ b₁ b₂ x₁ y₁ hne₁ hHit₁
    by_contra hge; push Not at hge
    let p₀ : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    let q₀ : StandardHandle := (y₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hx_raw : swarmV5FinalUCore fb k₁ b₁ x₁ = fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
      cases b₁; exact fb.U.meridianA_tubed_outer_eq k₁ p₀ hge; exact fb.U.meridianB_tubed_outer_eq k₁ p₀ hge
    have hq_fr : (if b₂ then (fb.U.meridianB_tubed l₁).framing else (fb.U.meridianA_tubed l₁).framing) q₀ =
        fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
      have h1 : (if b₂ then (fb.U.meridianB_tubed l₁).framing else (fb.U.meridianA_tubed l₁).framing) q₀ =
          swarmV5FinalUCore fb l₁ b₂ y₁ := by cases b₂ <;> rfl
      rw [h1, ← hHit₁, hx_raw]
    rcases fb.U.cap_cases l₁ b₂ q₀ with hraw | hadd
    · rw [hq_fr] at hraw
      by_cases hk : k₁ = l₁
      · subst hk
        by_cases hb : b₁ = b₂
        · subst hb
          have hpq : p₀ = q₀ := by
            cases b₁; exact fb.B.S3.pkg.meridianA_framing_injective k₁ hraw
            exact fb.B.S3.pkg.meridianB_framing_injective k₁ hraw
          exact hne₁ (by have := congrArg Prod.fst hpq; subst this; rfl)
        · cases b₁ <;> cases b₂
          · exact hb rfl
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨p₀, rfl⟩ ⟨q₀, hraw.symm⟩
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨q₀, hraw.symm⟩ ⟨p₀, rfl⟩
          · exact hb rfl
      · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hk)
          (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₁ b₁ ⟨p₀, rfl⟩)
          (hraw ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall l₁ b₂ ⟨q₀, rfl⟩)
    · exact Set.disjoint_left.mp (fb.U.added_outer_meridian l₁ k₁ b₂ b₁) (hq_fr ▸ hadd) ⟨p₀, hge, rfl⟩
  exact ⟨hone k l b b' x y hne hHit, hone l k b' b y x hne.symm hHit.symm⟩

/-- Every `swarmV5FinalUSegSet fb k b` is a finite union of straight closed line segments in `ClosedD2`. -/
theorem swarmW13_part2C_finite_USegList
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    ∃ (m : ℕ) (a bpt : Fin m → ClosedD2),
      swarmV5FinalUSegSet fb k b = ⋃ i : Fin m, Set.range (closedD2SegPath (a i) (bpt i)) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let κ := fb.B.S3.S.κ
  let trSet : κ → Set M := fun l =>
    (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.U.meridianA_tubed l).framing ∪ Set.range (fb.U.meridianB_tubed l).framing
  have hsub_tr : ∀ l b', Set.range (swarmV5FinalUCore fb l b') ⊆ trSet l := fun l b' _ ⟨x, hx⟩ => by
    rw [← hx]; cases b'
    · exact Or.inl (Or.inr ((fb.U.meridianA_tubed l).range_core_subset ⟨x, rfl⟩))
    · exact Or.inr ((fb.U.meridianB_tubed l).range_core_subset ⟨x, rfl⟩)
  let Near : Set κ := {l : κ | (Set.range (swarmV5FinalUCore fb k b) ∩ trSet l).Nonempty}
  have hNear_fin : Near.Finite :=
    swarmW13_locallyFinite_finite_inter_compact fb.U.transverse_lf
      (isCompact_range (swarmV5FinalUCore fb k b).continuous)
  have hU_bij : ∀ l b' p, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW13_part2C_Udisc fb l b').extMap (handleToEuc4 p)) ∘
        (swarmW13_part2C_Udisc fb l b').extMap) (handleToEuc4 p)) := fun l b' p => by
    cases b'; exact fb.U.meridianA_tubed_bij l p; exact fb.U.meridianB_tubed_bij l p
  have hUc : ∀ l b', (swarmW13_part2C_Udisc fb l b').core = swarmV5FinalUCore fb l b' := fun l b' => by
    cases b' <;> rfl
  have hUm : ∀ l b', discCoreMap4D (swarmW13_part2C_Udisc fb l b') =
      if b' then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l) :=
    fun l b' => by cases b' <;> rfl
  have hDist_fin : ∀ l b', (k, b) ≠ (l, b') →
      {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}.Finite :=
    fun l b' hne => by
      have hne3 : ∀ x y : ClosedD2, (k, b, x) ≠ (l, b', y) := fun x y h => hne (by
        injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)
      have hres := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
        (swarmW13_part2C_Udisc fb k b) (hU_bij k b) (swarmW13_part2C_Udisc fb l b')
        (fun x y hEq => by
          rw [hUc, hUc] at hEq; have h := final_U_inter_lt_half fb (hne3 x y) hEq
          exact ⟨by linarith [h.1], by linarith [h.2]⟩)
        (fun x y hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (by
            rw [hUm, hUm]; exact fb.U.cap_transverse k l b b' x y (hne3 x y)))
      simpa only [hUc] using hres.1
  have hDist_fin' : ∀ l b', (l, b') ≠ (k, b) →
      {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}.Finite :=
    fun l b' hne =>
      ((hDist_fin l b' hne.symm).image Prod.swap).subset fun ⟨x, y⟩ h => ⟨(y, x), h.symm, rfl⟩
  have hSelf_fin : {p : ClosedD2 × ClosedD2 |
      p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}.Finite := by
    have hres := disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
      (swarmW13_part2C_Udisc fb k b) (hU_bij k b)
      (fun x y hne hEq => by
        rw [hUc] at hEq
        have h := final_U_inter_lt_half fb (fun h => hne (congrArg (fun z => z.2.2) h)) hEq
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (by
          rw [hUm]; exact fb.U.cap_transverse k k b b x y (fun h => hne (congrArg (fun z => z.2.2) h))))
    simpa only [hUc] using hres.1
  let Pairs : Set (ClosedD2 × ClosedD2) :=
    (⋃ (l : κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
        {(p.1.1, (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)}) ∪
    (⋃ (l : κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
        {(p.1.2, (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)}) ∪
    (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}),
        {(p.1.1, (Classical.choose (fb.U.self_pair_fill k b) p).1.1),
         (p.1.2, (Classical.choose (fb.U.self_pair_fill k b) p).1.2)})
  have hPairs_fin : Pairs.Finite := by
    have hP1 : (⋃ (l : κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
        {(p.1.1, (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)}).Finite := by
      have hbd : (⋃ l ∈ Near, ⋃ (b' : Bool) (hne : (k, b) ≠ (l, b'))
          (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
          {(p.1.1, (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)}).Finite :=
        hNear_fin.biUnion fun l _ => Set.finite_iUnion fun b' => Set.finite_iUnion fun hne => by
          let : Finite {p : ClosedD2 × ClosedD2 |
            swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2} := (hDist_fin l b' hne).to_subtype
          exact Set.finite_iUnion fun _ => Set.finite_singleton _
      exact hbd.subset fun q hq => by
        obtain ⟨l, b', hne, p, hp⟩ := by simpa only [Set.mem_iUnion] using hq
        exact Set.mem_iUnion₂.mpr ⟨l, ⟨_, ⟨p.1.1, rfl⟩, hsub_tr l b' ⟨p.1.2, p.2.symm⟩⟩,
          Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hne, Set.mem_iUnion.mpr ⟨p, hp⟩⟩⟩⟩
    have hP2 : (⋃ (l : κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
        {(p.1.2, (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)}).Finite := by
      have hbd : (⋃ l ∈ Near, ⋃ (b' : Bool) (hne : (l, b') ≠ (k, b))
          (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
          {(p.1.2, (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)}).Finite :=
        hNear_fin.biUnion fun l _ => Set.finite_iUnion fun b' => Set.finite_iUnion fun hne => by
          let : Finite {p : ClosedD2 × ClosedD2 |
            swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2} := (hDist_fin' l b' hne).to_subtype
          exact Set.finite_iUnion fun _ => Set.finite_singleton _
      exact hbd.subset fun q hq => by
        obtain ⟨l, b', hne, p, hp⟩ := by simpa only [Set.mem_iUnion] using hq
        exact Set.mem_iUnion₂.mpr ⟨l, ⟨_, ⟨p.1.2, rfl⟩, hsub_tr l b' ⟨p.1.1, p.2⟩⟩,
          Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hne, Set.mem_iUnion.mpr ⟨p, hp⟩⟩⟩⟩
    have hP3 : (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}),
        {(p.1.1, (Classical.choose (fb.U.self_pair_fill k b) p).1.1),
         (p.1.2, (Classical.choose (fb.U.self_pair_fill k b) p).1.2)}).Finite := by
      let : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} := hSelf_fin.to_subtype
      exact Set.finite_iUnion fun _ => Set.toFinite _
    exact (hP1.union hP2).union hP3
  let F := hPairs_fin.toFinset
  let eqF : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i => (eqF i).1.1, fun i => (eqF i).1.2, ?_⟩
  ext x; constructor
  · rintro ((h1 | h2) | h3)
    · obtain ⟨l, b', hne, p, hx⟩ := by simpa only [Set.mem_iUnion] using h1
      let q : ClosedD2 × ClosedD2 := (p.1.1, (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)
      have hq : q ∈ F := hPairs_fin.mem_toFinset.mpr
        (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr
          ⟨hne, Set.mem_iUnion.mpr ⟨p, rfl⟩⟩⟩⟩)))
      exact Set.mem_iUnion.mpr ⟨eqF.symm ⟨q, hq⟩, by simpa [Equiv.apply_symm_apply, q] using hx⟩
    · obtain ⟨l, b', hne, p, hx⟩ := by simpa only [Set.mem_iUnion] using h2
      let q : ClosedD2 × ClosedD2 := (p.1.2, (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)
      have hq : q ∈ F := hPairs_fin.mem_toFinset.mpr
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr
          ⟨hne, Set.mem_iUnion.mpr ⟨p, rfl⟩⟩⟩⟩)))
      exact Set.mem_iUnion.mpr ⟨eqF.symm ⟨q, hq⟩, by simpa [Equiv.apply_symm_apply, q] using hx⟩
    · obtain ⟨p, hx | hx⟩ := Set.mem_iUnion.mp h3
      · let q := (p.1.1, (Classical.choose (fb.U.self_pair_fill k b) p).1.1)
        have hq : q ∈ F := hPairs_fin.mem_toFinset.mpr
          (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_insert _ _⟩))
        exact Set.mem_iUnion.mpr ⟨eqF.symm ⟨q, hq⟩, by simpa [Equiv.apply_symm_apply, q] using hx⟩
      · let q := (p.1.2, (Classical.choose (fb.U.self_pair_fill k b) p).1.2)
        have hq : q ∈ F := hPairs_fin.mem_toFinset.mpr
          (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_insert_of_mem _ rfl⟩))
        exact Set.mem_iUnion.mpr ⟨eqF.symm ⟨q, hq⟩, by simpa [Equiv.apply_symm_apply, q] using hx⟩
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    have hq := hPairs_fin.mem_toFinset.mp (eqF i).2
    have hseg_eq : ∀ {a₁ a₂ b₁ b₂ : ClosedD2}, (a₁, b₁) = (a₂, b₂) →
        x ∈ Set.range (closedD2SegPath a₁ b₁) → x ∈ Set.range (closedD2SegPath a₂ b₂) := by
      rintro _ _ _ _ h hx'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hx'
    rcases hq with (h1 | h2) | h3
    · obtain ⟨l, b', hne, p, hp⟩ := by simpa only [Set.mem_iUnion] using h1
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr
        ⟨hne, Set.mem_iUnion.mpr ⟨p, hseg_eq (Set.mem_singleton_iff.mp hp) hx⟩⟩⟩⟩))
    · obtain ⟨l, b', hne, p, hp⟩ := by simpa only [Set.mem_iUnion] using h2
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr
        ⟨hne, Set.mem_iUnion.mpr ⟨p, hseg_eq (Set.mem_singleton_iff.mp hp) hx⟩⟩⟩⟩))
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h3
      rcases hp with hp | hp
      · exact Or.inr (Set.mem_iUnion.mpr ⟨p, Or.inl (hseg_eq hp hx)⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨p, Or.inr (hseg_eq (Set.mem_singleton_iff.mp hp) hx)⟩)

end FiniteUSeg

end Poincare4DModern.Core
