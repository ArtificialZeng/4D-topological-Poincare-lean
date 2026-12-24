import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusDirectV4_CleanAndPairing

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage-1 Simultaneous 4D Guide-Arc Routing & Local Transverse Strip Charts
(`BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting`)

Foundational module 1 for Frontier #3 Obligation 1 (Stage-1 simultaneous 4D neck tubing):

1. **Multi-Arc 2D Strip Routing (`exists_disjoint_2d_strips_in_ball`)**:
   Iteratively invokes `exists_arc_avoiding_disjoint_closedDiscs_openD2` and
   `EmbeddedDisc2D.ofGlobalDiffeoEllipse` inside any ball `ball (0 : Euc 2) R` to route
   `m` pairwise disjoint smooth 2D tubular strips connecting prescribed distinct start/end
   pairs `(a i, b i)` while avoiding a finite forbidden point set `Z`.
2. **Parallel-Torus Quarter-Plane Transversality (`swarm_tube4d_whitney_parTorus_transverse`)**:
   Upgrades `swarm_directV4_whitney_hits_parTorus` (AGY #34) by proving exact manifold
   transversality `IsManifoldTransverseAt 4` between `discCoreMap4D (Qv.Q.S.whitney l)` and
   `(swarmLiftParTorus Qv hLift l sgn α ρ).torusMap ∘ (fun q => torusChordMap (euc2ProdToEuc4 (q, 0)))`
   at `(z_of α, 0)` for every `α ∈ (0, α_max]`.
3. **Regular Injective 4D Strip Charts (`exists_regular_injective_strip_chart`)**:
   Builds a smooth, everywhere-regular, globally injective 4D guide-arc chart
   `Ψ(y, s) := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ s, y))` on an open product box
   `ball 0 R_Ψ × (Ioo (-ε) (1 + ε) × Ioo (-ε) ε)` whenever `whitney l.core` is injective on
   the compact strip envelope `K_strip ⊆ ball 0 (bandStart l)`.
4. **4D Transverse Block Bijectivity (`tube4d_transverse_fst_block_bij`)**:
   Certifies `hAs_bij` / `hAe_bij` for `exists_matched_tubeNeck4D_disj` from
   `IsManifoldTransverseAt 4` between the guide sheet `s ↦ Ψ (0, s)` and the transverse sheet
   `u ↦ G (u, 0)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Multi-Arc Smooth 2D Strip Routing in `ball (0 : Euc 2) R` -/

section MultiArc2D

private def stripAffToStd (y_arc : ℝ) (s : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0, y_arc + s 1]

private def stripAffFromStd (y_arc : ℝ) (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![2 * (u 0 + 1 / 4), u 1 - y_arc]

private lemma contDiff_stripAffToStd (y_arc : ℝ) : ContDiff ℝ ∞ (stripAffToStd y_arc) := by
  unfold stripAffToStd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_stripAffFromStd (y_arc : ℝ) : ContDiff ℝ ∞ (stripAffFromStd y_arc) := by
  unfold stripAffFromStd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const

private lemma stripAffToStd_leftInv (y_arc : ℝ) (s : Euc 2) :
    stripAffFromStd y_arc (stripAffToStd y_arc s) = s := by
  ext i; fin_cases i <;> simp [stripAffToStd, stripAffFromStd]

private lemma stripAffToStd_rightInv (y_arc : ℝ) (u : Euc 2) :
    stripAffToStd y_arc (stripAffFromStd y_arc u) = u := by
  ext i; fin_cases i <;> simp [stripAffToStd, stripAffFromStd]

private def stripAffHomeo (y_arc : ℝ) : Euc 2 ≃ₜ Euc 2 where
  toFun := stripAffToStd y_arc
  invFun := stripAffFromStd y_arc
  left_inv := stripAffToStd_leftInv y_arc
  right_inv := stripAffToStd_rightInv y_arc
  continuous_toFun := (contDiff_stripAffToStd y_arc).continuous
  continuous_invFun := (contDiff_stripAffFromStd y_arc).continuous

private def scaleHomeo2D {R : ℝ} (hR : 0 < R) : Euc 2 ≃ₜ Euc 2 where
  toFun := fun u => R • u
  invFun := fun u => R⁻¹ • u
  left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  continuous_toFun := continuous_id.const_smul R
  continuous_invFun := continuous_id.const_smul R⁻¹

private lemma ellipse_strip_mem_unitBall {δ ε s0 s1 : ℝ}
    (hδ0 : 0 < δ) (hs0_lo : -ε ≤ s0) (hs0_hi : s0 ≤ 1 + ε) (hs1 : |s1| ≤ ε)
    (hε_half : ε ≤ δ / 2) (hε_sq : ε ≤ δ ^ 2 / (2 * (1 + (1 / 4 + δ)))) :
    let a_ell : ℝ := 1 / 4 + δ
    let w0 : ℝ := -(1 / 4 : ℝ) + (1 / 2 : ℝ) * s0
    (w0 / a_ell) ^ 2 + (s1 / δ) ^ 2 ≤ 1 := by
  intro a_ell w0
  have ha_ell : 0 < a_ell := by dsimp only [a_ell]; linarith only [hδ0]
  have hw0_abs : |w0| ≤ 1 / 4 + δ / 4 := by
    rw [abs_le]; dsimp only [w0]; constructor <;> linarith only [hs0_lo, hs0_hi, hε_half]
  have hw0_sq : w0 ^ 2 ≤ (1 / 4 + δ / 4) ^ 2 := by
    rw [← sq_abs w0]; nlinarith only [abs_nonneg w0, hw0_abs]
  have ha_diff : (3 / 4 : ℝ) * δ * a_ell ≤ a_ell ^ 2 - w0 ^ 2 := by
    have ha_eq : a_ell = 1 / 4 + δ := rfl
    nlinarith only [hδ0, hw0_sq, ha_eq]
  have hu0_sq : (w0 / a_ell) ^ 2 ≤ 1 - (3 / 4 : ℝ) * δ / a_ell := by
    rw [div_pow, le_sub_iff_add_le,
      div_add_div _ _ (pow_ne_zero 2 ha_ell.ne') ha_ell.ne', div_le_one (by positivity)]
    nlinarith only [ha_diff, ha_ell]
  have hden_pos : 0 < 2 * (1 + a_ell) := by linarith only [ha_ell]
  have hmul_le : |s1| * (2 * (1 + a_ell)) ≤ δ ^ 2 :=
    (le_div_iff₀ hden_pos).mp (hs1.trans hε_sq)
  have hs1_sq_mul : s1 ^ 2 * (4 * (1 + a_ell) ^ 2) ≤ δ ^ 4 := by
    have h1 : (|s1| * (2 * (1 + a_ell))) ^ 2 ≤ (δ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul_le 2
    rw [mul_pow, sq_abs] at h1
    linarith only [h1]
  have hu1_sq : (s1 / δ) ^ 2 ≤ δ / (2 * a_ell) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hδ0 2) (by positivity)]
    have hδ_le : δ ≤ 1 + a_ell := by dsimp only [a_ell]; linarith only [hδ0]
    have ha_le : a_ell ≤ 1 + a_ell := by linarith only [ha_ell]
    have h1 : s1 ^ 2 * (2 * a_ell) * (2 * (1 + a_ell)) ≤ s1 ^ 2 * (4 * (1 + a_ell) ^ 2) :=
      by nlinarith only [sq_nonneg s1, ha_le, hden_pos]
    have h2 : δ ^ 4 ≤ δ ^ 3 * (2 * (1 + a_ell)) := by
      have hδ3 : 0 ≤ δ ^ 3 := by positivity
      nlinarith only [hδ3, hδ_le, hδ0]
    have h4 := le_of_mul_le_mul_right (h1.trans (hs1_sq_mul.trans h2)) hden_pos
    nlinarith only [h4]
  have hfrac_le : δ / (2 * a_ell) ≤ (3 / 4 : ℝ) * δ / a_ell := by
    rw [div_le_div_iff₀ (by positivity) ha_ell]
    nlinarith only [hδ0, ha_ell]
  linarith only [hu0_sq, hu1_sq, hfrac_le]

private theorem exists_disjoint_2d_strips_openD2 :
    ∀ (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)},
      Z.Finite →
      (∀ i, a i ∈ OpenD2 ∧ b i ∈ OpenD2) →
      (∀ i, a i ∉ Z ∧ b i ∉ Z) →
      (∀ i j, a i ≠ b j) →
      (∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) →
      ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (D : Fin m → EmbeddedDisc2D),
        0 < ε ∧ ε ≤ 1 / 8 ∧
        (∀ i, ContDiff ℝ ∞ (Φ i)) ∧
        (∀ i, ContDiff ℝ ∞ (Φ i).symm) ∧
        (∀ i, Φ i (WithLp.toLp 2 ![0, 0]) = a i) ∧
        (∀ i, Φ i (WithLp.toLp 2 ![1, 0]) = b i) ∧
        (∀ i, (D i).disc ⊆ OpenD2) ∧
        (∀ i, Disjoint (D i).disc Z) ∧
        Pairwise (fun i j => Disjoint (D i).disc (D j).disc) ∧
        (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
          Φ i s ∈ (D i).disc) := by
  intro m
  induction m with
  | zero =>
    intro a b Z _ _ _ _ _
    exact ⟨Fin.elim0, 1 / 8, Fin.elim0, by norm_num, le_rfl,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro a b Z hZ hab_open hab_Z hab_ne hab_inj
    let a' : Fin m → Euc 2 := fun i => a i.castSucc
    let b' : Fin m → Euc 2 := fun i => b i.castSucc
    let Z' : Set (Euc 2) := Z ∪ {a (Fin.last m), b (Fin.last m)}
    have hZ' : Z'.Finite := hZ.union ((Set.finite_singleton _).union (Set.finite_singleton _))
    have hab'_open : ∀ i : Fin m, a' i ∈ OpenD2 ∧ b' i ∈ OpenD2 := fun i => hab_open i.castSucc
    have hab'_Z : ∀ i : Fin m, a' i ∉ Z' ∧ b' i ∉ Z' := fun i => by
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with hZ0 | hEq | hEq
        · exact (hab_Z i.castSucc).1 hZ0
        · exact (hab_inj _ _ hne).1 hEq
        · exact hab_ne i.castSucc (Fin.last m) hEq
      · rcases h with hZ0 | hEq | hEq
        · exact (hab_Z i.castSucc).2 hZ0
        · exact hab_ne (Fin.last m) i.castSucc hEq.symm
        · exact (hab_inj _ _ hne).2 hEq
    have hab'_ne : ∀ i j : Fin m, a' i ≠ b' j := fun i j => hab_ne i.castSucc j.castSucc
    have hab'_inj : ∀ i j : Fin m, i ≠ j → a' i ≠ a' j ∧ b' i ≠ b' j := fun i j hij =>
      hab_inj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))
    obtain ⟨Φ', ε', D', hε'0, hε'le, hΦ'_cd, hΦ'_inv, hΦ'_a, hΦ'_b, hD'_sub, hD'_Z', hD'_pw, hStrip'⟩ :=
      ih a' b' hZ' hab'_open hab'_Z hab'_ne hab'_inj
    have hD'_ab : ∀ i : Fin m, a (Fin.last m) ∉ (D' i).disc ∧ b (Fin.last m) ∉ (D' i).disc := fun i =>
      ⟨fun h => Set.disjoint_left.mp (hD'_Z' i) h (Or.inr (Or.inl rfl)),
       fun h => Set.disjoint_left.mp (hD'_Z' i) h (Or.inr (Or.inr rfl))⟩
    have hD'_Z : ∀ i : Fin m, Disjoint (D' i).disc Z := fun i =>
      (hD'_Z' i).mono_right subset_union_left
    obtain ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, hΨinv_cd, _, hΨ_a, hΨ_b, hΨ_strip⟩ :=
      exists_arc_avoiding_disjoint_closedDiscs_openD2
        (a (Fin.last m)) (b (Fin.last m)) (hab_ne (Fin.last m) (Fin.last m))
        (hab_open (Fin.last m)).1 (hab_open (Fin.last m)).2 hZ
        (hab_Z (Fin.last m)).1 (hab_Z (Fin.last m)).2
        D' hD'_sub hD'_pw hD'_ab hD'_Z
    let a_ell : ℝ := 1 / 4 + δ
    let b_ell : ℝ := δ
    have ha_ell : 0 < a_ell := by dsimp only [a_ell]; linarith
    have hb_ell : 0 < b_ell := hδ0
    let c_ell : Euc 2 := WithLp.toLp 2 ![0, y_arc]
    let D_last : EmbeddedDisc2D :=
      EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ hΨ_cd hΨinv_cd c_ell ha_ell hb_ell
    have hDlast_box : ∀ u : Euc 2, u ∈ Metric.closedBall (0 : Euc 2) 1 →
        let w := c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
        |w 0| ≤ 1 / 4 + δ ∧ |w 1 - y_arc| ≤ δ := by
      intro u hu
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu1
      have hu1' : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu1
      constructor
      · change |0 + a_ell * u 0| ≤ 1 / 4 + δ
        rw [zero_add, abs_mul, abs_of_pos ha_ell]
        exact mul_le_of_le_one_right ha_ell.le hu0
      · change |(y_arc + b_ell * u 1) - y_arc| ≤ δ
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hb_ell]
        exact mul_le_of_le_one_right hb_ell.le hu1'
    have hDlast_sub : D_last.disc ⊆ OpenD2 := by
      rintro _ ⟨u, hu, rfl⟩
      have hb := hDlast_box u hu
      exact (hΨ_strip _ hb.1 hb.2).1
    have hDlast_Z : Disjoint D_last.disc Z := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩
      have hb := hDlast_box u hu
      exact (hΨ_strip _ hb.1 hb.2).2.1
    have hDlast_disj : ∀ i : Fin m, Disjoint D_last.disc (D' i).disc := fun i => by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩
      have hb := hDlast_box u hu
      exact (hΨ_strip _ hb.1 hb.2).2.2 i
    let Φ_last : Euc 2 ≃ₜ Euc 2 := (stripAffHomeo y_arc).trans Ψ
    have hΦlast_cd : ContDiff ℝ ∞ Φ_last := hΨ_cd.comp (contDiff_stripAffToStd y_arc)
    have hΦlast_inv : ContDiff ℝ ∞ Φ_last.symm := (contDiff_stripAffFromStd y_arc).comp hΨinv_cd
    have hΦlast_a : Φ_last (WithLp.toLp 2 ![0, 0]) = a (Fin.last m) := by
      change Ψ (stripAffToStd y_arc (WithLp.toLp 2 ![0, 0])) = a (Fin.last m)
      have h1 : stripAffToStd y_arc (WithLp.toLp 2 ![0, 0]) = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
        ext i; fin_cases i <;> simp [stripAffToStd]
      rw [h1, hΨ_a]
    have hΦlast_b : Φ_last (WithLp.toLp 2 ![1, 0]) = b (Fin.last m) := by
      change Ψ (stripAffToStd y_arc (WithLp.toLp 2 ![1, 0])) = b (Fin.last m)
      have h1 : stripAffToStd y_arc (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
        ext i; fin_cases i
        · simp [stripAffToStd]; ring
        · simp [stripAffToStd]
      rw [h1, hΨ_b]
    let ε_last : ℝ := min (δ / 2) (δ ^ 2 / (2 * (1 + a_ell)))
    have hεlast0 : 0 < ε_last := lt_min (by positivity) (by positivity)
    let ε : ℝ := min ε' ε_last
    have hε0 : 0 < ε := lt_min hε'0 hεlast0
    have hεle : ε ≤ 1 / 8 := (min_le_left _ _).trans hε'le
    have hStrip_last : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ_last s ∈ D_last.disc := by
      intro s hs0 hs1
      have hε_le_last : ε ≤ ε_last := min_le_right _ _
      have hsum_le := ellipse_strip_mem_unitBall hδ0 hs0.1 hs0.2 hs1
        (hε_le_last.trans (min_le_left _ _)) (hε_le_last.trans (min_le_right _ _))
      let w0 : ℝ := -(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0
      let u : Euc 2 := WithLp.toLp 2 ![w0 / a_ell, s 1 / b_ell]
      have hu_norm_sq : ‖u‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        exact hsum_le
      have hu_mem : u ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff]
        nlinarith only [norm_nonneg u, hu_norm_sq]
      have heq_arg : c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] = stripAffToStd y_arc s := by
        ext i; fin_cases i
        · change 0 + a_ell * (w0 / a_ell) = w0
          rw [zero_add, mul_div_cancel₀ _ ha_ell.ne']
        · change y_arc + b_ell * (s 1 / b_ell) = y_arc + s 1
          rw [mul_div_cancel₀ _ hb_ell.ne']
      exact ⟨u, hu_mem, congrArg Ψ heq_arg⟩
    let Φ : Fin (m + 1) → (Euc 2 ≃ₜ Euc 2) := Fin.snoc Φ' Φ_last
    let D : Fin (m + 1) → EmbeddedDisc2D := Fin.snoc D' D_last
    refine ⟨Φ, ε, D, hε0, hεle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa [Φ] using hΦlast_cd
      · intro j; simpa [Φ] using hΦ'_cd j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa [Φ] using hΦlast_inv
      · intro j; simpa [Φ] using hΦ'_inv j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa [Φ] using hΦlast_a
      · intro j; simpa [Φ, a'] using hΦ'_a j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa [Φ] using hΦlast_b
      · intro j; simpa [Φ, b'] using hΦ'_b j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa [D] using hDlast_sub
      · intro j; simpa [D] using hD'_sub j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simpa [D] using hDlast_Z
      · intro j; simpa [D] using hD'_Z j
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _; simpa [D] using hDlast_disj j'
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _; simpa [D] using (hDlast_disj i').symm
        · intro j' hij
          have hne' : i' ≠ j' := fun h => hij (by rw [h])
          simpa [D] using hD'_pw hne'
    · intro i s hs0 hs1
      refine Fin.lastCases ?_ ?_ i
      · simpa [Φ, D] using hStrip_last s hs0 hs1
      · intro j
        have hε_le' : ε ≤ ε' := min_le_left _ _
        simpa [Φ, D] using hStrip' j s ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (hs1.trans hε_le')

/-- **Multi-Arc Smooth 2D Strip Routing in `Metric.ball (0 : Euc 2) R`**:
Routes `m` pairwise disjoint smooth 2D tubular strips connecting prescribed distinct start/end
pairs `(a i, b i)` inside `ball 0 R` while avoiding a finite forbidden point set `Z`. -/
theorem exists_disjoint_2d_strips_in_ball
    {R : ℝ} (hR : 0 < R) (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)}
    (hZ : Z.Finite)
    (hab_ball : ∀ i, a i ∈ Metric.ball (0 : Euc 2) R ∧ b i ∈ Metric.ball (0 : Euc 2) R)
    (hab_Z : ∀ i, a i ∉ Z ∧ b i ∉ Z)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_inj : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) :
    ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (K : Fin m → Set (Euc 2)),
      0 < ε ∧ ε ≤ 1 / 8 ∧
      (∀ i, ContDiff ℝ ∞ (Φ i)) ∧
      (∀ i, ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i, Φ i (WithLp.toLp 2 ![0, 0]) = a i) ∧
      (∀ i, Φ i (WithLp.toLp 2 ![1, 0]) = b i) ∧
      (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ Metric.ball (0 : Euc 2) R) ∧
      (∀ i, Disjoint (K i) Z) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ i s ∈ K i) := by
  let sc := scaleHomeo2D hR
  let a' : Fin m → Euc 2 := fun i => sc.symm (a i)
  let b' : Fin m → Euc 2 := fun i => sc.symm (b i)
  have hmem_open (x : Euc 2) (hx : x ∈ Metric.ball (0 : Euc 2) R) : sc.symm x ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    change ‖R⁻¹ • x‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]
    exact mem_ball_zero_iff.mp hx
  have hmem_ball (x : Euc 2) (hx : x ∈ OpenD2) : sc x ∈ Metric.ball (0 : Euc 2) R := by
    rw [mem_ball_zero_iff]
    change ‖R • x‖ < R
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    nlinarith
  obtain ⟨Φ', ε, D, hε0, hεle, hΦ'_cd, hΦ'_inv, hΦ'_a, hΦ'_b, hD_sub, hD_Z, hD_pw, hStrip⟩ :=
    exists_disjoint_2d_strips_openD2 m a' b' (hZ.image sc.symm)
      (fun i => ⟨hmem_open _ (hab_ball i).1, hmem_open _ (hab_ball i).2⟩)
      (fun i => ⟨fun ⟨z, hz, heq⟩ => (hab_Z i).1 (sc.symm.injective heq ▸ hz),
                 fun ⟨z, hz, heq⟩ => (hab_Z i).2 (sc.symm.injective heq ▸ hz)⟩)
      (fun i j heq => hab_ne i j (sc.symm.injective heq))
      (fun i j hij => ⟨fun heq => (hab_inj i j hij).1 (sc.symm.injective heq),
                       fun heq => (hab_inj i j hij).2 (sc.symm.injective heq)⟩)
  refine ⟨fun i => (Φ' i).trans sc, ε, fun i => sc '' (D i).disc, hε0, hεle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (contDiff_id.const_smul R).comp (hΦ'_cd i)
  · intro i; exact (hΦ'_inv i).comp (contDiff_id.const_smul R⁻¹)
  · intro i; change sc (Φ' i _) = a i; rw [hΦ'_a i]; exact sc.apply_symm_apply _
  · intro i; change sc (Φ' i _) = b i; rw [hΦ'_b i]; exact sc.apply_symm_apply _
  · intro i
    exact ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      ((D i).cd_φ.continuousOn.mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))).image
      sc.continuous
  · intro i; rintro _ ⟨x, hx, rfl⟩; exact hmem_ball x (hD_sub i hx)
  · intro i; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hz
    exact Set.disjoint_left.mp (hD_Z i) hx ⟨sc x, hz, sc.symm_apply_apply x⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := sc.injective heq
    exact Set.disjoint_left.mp (hD_pw hij) hx (hxy ▸ hy)
  · intro i s hs0 hs1; exact ⟨Φ' i s, hStrip i s hs0 hs1, rfl⟩

end MultiArc2D

/-! ## Section 2: Parallel-Torus Quarter-Plane Transversality -/

section QuarterTransversality

private lemma contDiff_torusChordCore_at_zero :
    ContDiffAt ℝ ∞ (fun q : Euc 2 => torusChordMap (euc2ProdToEuc4 (q, (0 : Euc 2)))) 0 := by
  have h0 (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Euc 2 => chordS1 (q i)) (0 : Euc 2) := by
    have hproj : ContDiffAt ℝ ∞ (fun q : Euc 2 => q i) (0 : Euc 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    have hmem : ((0 : Euc 2) i) ∈ Set.Ioo (-2 : ℝ) 2 := by
      simp only [PiLp.zero_apply, Set.mem_Ioo]; constructor <;> norm_num
    exact ContDiffAt.comp (g := chordS1) (f := fun q : Euc 2 => q i) (0 : Euc 2)
      (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds hmem)) hproj
  have heq : (fun q : Euc 2 => torusChordMap (euc2ProdToEuc4 (q, (0 : Euc 2)))) =
      fun q => euc2ProdToEuc4 (chordS1 (q 0), chordS1 (q 1)) := by
    funext q; simp [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [heq]
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (0 : Euc 2) ((h0 0).prodMk (h0 1))

private lemma torusChordCore_zero :
    torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))) =
      torusThickMap torusBaseE0 torusBaseE0 0 := by
  have hc0 : chordS1 0 = torusBaseE0 := by
    ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
  simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hc0]

private lemma fderiv_coord_zero_of_sq_sum_const
    {f : Euc 2 → Euc4} (hf : DifferentiableAt ℝ f 0) {i j : Fin 4} {c : ℝ}
    (hconst : ∀ᶠ u in 𝓝 (0 : Euc 2), (f u i) ^ 2 + (f u j) ^ 2 = c)
    (hi : f 0 i ≠ 0) (hj : f 0 j = 0) (q : Euc 2) :
    (fderiv ℝ f 0 q) i = 0 := by
  have hfi : HasFDerivAt (fun u : Euc 2 => f u i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ f 0)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 hf.hasFDerivAt
  have hfj : HasFDerivAt (fun u : Euc 2 => f u j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ f 0)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp 0 hf.hasFDerivAt
  have hfd := ((hfi.mul hfi).add (hfj.mul hfj)).fderiv
  have hconst_eq : (((fun u : Euc 2 => f u i) * fun u : Euc 2 => f u i) +
      (fun u : Euc 2 => f u j) * fun u : Euc 2 => f u j) =ᶠ[𝓝 (0 : Euc 2)]
      fun _ => c := hconst.mono fun u hu => by
    change f u i * f u i + f u j * f u j = c; simpa only [sq] using hu
  rw [Filter.EventuallyEq.fderiv_eq hconst_eq, fderiv_const_apply] at hfd
  have hq := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L q) hfd
  change (0 : ℝ) =
      f 0 i * (fderiv ℝ f 0 q) i + f 0 i * (fderiv ℝ f 0 q) i +
      (f 0 j * (fderiv ℝ f 0 q) j + f 0 j * (fderiv ℝ f 0 q) j) at hq
  have hmul : (2 * f 0 i) * (fderiv ℝ f 0 q) i = 0 := by rw [hj] at hq; linarith only [hq]
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hi)

private lemma swarmParTorusMap_core_sq_const
    (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) {u : Euc 2} (hu : ‖u‖ < 1) :
    let w := swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))
    (w 0) ^ 2 + (w 1) ^ 2 = (1 + Real.sin α / 64) ^ 2 ∧
    (w 2) ^ 2 + (w 3) ^ 2 = (1 - Real.sin α / 64) ^ 2 := by
  intro w
  have h0 : |u 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu).le.trans (by norm_num)
  have h1 : |u 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu).le.trans (by norm_num)
  have hch : torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))) =
      torusThickMap (chordS1 (u 0)) (chordS1 (u 1)) 0 := by
    simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnm := swarmParTorusMap_norms sgnV1 hα hρ0 hρ (norm_chordS1 h0) (norm_chordS1 h1)
    (by simp : ‖(0 : Euc 2)‖ ≤ 1)
  have hvf0 : swarmParFlipV1 sgnV1 (0 : Euc 2) = 0 := by
    cases sgnV1 <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1]
  have hvn0 : normalStripMap α ρ 0 = WithLp.toLp 2 ![0, Real.sin α] := by
    ext i; fin_cases i <;> simp [normalStripMap, stripAngle]
  have hvn0_0 : (normalStripMap α ρ 0) 0 = 0 := by rw [hvn0]; rfl
  have hvn0_1 : (normalStripMap α ρ 0) 1 = Real.sin α := by rw [hvn0]; rfl
  have hn1 : ‖euc4FstCLM w‖ = 1 + Real.sin α / 64 := by
    have h := hnm.1; rw [hvf0, hvn0_0, hvn0_1, zero_add] at h
    change ‖euc4FstCLM (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))))‖ = _
    rw [hch]; exact h
  have hn2 : ‖euc4SndCLM w‖ = 1 - Real.sin α / 64 := by
    have h := hnm.2; rw [hvf0, hvn0_0, hvn0_1, zero_sub, neg_div, ← sub_eq_add_neg] at h
    change ‖euc4SndCLM (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))))‖ = _
    rw [hch]; exact h
  constructor
  · have hsq := EuclideanSpace.norm_sq_eq (euc4FstCLM w)
    rw [Fin.sum_univ_two, hn1] at hsq
    change (1 + Real.sin α / 64) ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; exact hsq.symm
  · have hsq := EuclideanSpace.norm_sq_eq (euc4SndCLM w)
    rw [Fin.sum_univ_two, hn2] at hsq
    change (1 - Real.sin α / 64) ^ 2 = ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; exact hsq.symm

private lemma contDiffAt_comp_of_eq {g : Euc4 → Euc4} {f : Euc 2 → Euc4} {y : Euc4}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f 0) (hy : f 0 = y) :
    ContDiffAt ℝ ∞ (fun u => g (f u)) 0 :=
  ContDiffAt.comp 0 (hy.symm ▸ hg) hf

private lemma fderiv_comp_inj_of_eq {g : Euc4 → Euc4} {f : Euc 2 → Euc4} {y : Euc4}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f 0) (hy : f 0 = y)
    (hgi : Function.Injective (fderiv ℝ g y)) (hfi : Function.Injective (fderiv ℝ f 0)) :
    Function.Injective (fderiv ℝ (fun u => g (f u)) 0) := by
  subst hy
  have hc := fderiv_comp (g := g) (f := f) 0 (hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp))
  intro a b hab
  change (fderiv ℝ (g ∘ f) 0) a = (fderiv ℝ (g ∘ f) 0) b at hab
  rw [hc] at hab
  exact hfi (hgi hab)

private lemma swarmParTorusMap_chordCore_contDiffAt_zero
    (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 :=
  contDiffAt_comp_of_eq
    ((contDiffOn_swarmParTorusMap sgnV1 hα hρ0 hρ).contDiffAt
      (isOpen_swarmParTorusOpenDom.mem_nhds
        (torusThickMap_mem_swarmParTorusOpenDom norm_torusBaseE0 norm_torusBaseE0 (by simp))))
    contDiff_torusChordCore_at_zero torusChordCore_zero

private lemma swarmParTorusMap_core_fderiv_coords_zero
    (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (q : Euc 2) :
    (fderiv ℝ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 q) 0 = 0 ∧
    (fderiv ℝ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 q) 2 = 0 := by
  have hdiff_g : DifferentiableAt ℝ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 :=
    (swarmParTorusMap_chordCore_contDiffAt_zero sgnV1 hα hρ0 hρ).differentiableAt (by simp)
  have hg0 : swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) =
      WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] := by
    rw [torusChordCore_zero]; exact swarmParTorusMap_puncture_center sgnV1 hα hρ0 hρ
  have hsin_bd := abs_le.mp (Real.abs_sin_le_one α)
  have hconst : ∀ᶠ u in 𝓝 (0 : Euc 2),
      ((swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0) ^ 2 +
      ((swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 1) ^ 2 =
        (1 + Real.sin α / 64) ^ 2 ∧
      ((swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 2) ^ 2 +
      ((swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 3) ^ 2 =
        (1 - Real.sin α / 64) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) zero_lt_one] with u hu
    exact swarmParTorusMap_core_sq_const sgnV1 hα hρ0 hρ (mem_ball_zero_iff.mp hu)
  have h0 : swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) 0 ≠ 0 := by
    rw [hg0]; change 1 + Real.sin α / 64 ≠ 0; linarith only [hsin_bd.1]
  have h1 : swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) 1 = 0 := by
    rw [hg0]; rfl
  have h2 : swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) 2 ≠ 0 := by
    rw [hg0]; change 1 - Real.sin α / 64 ≠ 0; linarith only [hsin_bd.2]
  have h3 : swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) 3 = 0 := by
    rw [hg0]; rfl
  exact ⟨fderiv_coord_zero_of_sq_sum_const hdiff_g (hconst.mono fun _ h => h.1) h0 h1 q,
         fderiv_coord_zero_of_sq_sum_const hdiff_g (hconst.mono fun _ h => h.2) h2 h3 q⟩

private lemma torusChordCore_inj_fderiv_zero :
    Function.Injective (fderiv ℝ (fun u : Euc 2 => torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))) 0) := by
  let c : Euc 2 → Euc4 := fun u => torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))
  let inv : Euc4 → Euc 2 := fun z =>
    WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)]
  have hmem0 : c 0 ∈ torusThickOpenDom := by
    rw [show c 0 = torusThickMap torusBaseE0 torusBaseE0 0 from torusChordCore_zero]
    exact (torusThickInv_leftInverse_open norm_torusBaseE0 norm_torusBaseE0
      (by simp) (by simp)).2.2.2
  have hth0 : torusThickInvTheta (c 0) = torusBaseE0 := by
    rw [show c 0 = torusThickMap torusBaseE0 torusBaseE0 0 from torusChordCore_zero]
    exact (torusThickInv_leftInverse norm_torusBaseE0 norm_torusBaseE0 (by simp)).1
  have hph0 : torusThickInvPhi (c 0) = torusBaseE0 := by
    rw [show c 0 = torusThickMap torusBaseE0 torusBaseE0 0 from torusChordCore_zero]
    exact (torusThickInv_leftInverse norm_torusBaseE0 norm_torusBaseE0 (by simp)).2.1
  have hInv_cd := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hmem0)
  have hinv_at : ContDiffAt ℝ ∞ inv (c 0) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiffOn_chordInv.contDiffAt
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
          (by change -1 < torusThickInvTheta (c 0) 0; rw [hth0]; norm_num [torusBaseE0]))).comp _ hInv_cd.fst
    · exact (contDiffOn_chordInv.contDiffAt
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
          (by change -1 < torusThickInvPhi (c 0) 0; rw [hph0]; norm_num [torusBaseE0]))).comp _ hInv_cd.snd.fst
  have hleft : (inv ∘ c) =ᶠ[𝓝 (0 : Euc 2)] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) (by norm_num : (0 : ℝ) < 1)] with u hu
    have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have h0 : |u 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu').trans (by norm_num)
    have h1 : |u 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu').trans (by norm_num)
    have hch : c u = torusThickMap (chordS1 (u 0)) (chordS1 (u 1)) 0 := by
      simp [c, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    obtain ⟨ht, hp, _⟩ := torusThickInv_leftInverse (v := (0 : Euc 2))
      (norm_chordS1 h0.le) (norm_chordS1 h1.le) (by simp)
    ext i; fin_cases i
    · change chordInv (torusThickInvTheta (c u)) = u 0
      rw [hch, ht, chordInv_chordS1 h0]
    · change chordInv (torusThickInvPhi (c u)) = u 1
      rw [hch, hp, chordInv_chordS1 h1]
  have hfd := hleft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 (hinv_at.differentiableAt (by simp))
    (contDiff_torusChordCore_at_zero.differentiableAt (by simp)), fderiv_id] at hfd
  intro v w hvw
  have hv := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hfd
  have hw := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w) hfd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [← hv, ← hw, hvw]

private lemma swarmParTorusMap_chordCore_fderiv_inj
    (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Function.Injective (fderiv ℝ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0) :=
  let hmem0 : torusThickMap torusBaseE0 torusBaseE0 0 ∈ swarmParTorusOpenDom :=
    torusThickMap_mem_swarmParTorusOpenDom norm_torusBaseE0 norm_torusBaseE0 (by simp)
  fderiv_comp_inj_of_eq
    ((contDiffOn_swarmParTorusMap sgnV1 hα hρ0 hρ).contDiffAt
      (isOpen_swarmParTorusOpenDom.mem_nhds hmem0))
    contDiff_torusChordCore_at_zero torusChordCore_zero
    (swarmParTorusMap_bijective_fderiv sgnV1 hα hρ0 hρ hmem0).1
    torusChordCore_inj_fderiv_zero

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma tube4d_chart_transition_bij
    {e₀ e₁ : OpenPartialHomeomorph M Euc4}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {p : M} (hp₀ : p ∈ e₀.source) (hp₁ : p ∈ e₁.source) :
    ContDiffAt ℝ ∞ (e₁ ∘ e₀.symm) (e₀ p) ∧
    Function.Bijective (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)) := by
  have htr : ContDiffAt ℝ ∞ (e₁ ∘ e₀.symm) (e₀ p) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (by rwa [e₀.left_inv hp₀]))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hp₀))))
  have hinv : ContDiffAt ℝ ∞ (e₀ ∘ e₁.symm) (e₁ p) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt
        (e₀.open_source.mem_nhds (by rwa [e₁.left_inv hp₁]))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source hp₁))))
  have hev : (e₀ ∘ e₁.symm) ∘ (e₁ ∘ e₀.symm) =ᶠ[𝓝 (e₀ p)] id := by
    have h1 : e₀.symm ⁻¹' e₁.source ∈ 𝓝 (e₀ p) :=
      (e₀.continuousOn_symm.continuousAt
        (e₀.open_target.mem_nhds (e₀.map_source hp₀))).preimage_mem_nhds
        (e₁.open_source.mem_nhds (by rwa [e₀.left_inv hp₀]))
    filter_upwards [h1, e₀.open_target.mem_nhds (e₀.map_source hp₀)] with w hw1 hw2
    simp only [Function.comp_apply, id_eq]; rw [e₁.left_inv hw1, e₀.right_inv hw2]
  have hval : (e₁ ∘ e₀.symm) (e₀ p) = e₁ p := by
    simp only [Function.comp_apply, e₀.left_inv hp₀]
  have hc := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hval ▸ hinv.differentiableAt (by simp))
    (htr.differentiableAt (by simp)), fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hc
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  exact ⟨htr, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma tube4d_parTorus_puncture_mem_interior
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap
      (torusThickMap torusBaseE0 torusBaseE0 0) ∈ interior (Qv.swarmClosedTorusCarrier l) := by
  let T := swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ
  let U0 : Set Euc4 := torusThickOpenDom ∩ {w : Euc4 | ‖torusThickInvV w‖ < 1}
  have hU0_open : IsOpen U0 :=
    (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.norm).isOpen_inter_preimage
      isOpen_torusThickOpenDom (isOpen_lt continuous_id continuous_const)
  have hU0_sub : U0 ⊆ swarmFullThickTorus4D := by
    intro w ⟨hwDom, hwv⟩
    have hn1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hwDom.1]
    have hn2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hwDom.2.2.1]
    have hθ : ‖torusThickInvTheta w‖ = 1 := by
      unfold torusThickInvTheta
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
    have hφ : ‖torusThickInvPhi w‖ = 1 := by
      unfold torusThickInvPhi
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
    have hrec : w = torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) (torusThickInvV w) := by
      unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
      have hc1 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod w).1‖ - 1)) = ‖(euc4ToEuc2Prod w).1‖ := by ring
      have hc2 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod w).2‖ - 1)) = ‖(euc4ToEuc2Prod w).2‖ := by ring
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, hc2,
        smul_smul, mul_inv_cancel₀ hn1.ne', mul_inv_cancel₀ hn2.ne', one_smul]
      exact (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
    exact ⟨torusThickInvTheta w, torusThickInvPhi w, torusThickInvV w, hθ, hφ, hwv.le, hrec⟩
  have hw0_U0 : torusThickMap torusBaseE0 torusBaseE0 0 ∈ U0 := by
    obtain ⟨_, _, h3, hdom⟩ := torusThickInv_leftInverse_open (v := (0 : Euc 2))
      norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)
    refine ⟨hdom, ?_⟩
    change ‖torusThickInvV (torusThickMap torusBaseE0 torusBaseE0 0)‖ < 1
    rw [h3, norm_zero]; norm_num
  exact mem_interior.mpr ⟨T.torusMap '' U0, (Set.image_mono hU0_sub).trans T.subset_body_union_puncture,
    isOpen_image_of_contMDiffOn_bijective_fderiv T.htor_open T.htor_cd T.htor_bij hU0_open
      (hU0_sub.trans T.htor_dom_full),
    ⟨torusThickMap torusBaseE0 torusBaseE0 0, hw0_U0, rfl⟩⟩

private lemma tube4d_whitney_core_chart_coords_and_inj
    (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ)
    (z : ClosedD2) (hz_lt : ‖(z : Euc 2)‖ < 1)
    (hp0_int : (Qv.Q.S.whitney l).core z ∈ interior (Qv.swarmClosedTorusCarrier l))
    (hp0_src : (Qv.Q.S.whitney l).core z ∈ (Qv.Q.cornerChart l).chart.e.source) :
    let L_W := fderiv ℝ ((Qv.Q.cornerChart l).chart.e ∘ discCoreMap4D (Qv.Q.S.whitney l)) z.1
    (∀ v : Euc 2, (L_W v) 1 = 0 ∧ (L_W v) 3 = 0) ∧ Function.Injective L_W := by
  intro L_W
  let W := Qv.Q.S.whitney l
  let ch := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * ch.scale < ch.radius := (Qv.Q.cornerChart l).scale_four
  have hcore_z : discCoreMap4D W z.1 = W.core z :=
    W.extMap_eq (z, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCore_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) :=
    W.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  constructor
  · have hev : ∀ᶠ u in 𝓝 z.1,
        (ch.e (discCoreMap4D W u)) 1 = ch.center 1 ∧
        (ch.e (discCoreMap4D W u)) 3 = ch.center 3 := by
      have hU : (Metric.ball (0 : Euc 2) 1 ∩
          discCoreMap4D W ⁻¹' (interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source)) ∈ 𝓝 z.1 :=
        (Metric.isOpen_ball.inter ((isOpen_interior.inter ch.e.open_source).preimage
          hCore_cd.continuous)).mem_nhds
            ⟨mem_ball_zero_iff.mpr hz_lt, by
              show discCoreMap4D W z.1 ∈ interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source
              rw [hcore_z]; exact ⟨hp0_int, hp0_src⟩⟩
      filter_upwards [hU] with u hu
      let ud : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu.1).le⟩
      have hcu : W.core ud = discCoreMap4D W u :=
        (W.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rcases Qv.body_own_whitney_model l ⟨⟨ud, hcu⟩, interior_subset hu.2.1⟩ with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
      have hwt : ch.scaledAffine w ∈ ch.e.target := by
        apply ch.closedBall_subset_target
        rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
        nlinarith only [mem_closedBall_zero_iff.mp hw4, hR4, ch.scale_pos]
      have hce : ch.e (discCoreMap4D W u) = ch.center + ch.scale • w := by
        rw [← hEq, SmoothChart4D.scaledEmbed, ch.e.right_inv hwt]; rfl
      rw [hce]
      exact ⟨by simp [hwQ.2.1], by simp [hwQ.2.2.2]⟩
    have hdiff_W : DifferentiableAt ℝ (ch.e ∘ discCoreMap4D W) z.1 :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
          (ch.e.open_source.mem_nhds (hcore_z ▸ hp0_src))).comp z.1
          hCore_cd.contMDiffAt)).differentiableAt (by simp)
    intro v
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp z.1 hdiff_W.hasFDerivAt).fderiv
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp z.1 hdiff_W.hasFDerivAt).fderiv
    have hev1 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) ∘ ch.e ∘ discCoreMap4D W) =ᶠ[𝓝 z.1]
        fun _ => ch.center 1 := hev.mono fun _ h => h.1
    have hev3 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) ∘ ch.e ∘ discCoreMap4D W) =ᶠ[𝓝 z.1]
        fun _ => ch.center 3 := hev.mono fun _ h => h.2
    rw [hev1.fderiv_eq, fderiv_const_apply] at h1
    rw [hev3.fderiv_eq, fderiv_const_apply] at h3
    exact ⟨by simpa [L_W] using (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm,
           by simpa [L_W] using (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h3).symm⟩
  · let p_h : StandardHandle := (z, ⟨0, mem_closedBall_self zero_le_one⟩)
    let e0 := chartAt Euc4 (W.extMap (handleToEuc4 p_h))
    have hW_p0 : W.extMap (handleToEuc4 p_h) = W.core z := W.extMap_eq p_h
    have hp0_e0 : W.core z ∈ e0.source := by rw [← hW_p0]; exact mem_chart_source Euc4 _
    obtain ⟨htr_cd, htr_bij⟩ := tube4d_chart_transition_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) ch.e_mem_atlas
      hp0_e0 hp0_src
    let ι₁ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hev_W : (ch.e ∘ discCoreMap4D W) =ᶠ[𝓝 z.1]
        ((ch.e ∘ e0.symm) ∘ (e0 ∘ W.extMap)) ∘ ι₁ := by
      have hs : discCoreMap4D W ⁻¹' e0.source ∈ 𝓝 z.1 :=
        hCore_cd.continuous.continuousAt.preimage_mem_nhds
          (e0.open_source.mem_nhds (by rw [hcore_z]; exact hp0_e0))
      filter_upwards [hs] with u hu
      change ch.e (discCoreMap4D W u) = ch.e (e0.symm (e0 (discCoreMap4D W u)))
      rw [e0.left_inv hu]
    have hdiff_eW : DifferentiableAt ℝ (e0 ∘ W.extMap) (handleToEuc4 p_h) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e0.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have htr_at : DifferentiableAt ℝ (ch.e ∘ e0.symm) ((e0 ∘ W.extMap) (handleToEuc4 p_h)) := by
      change DifferentiableAt ℝ (ch.e ∘ e0.symm) (e0 (W.extMap (handleToEuc4 p_h)))
      rw [hW_p0]; exact htr_cd.differentiableAt (by simp)
    have hιz : ι₁ z.1 = handleToEuc4 p_h := rfl
    have hLW_eq : L_W = (fderiv ℝ (ch.e ∘ e0.symm) (e0 (W.core z))).comp
        ((fderiv ℝ (e0 ∘ W.extMap) (handleToEuc4 p_h)).comp ι₁) := by
      dsimp only [L_W]
      rw [hev_W.fderiv_eq,
        fderiv_comp (g := (ch.e ∘ e0.symm) ∘ (e0 ∘ W.extMap)) (f := ⇑ι₁) z.1
          (by rw [hιz]; exact htr_at.comp (handleToEuc4 p_h) hdiff_eW) ι₁.differentiableAt,
        hιz,
        fderiv_comp (g := ch.e ∘ e0.symm) (f := e0 ∘ W.extMap) (handleToEuc4 p_h) htr_at hdiff_eW,
        ι₁.fderiv, ContinuousLinearMap.comp_assoc]
      change (fderiv ℝ (ch.e ∘ e0.symm) (e0 (W.extMap (handleToEuc4 p_h)))).comp _ = _
      rw [hW_p0]
    have hι₁_inj : Function.Injective ι₁ := fun x y hxy => by
      simpa [ι₁, euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using
        congrArg euc4FstCLM hxy
    rw [hLW_eq]
    exact htr_bij.1.comp ((Qv.Q.S.whitney_bij_fderiv l p_h).1.comp hι₁_inj)

/-- **Exact Manifold Transversality of `whitney l` and `swarmLiftParTorus l sgn α ρ`**:
For EVERY `z : ClosedD2` with `‖(z : Euc 2)‖ < 1` hitting the puncture center of
`T := swarmLiftParTorus Qv hLift l sgn α ρ`, the Whitney core `discCoreMap4D (whitney l)` and
the parallel torus core `u ↦ T.torusMap (torusChordMap (u, 0))` intersect transversely at `(z.1, 0)`! -/
theorem swarm_tube4d_whitney_parTorus_transverse
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (z : ClosedD2) (hz_lt : ‖(z : Euc 2)‖ < 1)
    (hhit : (Qv.Q.S.whitney l).core z =
      (Qv.Q.cornerChart l).chart.scaledEmbed
        (WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0])) :
    let T := swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ
    IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
      (fun u : Euc 2 => T.torusMap (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))))
      z.1 0 := by
  intro T
  let ch := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * ch.scale < ch.radius := (Qv.Q.cornerChart l).scale_four
  have hcore_z : discCoreMap4D (Qv.Q.S.whitney l) z.1 = (Qv.Q.S.whitney l).core z :=
    (Qv.Q.S.whitney l).extMap_eq (z, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hg0_M : T.torusMap (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) =
      (Qv.Q.S.whitney l).core z := by
    rw [torusChordCore_zero, T.puncture_center_eq, hhit]
  have hp0_int : (Qv.Q.S.whitney l).core z ∈ interior (Qv.swarmClosedTorusCarrier l) := by
    rw [← hg0_M, torusChordCore_zero]
    exact tube4d_parTorus_puncture_mem_interior Qv hLift l sgnV1 hα hρ0 hρ
  have hmem_full : torusThickMap torusBaseE0 torusBaseE0 0 ∈ swarmFullThickTorus4D :=
    ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
  have hg0_tgt : ch.scaledAffine
      (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))))) ∈
      ch.e.target := by
    apply ch.closedBall_subset_target
    rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ch.scale_pos.le, torusChordCore_zero]
    have h2 := mem_ball_zero_iff.mp (swarmParTorusMap_mem_ball2 sgnV1 hα hρ0 hρ hmem_full)
    nlinarith only [h2, hR4, ch.scale_pos]
  have hp0_src : (Qv.Q.S.whitney l).core z ∈ ch.e.source := by
    rw [← hg0_M]; exact ch.e.map_target hg0_tgt
  have hCore_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney l)) :=
    (Qv.Q.S.whitney l).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hgeuc_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 :=
    swarmParTorusMap_chordCore_contDiffAt_zero sgnV1 hα hρ0 hρ
  have hgaff_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => ch.scaledAffine
      (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))))) 0 :=
    ContDiffAt.comp (g := ch.scaledAffine)
      (f := fun u : Euc 2 => swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))))
      0 (contDiff_const.add (contDiff_id.const_smul ch.scale)).contDiffAt hgeuc_cd
  have hgM_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc 2 => T.torusMap (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 :=
    ContMDiffAt.comp (g := ch.e.symm)
      (f := fun u : Euc 2 => ch.scaledAffine
        (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))))
      0 ((contMDiffOn_symm_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
        (ch.e.open_target.mem_nhds hg0_tgt)) hgaff_cd.contMDiffAt
  rw [isManifoldTransverseAt_iff_chart hCore_cd.contMDiffAt hgM_cd ch.e_mem_atlas
    (hcore_z ▸ hp0_src) (hg0_M ▸ hp0_src)]
  intro _
  obtain ⟨hLW_coords, hLW_inj⟩ :=
    tube4d_whitney_core_chart_coords_and_inj Qv l z hz_lt hp0_int hp0_src
  let L_W := fderiv ℝ (ch.e ∘ discCoreMap4D (Qv.Q.S.whitney l)) z.1
  let L_T := fderiv ℝ (ch.e ∘ fun u : Euc 2 =>
    T.torusMap (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0
  have hev_T : (ch.e ∘ fun u : Euc 2 =>
      T.torusMap (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) =ᶠ[𝓝 (0 : Euc 2)]
      fun u => ch.center + ch.scale •
        swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))) := by
    have hcont : ContinuousAt (fun u => ch.scaledAffine
        (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2)))))) 0 :=
      (continuous_const.add (continuous_id.const_smul ch.scale)).continuousAt.comp hgeuc_cd.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (ch.e.open_target.mem_nhds hg0_tgt)] with u hu
    exact ch.e.right_inv hu
  have hLT_eq : L_T = ch.scale • fderiv ℝ (fun u : Euc 2 =>
      swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, (0 : Euc 2))))) 0 := by
    dsimp only [L_T]; rw [hev_T.fderiv_eq]
    exact ((hasFDerivAt_const ch.center (0 : Euc 2)).add
      ((hgeuc_cd.differentiableAt (by simp)).hasFDerivAt.const_smul ch.scale)).fderiv.trans
      (by simp)
  have hLT_coords : ∀ q : Euc 2, (L_T q) 0 = 0 ∧ (L_T q) 2 = 0 := fun q => by
    have h02 := swarmParTorusMap_core_fderiv_coords_zero sgnV1 hα hρ0 hρ q
    rw [hLT_eq]; simp [h02.1, h02.2]
  have hLT_inj : Function.Injective L_T := by
    rw [hLT_eq]
    intro x y hxy
    exact swarmParTorusMap_chordCore_fderiv_inj sgnV1 hα hρ0 hρ
      (smul_right_injective Euc4 ch.scale_pos.ne' hxy)
  have hdisj : Disjoint (LinearMap.range L_W.toLinearMap) (LinearMap.range L_T.toLinearMap) := by
    rw [Submodule.disjoint_def]
    rintro w ⟨v, hv⟩ ⟨q, hq⟩
    ext i; fin_cases i
    · rw [← hq]; exact (hLT_coords q).1
    · rw [← hv]; exact (hLW_coords v).1
    · rw [← hq]; exact (hLT_coords q).2
    · rw [← hv]; exact (hLW_coords v).2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range L_W.toLinearMap) (LinearMap.range L_T.toLinearMap)
  rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hLW_inj,
    LinearMap.finrank_range_of_inj hLT_inj, finrank_euclideanSpace_fin] at hsum
  exact Submodule.eq_top_of_finrank_eq (by rw [hsum, finrank_euclideanSpace_fin])

end QuarterTransversality

/-! ## Section 3: Regular Injective 4D Strip Charts & Transverse Block Bijectivity -/

section StripChart4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

lemma tube4d_bijective_fderiv_eventually {f : Euc4 → Euc4} {z₀ : Euc4}
    (hf : ContDiffAt ℝ ∞ f z₀) (hb : Function.Bijective (fderiv ℝ f z₀)) :
    ∀ᶠ z in 𝓝 z₀, Function.Bijective (fderiv ℝ f z) := by
  let Lc : Euc4 →L[ℝ] Euc4 := fderiv ℝ f z₀
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective Lc (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  let Lsc : Euc4 →L[ℝ] Euc4 := L.symm.toContinuousLinearMap
  let ε : ℝ := (‖Lsc‖ + 1)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith [norm_nonneg Lsc])
  have hcont : ContinuousAt (fderiv ℝ f) z₀ := hf.continuousAt_fderiv (by simp)
  filter_upwards [hcont.preimage_mem_nhds (Metric.ball_mem_nhds Lc hε_pos)] with z hz
  have hdist : ‖Lc - fderiv ℝ f z‖ < ε := by
    rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hz
  have hinj : Function.Injective (fderiv ℝ f z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hlv : Lsc ((Lc - fderiv ℝ f z) v) = v := by
      change L.symm (L v - fderiv ℝ f z v) = v
      rw [hv, sub_zero, L.symm_apply_apply]
    have hle1 : ‖v‖ ≤ ‖Lsc‖ * ‖(Lc - fderiv ℝ f z) v‖ := by
      conv_lhs => rw [← hlv]
      exact ContinuousLinearMap.le_opNorm Lsc _
    have hle2 : ‖(Lc - fderiv ℝ f z) v‖ ≤ ‖Lc - fderiv ℝ f z‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hden : 0 < ‖Lsc‖ + 1 := by linarith [norm_nonneg Lsc]
    have hprod : ‖Lsc‖ * ‖Lc - fderiv ℝ f z‖ < 1 :=
      (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)).trans_lt
        (by dsimp only [ε]; rw [mul_inv_lt_iff₀ hden]; linarith)
    have hle3 : ‖v‖ ≤ (‖Lsc‖ * ‖Lc - fderiv ℝ f z‖) * ‖v‖ := by nlinarith only [hle1, hle2, norm_nonneg Lsc]
    nlinarith only [hle3, hprod, hv_pos]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Regular Injective 4D Strip Chart Builder**:
Given a smooth global 2D diffeomorphism `Φ : Euc 2 ≃ₜ Euc 2` mapping `[-ε, 1 + ε] × [-ε, ε]`
into a compact set `K_strip ⊆ ball (0 : Euc 2) 1` on which `(whitney l).core` is injective,
constructs `R_Ψ ∈ (0, 1]` such that the 4D guide-arc chart
`Ψ (y, s) := (whitney l).extMap (euc2ProdToEuc4 (Φ s, y))` is `C^∞`, everywhere regular, and
globally injective on the open product box
`U_Ψ := {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Ioo (-ε) (1 + ε) ∧ |(euc4SndCLM z) 1| < ε}`! -/
theorem exists_regular_injective_strip_chart
    (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ)
    (Φ : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_inv : ContDiff ℝ ∞ Φ.symm)
    {ε : ℝ} (_hε : 0 < ε) {K_strip : Set (Euc 2)}
    (hK_cpt : IsCompact K_strip) (hK_sub : K_strip ⊆ Metric.ball (0 : Euc 2) 1)
    (hStrip_sub : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε → Φ s ∈ K_strip)
    (hK_inj : ∀ x y : ClosedD2, x.1 ∈ K_strip → y.1 ∈ K_strip →
      (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y → x = y) :
    let Ψ : Euc4 → M := fun z =>
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))
    ∃ R_Ψ : ℝ, 0 < R_Ψ ∧ R_Ψ ≤ 1 ∧
      let U_Ψ : Set Euc4 :=
        {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-ε) (1 + ε) ∧ |(euc4SndCLM z) 1| < ε}
      IsOpen U_Ψ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ ∧
      (∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z)) ∧
      Set.InjOn Ψ U_Ψ := by
  intro Ψ
  let W := Qv.Q.S.whitney l
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  -- Lift `K_strip × {0}` to `StandardHandle`:
  let A : Set StandardHandle := {p : StandardHandle | p.1.1 ∈ K_strip ∧ (p.2 : Euc 2) = 0}
  have hA_cpt : IsCompact A :=
    ((hK_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  let Bad : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1 ≠ pq.2 ∧ W.framing pq.1 = W.framing pq.2}
  have hBad_cl : IsClosed Bad := swarm_isClosed_offdiag_coincidences W.framing W.locally_injective
  have hAA_sub : A ×ˢ A ⊆ Badᶜ := by
    rintro ⟨p, q⟩ ⟨⟨hpK, hp0⟩, ⟨hqK, hq0⟩⟩ ⟨hne, hEq⟩
    have hp' : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
    have hq' : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq0)
    rw [hp', hq'] at hEq
    exact hne (by rw [hp', hq', hK_inj p.1 q.1 hpK hqK hEq])
  obtain ⟨U_A, V_A, hUA, hVA, hAU, hAV, hUV⟩ :=
    generalized_tube_lemma hA_cpt hA_cpt hBad_cl.isOpen_compl hAA_sub
  obtain ⟨r_inj, hr_inj0, hr_inj_sub⟩ :=
    hA_cpt.exists_thickening_subset_open (hUA.inter hVA) (subset_inter hAU hAV)
  -- Regularity neighborhood of `handleToEuc4 '' A` for `W.extMap`:
  have hReg_pt (p : StandardHandle) :
      ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 p ∈ U ∧
        ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    let e0 := chartAt Euc4 (W.extMap (handleToEuc4 p))
    have hcont : ContDiffAt ℝ ∞ (e0 ∘ W.extMap) (handleToEuc4 p) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)
    have hsrc : W.extMap ⁻¹' e0.source ∈ 𝓝 (handleToEuc4 p) :=
      W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds (mem_chart_source Euc4 _))
    have hbij_ev := tube4d_bijective_fderiv_eventually hcont (Qv.Q.S.whitney_bij_fderiv l p)
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hsrc hbij_ev)
    refine ⟨U, hU_open, hpU, fun z hz => ?_⟩
    let e1 := chartAt Euc4 (W.extMap z)
    have hz_src : W.extMap z ∈ e0.source := (hU_sub hz).1
    obtain ⟨htr_cd, htr_bij⟩ := tube4d_chart_transition_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      hz_src (mem_chart_source Euc4 _)
    have hev_eq : (e1 ∘ W.extMap) =ᶠ[𝓝 z] (e1 ∘ e0.symm) ∘ (e0 ∘ W.extMap) := by
      filter_upwards [W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds hz_src)] with w hw
      simp only [Function.comp_apply, e0.left_inv hw]
    have hd0 : DifferentiableAt ℝ (e0 ∘ W.extMap) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e0.open_source.mem_nhds hz_src)).comp _ W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [hev_eq.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) hd0]
    exact htr_bij.comp (hU_sub hz).2
  choose U_reg hUreg_open hUreg_mem hUreg_bij using hReg_pt
  let U_all : Set Euc4 := ⋃ p : StandardHandle, U_reg p
  have hUall_open : IsOpen U_all := isOpen_iUnion hUreg_open
  have hcont_h2e : Continuous handleToEuc4 :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hA_img_cpt : IsCompact (handleToEuc4 '' A) := hA_cpt.image hcont_h2e
  have hA_img_sub : handleToEuc4 '' A ⊆ U_all := by
    rintro _ ⟨p, -, rfl⟩; exact mem_iUnion.mpr ⟨p, hUreg_mem p⟩
  obtain ⟨r_reg, hr_reg0, hr_reg_sub⟩ := hA_img_cpt.exists_thickening_subset_open hUall_open hA_img_sub
  let R_Ψ : ℝ := min 1 (min (r_inj / 2) (r_reg / 2))
  have hR_pos : 0 < R_Ψ := lt_min zero_lt_one (lt_min (half_pos hr_inj0) (half_pos hr_reg0))
  let pre : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z)
  let preInv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, Φ.symm (euc4FstCLM z))
  have hpre_cd : ContDiff ℝ ∞ pre :=
    euc2ProdToEuc4CLM.contDiff.comp ((hΦ_cd.comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)
  have hpreInv_cd : ContDiff ℝ ∞ preInv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk (hΦ_inv.comp euc4FstCLM.contDiff))
  have hpre_left : Function.LeftInverse preInv pre := fun z => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2,
      Φ.symm (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = z
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, Φ.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hpre_bij (z : Euc4) : Function.Bijective (fderiv ℝ pre z) := by
    have hcomp : preInv ∘ pre = id := funext hpre_left
    have hfd : (fderiv ℝ preInv (pre z)).comp (fderiv ℝ pre z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hpreInv_cd.differentiable (by simp) _) (hpre_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ pre z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨R_Ψ, hR_pos, min_le_left _ _, ?_, W.contMDiff_extMap.comp hpre_cd.contMDiff, ?_, ?_⟩
  · exact (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
       (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const))
  · intro z hz
    have hΦK : Φ (euc4SndCLM z) ∈ K_strip :=
      hStrip_sub (euc4SndCLM z) ⟨hz.2.1.1.le, hz.2.1.2.le⟩ hz.2.2.le
    let p0 : StandardHandle :=
      (⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hK_sub hΦK)).le⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩)
    have hdist : dist (pre z) (handleToEuc4 p0) < r_reg := by
      rw [dist_eq_norm]
      have hsub : pre z - handleToEuc4 p0 = euc2ProdToEuc4 (0, euc4FstCLM z) := by
        ext i; fin_cases i <;> simp [pre, handleToEuc4, p0, euc2ProdToEuc4]
      rw [hsub]
      have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), euc4FstCLM z)‖ = ‖euc4FstCLM z‖ := by
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), euc4FstCLM z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), euc4FstCLM z)), norm_nonneg (euc4FstCLM z)]
      rw [hnm]
      exact lt_trans (hz.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hr_reg0)
    have hpre_Uall : pre z ∈ U_all :=
      hr_reg_sub (mem_thickening_iff.mpr ⟨handleToEuc4 p0, ⟨p0, ⟨hΦK, rfl⟩, rfl⟩, hdist⟩)
    rcases mem_iUnion.mp hpre_Uall with ⟨q, hq⟩
    have hW_bij := hUreg_bij q (pre z) hq
    have hW_diff : DifferentiableAt ℝ (chartAt Euc4 (W.extMap (pre z)) ∘ W.extMap) (pre z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (mem_chart_source Euc4 _ |> (chartAt Euc4 _).open_source.mem_nhds)).comp _
          W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (W.extMap (pre z)) ∘ W.extMap) ∘ pre) z)
    rw [fderiv_comp z hW_diff (hpre_cd.differentiable (by simp) z)]
    exact hW_bij.comp (hpre_bij z)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hΦ1 : Φ (euc4SndCLM z₁) ∈ K_strip :=
      hStrip_sub (euc4SndCLM z₁) ⟨hz₁.2.1.1.le, hz₁.2.1.2.le⟩ hz₁.2.2.le
    have hΦ2 : Φ (euc4SndCLM z₂) ∈ K_strip :=
      hStrip_sub (euc4SndCLM z₂) ⟨hz₂.2.1.1.le, hz₂.2.1.2.le⟩ hz₂.2.2.le
    let p₁ : StandardHandle :=
      (⟨Φ (euc4SndCLM z₁), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hK_sub hΦ1)).le⟩,
       ⟨euc4FstCLM z₁, mem_closedBall_zero_iff.mpr (hz₁.1.le.trans (min_le_left _ _))⟩)
    let p₂ : StandardHandle :=
      (⟨Φ (euc4SndCLM z₂), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hK_sub hΦ2)).le⟩,
       ⟨euc4FstCLM z₂, mem_closedBall_zero_iff.mpr (hz₂.1.le.trans (min_le_left _ _))⟩)
    have hmem_UV (z : Euc4) (hz : ‖euc4FstCLM z‖ < R_Ψ) (hΦK : Φ (euc4SndCLM z) ∈ K_strip) :
        ((⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hK_sub hΦK)).le⟩,
          ⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr (hz.le.trans (min_le_left _ _))⟩) : StandardHandle) ∈
          U_A ∩ V_A := by
      apply hr_inj_sub
      let p0 : StandardHandle :=
        (⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hK_sub hΦK)).le⟩,
         ⟨0, mem_closedBall_self zero_le_one⟩)
      refine mem_thickening_iff.mpr ⟨p0, ⟨hΦK, rfl⟩, ?_⟩
      change max (dist _ _) (dist _ _) < r_inj
      simp only [p0, dist_self, Subtype.dist_eq, dist_zero_right, max_eq_right (norm_nonneg _)]
      exact lt_trans (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hr_inj0)
    have hp1_mem : p₁ ∈ U_A := (hmem_UV z₁ hz₁.1 hΦ1).1
    have hp2_mem : p₂ ∈ V_A := (hmem_UV z₂ hz₂.1 hΦ2).2
    have hfeq : W.framing p₁ = W.framing p₂ := by
      rw [← W.extMap_eq p₁, ← W.extMap_eq p₂]; exact hEq
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      exact hUV (Set.mk_mem_prod hp1_mem hp2_mem) ⟨hne, hfeq⟩
    apply hpre_left.injective
    have h1 : Φ (euc4SndCLM z₁) = Φ (euc4SndCLM z₂) :=
      congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hp_eq
    have h2 : euc4FstCLM z₁ = euc4FstCLM z₂ :=
      congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hp_eq
    change euc2ProdToEuc4 (Φ (euc4SndCLM z₁), euc4FstCLM z₁) =
      euc2ProdToEuc4 (Φ (euc4SndCLM z₂), euc4FstCLM z₂)
    rw [h1, h2]

omit [SecondCountableTopology M] in
/-- **Transverse 2×2 Start/End Block Bijectivity**:
If `H : Euc4 → Euc4` is the Euclidean transition map between a smooth regular 4D chart `Ψ`
at `z₀ = (0, s₀)` and a smooth regular 4D map `G` at `0` (`Ψ (z₀ + H w) = G w` near `0`),
and the guide sheet `s ↦ Ψ (0, s)` is transverse to the sheet `u ↦ G (u, 0)` at `(s₀, 0)`,
then the top-left 2×2 block `euc4FstCLM ∘ fderiv ℝ H 0 ∘ ι₁ : Euc 2 →L[ℝ] Euc 2` is bijective! -/
theorem tube4d_transverse_fst_block_bij
    {Ψ G : Euc4 → M} {s₀ : Euc 2} {H : Euc4 → Euc4}
    (hΨ_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (euc2ProdToEuc4 (0, s₀)))
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, s₀))) ∘ Ψ)
      (euc2ProdToEuc4 (0, s₀))))
    (hG_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G 0)
    (hG_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G 0) ∘ G) 0))
    (hH_cd : ContDiffAt ℝ ∞ H 0) (hH0 : H 0 = 0)
    (hH_eq : ∀ᶠ w in 𝓝 (0 : Euc4), Ψ (euc2ProdToEuc4 (0, s₀) + H w) = G w)
    (htr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) s₀ 0) :
    let ι₁ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)) := by
  intro ι₁
  let z₀ : Euc4 := euc2ProdToEuc4 (0, s₀)
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  have hhit : Ψ z₀ = G 0 := by
    have h := hH_eq.self_of_nhds
    rwa [hH0, add_zero] at h
  let e := chartAt Euc4 (Ψ z₀)
  have hΨ_e_diff : DifferentiableAt ℝ (e ∘ Ψ) z₀ :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 _)).comp z₀ hΨ_cd)).differentiableAt (by simp)
  have hG_e_bij : Function.Bijective (fderiv ℝ (e ∘ G) 0) := by
    simpa only [e, hhit] using hG_bij
  have hι₁0 : ι₁ 0 = 0 := map_zero ι₁
  have htr_e := (isManifoldTransverseAt_iff_chart
    (hΨ_cd.comp s₀ ι₂.contDiff.contMDiff.contMDiffAt)
    ((hι₁0.symm ▸ hG_cd).comp 0 ι₁.contDiff.contMDiff.contMDiffAt)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
    (mem_chart_source Euc4 (Ψ z₀))
    (by change G (ι₁ 0) ∈ _; rw [hι₁0, ← hhit]; exact mem_chart_source Euc4 (Ψ z₀))).mp htr
      (by change e (Ψ z₀) = e (G (ι₁ 0)); rw [hι₁0, hhit])
  have hfd_s : fderiv ℝ (e ∘ fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) s₀ =
      (fderiv ℝ (e ∘ Ψ) z₀).comp ι₂ := by
    have hcomp := fderiv_comp (g := e ∘ Ψ) (f := ⇑ι₂) s₀ hΨ_e_diff ι₂.differentiableAt
    rw [ι₂.fderiv] at hcomp; exact hcomp
  have hfd_G : fderiv ℝ (e ∘ G) 0 = (fderiv ℝ (e ∘ Ψ) z₀).comp (fderiv ℝ H 0) := by
    have hev : (e ∘ G) =ᶠ[𝓝 (0 : Euc4)] fun w => (e ∘ Ψ) (z₀ + H w) :=
      hH_eq.mono fun w hw => by dsimp only [Function.comp_apply]; rw [hw]
    rw [hev.fderiv_eq]
    have hadd : HasFDerivAt (fun w : Euc4 => z₀ + H w) (fderiv ℝ H 0) 0 := by
      have h := (hasFDerivAt_const z₀ (0 : Euc4)).add (hH_cd.differentiableAt (by simp)).hasFDerivAt
      rwa [zero_add] at h
    have hΨ_at : DifferentiableAt ℝ (e ∘ Ψ) (z₀ + H 0) := by rw [hH0, add_zero]; exact hΨ_e_diff
    have hc := fderiv_comp (g := e ∘ Ψ) (f := fun w : Euc4 => z₀ + H w) 0 hΨ_at hadd.differentiableAt
    rw [hH0, add_zero, hadd.fderiv] at hc; exact hc
  have hfd_u : fderiv ℝ (e ∘ fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) 0 =
      (fderiv ℝ (e ∘ G) 0).comp ι₁ := by
    have hGd : DifferentiableAt ℝ (e ∘ G) 0 :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (hhit ▸ mem_chart_source Euc4 _)).comp 0 hG_cd)).differentiableAt (by simp)
    have hG_at : DifferentiableAt ℝ (e ∘ G) (ι₁ 0) := by rw [hι₁0]; exact hGd
    have hc := fderiv_comp (g := e ∘ G) (f := ⇑ι₁) 0 hG_at ι₁.differentiableAt
    rw [hι₁0, ι₁.fderiv] at hc; exact hc
  have hι₁_inj : Function.Injective ι₁ := fun x y hxy => by
    simpa [ι₁, euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hxy
  have hι₂_inj : Function.Injective ι₂ := fun x y hxy => by
    simpa [ι₂, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM hxy
  let S₁ := LinearMap.range (fderiv ℝ (e ∘ fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) s₀).toLinearMap
  let S₂ := LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) 0).toLinearMap
  have hS1_inj : Function.Injective (fderiv ℝ (e ∘ fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) s₀) := by
    rw [hfd_s]; exact hΨ_bij.1.comp hι₂_inj
  have hS2_inj : Function.Injective (fderiv ℝ (e ∘ fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) 0) := by
    rw [hfd_u]; exact hG_e_bij.1.comp hι₁_inj
  have hrk1 : Module.finrank ℝ S₁ = 2 := by
    rw [LinearMap.finrank_range_of_inj hS1_inj, finrank_euclideanSpace_fin]
  have hrk2 : Module.finrank ℝ S₂ = 2 := by
    rw [LinearMap.finrank_range_of_inj hS2_inj, finrank_euclideanSpace_fin]
  have hinf0 : S₁ ⊓ S₂ = ⊥ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have htop : S₁ ⊔ S₂ = ⊤ := htr_e
    rw [htop, finrank_top, finrank_euclideanSpace_fin, hrk1, hrk2] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hA_inj : Function.Injective (euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let hw : Euc4 := fderiv ℝ H 0 (ι₁ u)
    have hfst : (euc4ToEuc2Prod hw).1 = 0 := hu
    have hhw_eq : hw = ι₂ (euc4ToEuc2Prod hw).2 := by
      change hw = euc2ProdToEuc4 (0, (euc4ToEuc2Prod hw).2)
      rw [← hfst, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hmem1 : fderiv ℝ (e ∘ Ψ) z₀ hw ∈ S₁ := by
      refine ⟨(euc4ToEuc2Prod hw).2, ?_⟩
      change (fderiv ℝ (e ∘ fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) s₀) _ = _
      rw [hfd_s]; exact congrArg (fderiv ℝ (e ∘ Ψ) z₀) hhw_eq.symm
    have hmem2 : fderiv ℝ (e ∘ Ψ) z₀ hw ∈ S₂ := by
      refine ⟨u, ?_⟩
      change (fderiv ℝ (e ∘ fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) 0) u = _
      rw [hfd_u, hfd_G]; rfl
    have hzero : fderiv ℝ (e ∘ Ψ) z₀ hw = 0 := by
      have hm : fderiv ℝ (e ∘ Ψ) z₀ hw ∈ S₁ ⊓ S₂ := ⟨hmem1, hmem2⟩
      rwa [hinf0, Submodule.mem_bot] at hm
    have hGu : fderiv ℝ (e ∘ G) 0 (ι₁ u) = 0 := by rw [hfd_G]; exact hzero
    exact hι₁_inj ((hG_e_bij.1 (hGu.trans (map_zero _).symm)).trans hι₁0.symm)
  exact ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)).toLinearMap) rfl).mp hA_inj⟩

end StripChart4D

end Poincare4DModern.Core
