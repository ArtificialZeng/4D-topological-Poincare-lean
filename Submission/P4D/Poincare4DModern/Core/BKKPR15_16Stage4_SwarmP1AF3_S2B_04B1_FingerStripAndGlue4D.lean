import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A5_CollarHitAndTransv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04B1: 2D Multi-Ray Strips & Uniform Cap Strip Charts
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1_FingerStripAndGlue4D`)

Pure 2D/4D geometric strip primitives (independent of `Qv`/`S1`):
1. `s2bRayAff`, `s2b_exists_multi_ray_strips_2d`: ONE global `C^∞` diffeomorphism `H : Euc 2 ≃ₜ Euc 2`
   fixing `{‖u‖ ≥ r_1}` identically mapping `r_0 • θ_p i ↦ v i` and `z_src k ↦ z k`.
2. `s2b_exists_cap_uniform_strip_params`: uniform `(R_Ψ, ε_Ψ)` independent of `r_hit ∈ (r_1, 1)`
   so `Ψ(y, s) = C.disc.extMap (Φ s, y)` is `C^∞`, regular, and injective on `U_Ψ(r_hit)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/
set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: 2D Multi-Ray Strips Fixing `{‖u‖ ≥ r_1}` -/

section MultiRayStrips2D

/-- Explicit affine isometry `s ↦ (r_0 + s 0) • θ + s 1 • rot90 θ` along unit ray `θ`. -/
def s2bRayAffFun (r_0 : ℝ) (θ s : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![(r_0 + s 0) * θ 0 - s 1 * θ 1, (r_0 + s 0) * θ 1 + s 1 * θ 0]

/-- Explicit inverse of `s2bRayAffFun r_0 θ` when `‖θ‖ = 1`. -/
def s2bRayAffInv (r_0 : ℝ) (θ u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 * θ 0 + u 1 * θ 1 - r_0, -u 0 * θ 1 + u 1 * θ 0]

lemma contDiff_s2bRayAffFun (r_0 : ℝ) (θ : Euc 2) : ContDiff ℝ ∞ (s2bRayAffFun r_0 θ) := by
  have hEq : s2bRayAffFun r_0 θ = fun s => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i =>
      match i with
      | ⟨0, _⟩ => (r_0 + s 0) * θ 0 - s 1 * θ 1
      | ⟨1, _⟩ => (r_0 + s 0) * θ 1 + s 1 * θ 0) := by
    funext s; ext i; fin_cases i <;> rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul contDiff_const).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.mul contDiff_const)
  · exact ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.mul contDiff_const)

lemma contDiff_s2bRayAffInv (r_0 : ℝ) (θ : Euc 2) : ContDiff ℝ ∞ (s2bRayAffInv r_0 θ) := by
  have hEq : s2bRayAffInv r_0 θ = fun u => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i =>
      match i with
      | ⟨0, _⟩ => u 0 * θ 0 + u 1 * θ 1 - r_0
      | ⟨1, _⟩ => -(u 0) * θ 1 + u 1 * θ 0) := by
    funext u; ext i; fin_cases i <;> rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.mul contDiff_const)).sub contDiff_const
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.mul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.mul contDiff_const))

lemma s2bRayAff_leftInv {r_0 : ℝ} {θ : Euc 2} (hθ : ‖θ‖ = 1) (s : Euc 2) :
    s2bRayAffInv r_0 θ (s2bRayAffFun r_0 θ s) = s := by
  have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
    simpa [Real.norm_eq_abs] using this.symm
  ext i; fin_cases i
  · change ((r_0 + s 0) * θ 0 - s 1 * θ 1) * θ 0 + ((r_0 + s 0) * θ 1 + s 1 * θ 0) * θ 1 - r_0 = s 0
    linear_combination (r_0 + s 0) * h1
  · change -((r_0 + s 0) * θ 0 - s 1 * θ 1) * θ 1 + ((r_0 + s 0) * θ 1 + s 1 * θ 0) * θ 0 = s 1
    linear_combination s 1 * h1

lemma s2bRayAff_rightInv {r_0 : ℝ} {θ : Euc 2} (hθ : ‖θ‖ = 1) (u : Euc 2) :
    s2bRayAffFun r_0 θ (s2bRayAffInv r_0 θ u) = u := by
  have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
    simpa [Real.norm_eq_abs] using this.symm
  ext i; fin_cases i
  · change (r_0 + (u 0 * θ 0 + u 1 * θ 1 - r_0)) * θ 0 - (-u 0 * θ 1 + u 1 * θ 0) * θ 1 = u 0
    linear_combination u 0 * h1
  · change (r_0 + (u 0 * θ 0 + u 1 * θ 1 - r_0)) * θ 1 + (-u 0 * θ 1 + u 1 * θ 0) * θ 0 = u 1
    linear_combination u 1 * h1

/-- Homeomorphism packaging of `s2bRayAffFun r_0 θ` for unit `θ`. -/
def s2bRayAff (r_0 : ℝ) {θ : Euc 2} (hθ : ‖θ‖ = 1) : Euc 2 ≃ₜ Euc 2 where
  toFun := s2bRayAffFun r_0 θ
  invFun := s2bRayAffInv r_0 θ
  left_inv := s2bRayAff_leftInv hθ
  right_inv := s2bRayAff_rightInv hθ
  continuous_toFun := (contDiff_s2bRayAffFun r_0 θ).continuous
  continuous_invFun := (contDiff_s2bRayAffInv r_0 θ).continuous

lemma s2bRayAffFun_axis (r_0 : ℝ) (θ : Euc 2) (t : ℝ) :
    s2bRayAffFun r_0 θ (WithLp.toLp 2 ![t, 0]) = (r_0 + t) • θ := by
  ext i; fin_cases i <;> simp [s2bRayAffFun]

lemma s2bRayAffFun_norm_sq {r_0 : ℝ} {θ : Euc 2} (hθ : ‖θ‖ = 1) (s : Euc 2) :
    ‖s2bRayAffFun r_0 θ s‖ ^ 2 = (r_0 + s 0) ^ 2 + (s 1) ^ 2 := by
  have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
    simpa [Real.norm_eq_abs] using this.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [s2bRayAffFun, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [h1]

lemma s2bRayAffFun_dist_axis {r_0 : ℝ} {θ : Euc 2} (hθ : ‖θ‖ = 1) (s : Euc 2) (t : ℝ) :
    ‖s2bRayAffFun r_0 θ s - (r_0 + t) • θ‖ ^ 2 = (s 0 - t) ^ 2 + (s 1) ^ 2 := by
  have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
    simpa [Real.norm_eq_abs] using this.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s2bRayAffFun,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [h1]

lemma s2bRayAffFun_isometry_norm {r_0 : ℝ} {θ : Euc 2} (hθ : ‖θ‖ = 1) (s₁ s₂ : Euc 2) :
    ‖s2bRayAffFun r_0 θ s₁ - s2bRayAffFun r_0 θ s₂‖ = ‖s₁ - s₂‖ := by
  have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hsq : ‖s2bRayAffFun r_0 θ s₁ - s2bRayAffFun r_0 θ s₂‖ ^ 2 = ‖s₁ - s₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, s2bRayAffFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith only [h1]
  nlinarith only [hsq, norm_nonneg (s2bRayAffFun r_0 θ s₁ - s2bRayAffFun r_0 θ s₂), norm_nonneg (s₁ - s₂)]

lemma s2bRayAffInv_isometry_norm {r_0 : ℝ} {θ : Euc 2} (hθ : ‖θ‖ = 1) (u₁ u₂ : Euc 2) :
    ‖s2bRayAffInv r_0 θ u₁ - s2bRayAffInv r_0 θ u₂‖ = ‖u₁ - u₂‖ := by
  have h := s2bRayAffFun_isometry_norm (r_0 := r_0) hθ (s2bRayAffInv r_0 θ u₁) (s2bRayAffInv r_0 θ u₂)
  rw [s2bRayAff_rightInv hθ, s2bRayAff_rightInv hθ] at h
  exact h.symm

/-- **Multi-Ray 2D Strip Builder (`s2b_exists_multi_ray_strips_2d`)**:
Constructs ONE global `C^∞` diffeomorphism `H : Euc 2 ≃ₜ Euc 2` fixing `{‖u‖ ≥ r_1}` identically
and `ε_0 > 0` such that `Φ i := (s2bRayAff (r_lo/2) (θ_p i)).trans H` routes `v i` out along
the straight radial ray `θ_p i` with pairwise-disjoint `Z`-avoiding strips! -/
theorem s2b_exists_multi_ray_strips_2d
    {r_lo r_1 : ℝ} (hrlo0 : 1 / 2 ≤ r_lo) (hrlo1 : r_lo < r_1) (_hr1 : r_1 < 1)
    {m : ℕ} (v : Fin m → Euc 2) (hv_inj : Function.Injective v)
    (hv_ball : ∀ i, v i ∈ Metric.ball (0 : Euc 2) r_lo)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite)
    (hZ_ball : ∀ z ∈ Z, z ∈ Metric.ball (0 : Euc 2) r_lo)
    (hv_Z : ∀ i, v i ∉ Z)
    (τ_p : Fin m → ℝ) (hτ_inj : Function.Injective τ_p)
    (hτ_mem : ∀ i, τ_p i ∈ Set.Ioc (0 : ℝ) (1 / 64)) :
    let r_0 : ℝ := r_lo / 2
    let θ_p : Fin m → Euc 2 := fun i => rotAngle2D (τ_p i) torusAntiE0
    ∃ (H : Euc 2 ≃ₜ Euc 2) (ε_0 : ℝ),
      ContDiff ℝ ∞ H ∧
      ContDiff ℝ ∞ H.symm ∧
      (∀ u, r_1 ≤ ‖u‖ → H u = u ∧ H.symm u = u) ∧
      (∀ u, ‖u‖ < r_1 → ‖H u‖ < r_1) ∧
      (∀ i, H (r_0 • θ_p i) = v i) ∧
      0 < ε_0 ∧ ε_0 ≤ r_0 / 8 ∧
      (∀ i j, i ≠ j → ∀ s₁ s₂ : Euc 2,
        -ε_0 ≤ s₁ 0 → |s₁ 1| ≤ ε_0 → -ε_0 ≤ s₂ 0 → |s₂ 1| ≤ ε_0 →
        s2bRayAffFun r_0 (θ_p i) s₁ ≠ s2bRayAffFun r_0 (θ_p j) s₂) ∧
      (∀ i (s : Euc 2), -ε_0 ≤ s 0 → |s 1| ≤ ε_0 →
        H (s2bRayAffFun r_0 (θ_p i) s) ∉ Z) := by
  classical
  intro r_0 θ_p
  have hθ_n : ∀ i, ‖θ_p i‖ = 1 := fun i => by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hr0_pos : 0 < r_0 := by dsimp only [r_0]; linarith only [hrlo0]
  have hr1_pos : 0 < r_1 := by linarith only [hrlo0, hrlo1]
  have hr0_lt_r1 : r_0 < r_1 := by dsimp only [r_0]; linarith only [hrlo0, hrlo1]
  let nZ : ℕ := hZ_fin.toFinset.card
  let eZ : Fin nZ ≃ {z : Euc 2 // z ∈ Z} :=
    (hZ_fin.toFinset.equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hZ_fin)
  let z_tgt : Fin nZ → Euc 2 := fun k => (eZ k).1
  let z_src : Fin nZ → Euc 2 := fun k =>
    (r_0 / 2) • rotAngle2D (((k.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1))) torusBaseE0
  have hz_src_norm (k : Fin nZ) : ‖z_src k‖ = r_0 / 2 := by
    dsimp only [z_src]
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [hr0_pos]), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hz_src_inj : Function.Injective z_src := by
    intro k₁ k₂ hEq
    have hrot := smul_right_injective (Euc 2) (show (r_0 / 2 : ℝ) ≠ 0 by linarith only [hr0_pos]) hEq
    have hsin : Real.sin (((k₁.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1))) =
        Real.sin (((k₂.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1))) := by
      have h1 := congrArg (fun u : Euc 2 => u 1) hrot
      simpa [rotAngle2D, torusBaseE0] using h1
    have hbd (k : Fin nZ) : ((k.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hden : 0 < 8 * ((nZ : ℝ) + 1) := by positivity
      have hk_le : (k.1 : ℝ) + 1 ≤ (nZ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right k.2.le 1
      have hge0 : 0 ≤ ((k.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1)) := by positivity
      have hle1 : ((k.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]; linarith only [hk_le]
      exact ⟨by linarith only [hge0, Real.pi_pos], by linarith only [hle1, Real.two_le_pi]⟩
    have hang : ((k₁.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1)) = ((k₂.1 : ℝ) + 1) / (8 * ((nZ : ℝ) + 1)) :=
      Real.injOn_sin (hbd k₁) (hbd k₂) hsin
    have hden : (8 * ((nZ : ℝ) + 1)) ≠ 0 := by positivity
    have hnat : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by
      have := (div_left_inj' hden).mp hang; linarith only [this]
    exact Fin.ext (Nat.cast_injective hnat)
  have hθ_inj : Function.Injective θ_p := by
    intro i j hEq
    have hsin : Real.sin (τ_p i) = Real.sin (τ_p j) := by
      have h1 := congrArg (fun u : Euc 2 => u 1) hEq
      simp only [θ_p, rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith only [h1]
    have hbd (k : Fin m) : τ_p k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [(hτ_mem k).1, Real.pi_pos], by linarith only [(hτ_mem k).2, Real.two_le_pi]⟩
    exact hτ_inj (Real.injOn_sin (hbd i) (hbd j) hsin)
  let N : ℕ := m + nZ
  let p_src : Fin N → Euc 2 := fun idx =>
    if h : idx.1 < m then r_0 • θ_p ⟨idx.1, h⟩ else z_src ⟨idx.1 - m, by omega⟩
  let q_tgt : Fin N → Euc 2 := fun idx =>
    if h : idx.1 < m then v ⟨idx.1, h⟩ else z_tgt ⟨idx.1 - m, by omega⟩
  have hp_inj : Function.Injective p_src := by
    intro a b hEq; dsimp only [p_src] at hEq
    split_ifs at hEq with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val (hθ_inj (smul_right_injective (Euc 2) hr0_pos.ne' hEq)))
    · exfalso; have hn := congrArg norm hEq
      rw [norm_smul, Real.norm_of_nonneg hr0_pos.le, hθ_n, mul_one, hz_src_norm] at hn
      linarith only [hn, hr0_pos]
    · exfalso; have hn := congrArg norm hEq
      rw [hz_src_norm, norm_smul, Real.norm_of_nonneg hr0_pos.le, hθ_n, mul_one] at hn
      linarith only [hn, hr0_pos]
    · have hval : a.1 - m = b.1 - m := congrArg Fin.val (hz_src_inj hEq); exact Fin.ext (by omega)
  have hq_inj : Function.Injective q_tgt := by
    intro a b hEq; dsimp only [q_tgt] at hEq
    split_ifs at hEq with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val (hv_inj hEq))
    · exfalso; exact hv_Z ⟨a.1, ha⟩ (hEq ▸ (eZ ⟨b.1 - m, by omega⟩).2)
    · exfalso; exact hv_Z ⟨b.1, hb⟩ (hEq.symm ▸ (eZ ⟨a.1 - m, by omega⟩).2)
    · have hval : a.1 - m = b.1 - m := congrArg Fin.val (eZ.injective (Subtype.ext hEq)); exact Fin.ext (by omega)
  have hp_ball : ∀ idx : Fin N, p_src idx ∈ Metric.ball (0 : Euc 2) r_1 := fun idx => by
    rw [mem_ball_zero_iff]; dsimp only [p_src]
    split_ifs with h
    · rw [norm_smul, Real.norm_of_nonneg hr0_pos.le, hθ_n, mul_one]; exact hr0_lt_r1
    · rw [hz_src_norm]; linarith only [hr0_pos, hr0_lt_r1]
  have hq_ball : ∀ idx : Fin N, q_tgt idx ∈ Metric.ball (0 : Euc 2) r_1 := fun idx => by
    dsimp only [q_tgt]
    split_ifs with h
    · exact Metric.ball_subset_ball hrlo1.le (hv_ball _)
    · exact Metric.ball_subset_ball hrlo1.le (hZ_ball _ (eZ _).2)
  obtain ⟨H, hH_cd, hHinv_cd, hH_pq, _, hH_out⟩ :=
    exists_euc2_diffeo_moving_finite_points hr1_pos Set.finite_empty p_src q_tgt hp_inj hq_inj
      hp_ball hq_ball (fun _ h => h) (fun _ h => h)
  have hgap_ex : ∃ gap : ℝ, 0 < gap ∧ ∀ i j : Fin m, i ≠ j → gap ≤ |τ_p i - τ_p j| := by
    let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
    by_cases hne : pairs.Nonempty
    · refine ⟨(pairs.image fun p => |τ_p p.1 - τ_p p.2|).min' (hne.image _), ?_, ?_⟩
      · rw [Finset.lt_min'_iff]; intro _ hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp).2 (hτ_inj h))
      · intro i j hij
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
    · refine ⟨1 / 64, by norm_num, fun i j hij => (hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩).elim⟩
  obtain ⟨gap, hgap0, hgap⟩ := hgap_ex
  let ε_0 : ℝ := min (r_0 / 8) (r_0 * gap / 8)
  have hε0_pos : 0 < ε_0 := lt_min (by positivity) (by positivity)
  have hε0_le_r08 : ε_0 ≤ r_0 / 8 := min_le_left _ _
  have hε0_le_gap : ε_0 ≤ r_0 * gap / 8 := min_le_right _ _
  have hH_out' : ∀ u, r_1 ≤ ‖u‖ → H u = u ∧ H.symm u = u := fun u hu =>
    hH_out u (by rw [mem_ball_zero_iff]; linarith only [hu])
  refine ⟨H, ε_0, hH_cd, hHinv_cd, hH_out', ?_, ?_, hε0_pos, hε0_le_r08, ?_, ?_⟩
  · intro u hu; by_contra hge; push Not at hge
    have hfix := (hH_out' (H u) hge).2; rw [H.symm_apply_apply] at hfix
    rw [hfix] at hu; linarith only [hu, hge]
  · intro i; have h := hH_pq ⟨i.1, Nat.lt_add_right nZ i.2⟩
    simpa only [p_src, q_tgt, i.2, ↓reduceDIte] using h
  · intro i j hij s₁ s₂ hs10 hs11 hs20 hs21 hEq
    set t₁ := r_0 + s₁ 0; set t₂ := r_0 + s₂ 0
    have ht1_ge : (7 / 8 : ℝ) * r_0 ≤ t₁ := by dsimp only [t₁]; linarith only [hs10, hε0_le_r08]
    have ht2_ge : (7 / 8 : ℝ) * r_0 ≤ t₂ := by dsimp only [t₂]; linarith only [hs20, hε0_le_r08]
    have hu_n1 : ‖s2bRayAffFun r_0 (θ_p i) s₁‖ ^ 2 = t₁ ^ 2 + s₁ 1 ^ 2 := s2bRayAffFun_norm_sq (hθ_n i) s₁
    have hu_n2 : ‖s2bRayAffFun r_0 (θ_p j) s₂‖ ^ 2 = t₂ ^ 2 + s₂ 1 ^ 2 := s2bRayAffFun_norm_sq (hθ_n j) s₂
    have ht_diff : |t₁ - t₂| ≤ ε_0 / 4 := by
      have hsq : t₁ ^ 2 + s₁ 1 ^ 2 = t₂ ^ 2 + s₂ 1 ^ 2 := by rw [← hu_n1, ← hu_n2, hEq]
      have hs1_sq : s₁ 1 ^ 2 ≤ ε_0 ^ 2 := by rw [← sq_abs]; nlinarith only [hs11, abs_nonneg (s₁ 1), hε0_pos]
      have hs2_sq : s₂ 1 ^ 2 ≤ ε_0 ^ 2 := by rw [← sq_abs]; nlinarith only [hs21, abs_nonneg (s₂ 1), hε0_pos]
      have hdiff_sq : |t₁ - t₂| * (t₁ + t₂) ≤ ε_0 ^ 2 := by
        have h1' : |t₁ ^ 2 - t₂ ^ 2| ≤ ε_0 ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith only [hsq, hs1_sq, hs2_sq, sq_nonneg (s₁ 1), sq_nonneg (s₂ 1)]
        have h2' : t₁ ^ 2 - t₂ ^ 2 = (t₁ - t₂) * (t₁ + t₂) := by ring
        rw [h2', abs_mul, abs_of_pos (show 0 < t₁ + t₂ by linarith only [ht1_ge, ht2_ge, hr0_pos])] at h1'; exact h1'
      have hsum_ge : r_0 ≤ t₁ + t₂ := by linarith only [ht1_ge, ht2_ge, hr0_pos]
      nlinarith only [hdiff_sq, hsum_ge, hε0_le_r08, hε0_pos, hr0_pos, abs_nonneg (t₁ - t₂)]
    have hθ_sep : (1 / 2 : ℝ) * gap ≤ ‖θ_p i - θ_p j‖ := by
      have hsin_eq : ‖θ_p i - θ_p j‖ ^ 2 = 2 - 2 * Real.cos (τ_p i - τ_p j) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, θ_p, rotAngle2D_torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        rw [Real.cos_sub]; nlinarith only [Real.cos_sq_add_sin_sq (τ_p i), Real.cos_sq_add_sin_sq (τ_p j)]
      have hhalf : 2 - 2 * Real.cos (τ_p i - τ_p j) = 4 * Real.sin ((τ_p i - τ_p j) / 2) ^ 2 := by
        have h := Real.cos_two_mul ((τ_p i - τ_p j) / 2)
        have h2 : 2 * ((τ_p i - τ_p j) / 2) = τ_p i - τ_p j := by ring
        rw [h2] at h; nlinarith only [h, Real.cos_sq_add_sin_sq ((τ_p i - τ_p j) / 2)]
      have hα_abs : |(τ_p i - τ_p j) / 2| ≤ 1 / 64 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdiff : |τ_p i - τ_p j| ≤ 1 / 32 :=
          abs_le.mpr ⟨by linarith only [(hτ_mem i).1, (hτ_mem j).2], by linarith only [(hτ_mem i).2, (hτ_mem j).1]⟩
        linarith only [hdiff]
      have hsin_lb : (1 / 2 : ℝ) * |(τ_p i - τ_p j) / 2| ≤ |Real.sin ((τ_p i - τ_p j) / 2)| := by
        set x := (τ_p i - τ_p j) / 2
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hx_pos_case : ∀ y : ℝ, 0 < y → y ≤ 1 / 64 → (1 / 2 : ℝ) * y ≤ Real.sin y := fun y hy0 hy1 => by
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hy0
              Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
            rw [Real.sin_zero, sub_zero, sub_zero] at hslope
            have hcos_ξ : (1 / 2 : ℝ) ≤ Real.cos ξ := by
              nlinarith only [Real.one_sub_sq_div_two_le_cos (x := ξ), hξ.1, hξ.2, hy1]
            have hmul := congrArg (· * y) hslope; rw [div_mul_cancel₀ _ hy0.ne'] at hmul
            nlinarith only [hmul, hcos_ξ, hy0]
          rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · rw [abs_of_neg hlt, ← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
              ⟨by linarith only [hlt], by linarith only [(abs_le.mp hα_abs).1, Real.two_le_pi]⟩)]
            exact hx_pos_case (-x) (by linarith only [hlt]) (by linarith only [(abs_le.mp hα_abs).1])
          · rw [abs_of_pos hgt, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
              ⟨hgt.le, by linarith only [(abs_le.mp hα_abs).2, Real.two_le_pi]⟩)]
            exact hx_pos_case x hgt (by linarith only [(abs_le.mp hα_abs).2])
      have h4 : (1 / 2 : ℝ) * |τ_p i - τ_p j| ≤ ‖θ_p i - θ_p j‖ := by
        have hsq1 : ((1 / 2 : ℝ) * |τ_p i - τ_p j|) ^ 2 ≤ 4 * Real.sin ((τ_p i - τ_p j) / 2) ^ 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_lb; rw [← sq_abs (Real.sin _)]
          nlinarith only [hsin_lb, abs_nonneg (τ_p i - τ_p j), abs_nonneg (Real.sin ((τ_p i - τ_p j) / 2))]
        nlinarith only [hsq1, hsin_eq, hhalf, norm_nonneg (θ_p i - θ_p j), abs_nonneg (τ_p i - τ_p j)]
      linarith only [h4, hgap i j hij]
    have h1 : ‖s2bRayAffFun r_0 (θ_p i) s₁ - t₁ • θ_p i‖ ≤ ε_0 := by
      have hsq := s2bRayAffFun_dist_axis (r_0 := r_0) (hθ_n i) s₁ (s₁ 0)
      rw [sub_self, zero_pow two_ne_zero, zero_add] at hsq
      have hs1_sq : s₁ 1 ^ 2 ≤ ε_0 ^ 2 := by rw [← sq_abs]; nlinarith only [hs11, abs_nonneg (s₁ 1), hε0_pos]
      nlinarith only [hsq, hs1_sq, norm_nonneg (s2bRayAffFun r_0 (θ_p i) s₁ - t₁ • θ_p i), hε0_pos]
    have h2 : ‖s2bRayAffFun r_0 (θ_p j) s₂ - t₂ • θ_p j‖ ≤ ε_0 := by
      have hsq := s2bRayAffFun_dist_axis (r_0 := r_0) (hθ_n j) s₂ (s₂ 0)
      rw [sub_self, zero_pow two_ne_zero, zero_add] at hsq
      have hs2_sq : s₂ 1 ^ 2 ≤ ε_0 ^ 2 := by rw [← sq_abs]; nlinarith only [hs21, abs_nonneg (s₂ 1), hε0_pos]
      nlinarith only [hsq, hs2_sq, norm_nonneg (s2bRayAffFun r_0 (θ_p j) s₂ - t₂ • θ_p j), hε0_pos]
    have htd : ‖t₁ • θ_p i - t₂ • θ_p j‖ ≤ 2 * ε_0 := by
      have hsplit : t₁ • θ_p i - t₂ • θ_p j =
          (s2bRayAffFun r_0 (θ_p j) s₂ - t₂ • θ_p j) - (s2bRayAffFun r_0 (θ_p i) s₁ - t₁ • θ_p i) := by
        rw [hEq]; abel
      rw [hsplit]; exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
    have hmain : t₁ * ‖θ_p i - θ_p j‖ ≤ ‖t₁ • θ_p i - t₂ • θ_p j‖ + |t₁ - t₂| := by
      have hsplit : t₁ • (θ_p i - θ_p j) = (t₁ • θ_p i - t₂ • θ_p j) + (t₂ - t₁) • θ_p j := by
        rw [smul_sub, sub_smul]; abel
      have hn := congrArg norm hsplit
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [ht1_ge, hr0_pos])] at hn
      have htri := norm_add_le (t₁ • θ_p i - t₂ • θ_p j) ((t₂ - t₁) • θ_p j)
      rw [norm_smul, Real.norm_eq_abs, hθ_n j, mul_one, abs_sub_comm] at htri
      linarith only [hn, htri]
    have hprod_lb : (7 / 16 : ℝ) * r_0 * gap ≤ t₁ * ‖θ_p i - θ_p j‖ := by
      have h1' := mul_le_mul ht1_ge hθ_sep (by positivity) (by linarith only [ht1_ge, hr0_pos])
      linarith only [h1']
    nlinarith only [hprod_lb, hmain, htd, ht_diff, hε0_le_gap, hr0_pos, hgap0]
  · intro i s hs0 _ hmemZ
    let k : Fin nZ := eZ.symm ⟨H (s2bRayAffFun r_0 (θ_p i) s), hmemZ⟩
    have hzk : z_tgt k = H (s2bRayAffFun r_0 (θ_p i) s) :=
      congrArg Subtype.val (eZ.apply_symm_apply ⟨_, hmemZ⟩)
    have hH_zk : H (z_src k) = z_tgt k := by
      have h := hH_pq ⟨m + k.1, Nat.add_lt_add_left k.2 m⟩
      have hnot : ¬ (m + k.1 < m) := by omega
      have hsub : m + k.1 - m = k.1 := Nat.add_sub_cancel_left m k.1
      simpa only [p_src, q_tgt, hnot, ↓reduceDIte, hsub] using h
    have hpt_eq : s2bRayAffFun r_0 (θ_p i) s = z_src k := H.injective (hzk.symm.trans hH_zk.symm)
    have hsq := s2bRayAffFun_norm_sq (r_0 := r_0) (hθ_n i) s
    rw [hpt_eq, hz_src_norm] at hsq
    nlinarith only [hsq, hs0, hε0_le_r08, hr0_pos, sq_nonneg (s 1)]

end MultiRayStrips2D

/-! ## Section 2: Uniform Regular Injective Cap-Strip Parameters (Independent of `r_hit`!) -/

section UniformCapStripChart4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Uniform Cap-Core Open Injection Neighborhood (`s2b_exists_cap_uniform_strip_params`)**:
Given a `SmoothCap4D b`, `H : Euc 2 ≃ₜ Euc 2` fixing `{‖u‖ ≥ r_1}`, ray `θ_p` (`‖θ_p‖ = 1`),
and `ε_0 > 0` such that `C.disc.core` is injective on the compact set
`K_all := {u ∈ ClosedD2 | u ∈ H '' (s2bRayAffFun r_0 θ_p '' ([-ε_0, 1 - r_0] × [-ε_0, ε_0])) ∨ r_1 ≤ ‖u‖}`,
produces **uniform** `(R_Ψ, ε_Ψ)` independent of `r_hit ∈ (r_1, 1)` such that for EVERY `r_hit ∈ (r_1, 1)`,
`Ψ(y, s) := C.disc.extMap (Φ s, y)` is `C^∞`, everywhere regular, and globally injective on
`U_Ψ(r_hit) := {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Ioo (-ε_Ψ) ((r_hit - r_0) + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ}`! -/
theorem s2b_exists_cap_uniform_strip_params
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b)
    {r_0 r_1 ε_0 : ℝ} (hr0 : 0 < r_0) (_hr0_r1 : r_0 < r_1) (hr1 : r_1 < 1) (hε0 : 0 < ε_0)
    (hε0_le : ε_0 ≤ r_0 / 8)
    {θ_p : Euc 2} (hθn : ‖θ_p‖ = 1)
    (H : Euc 2 ≃ₜ Euc 2) (hH_cd : ContDiff ℝ ∞ H) (hHinv_cd : ContDiff ℝ ∞ H.symm)
    (hH_out : ∀ u, r_1 ≤ ‖u‖ → H u = u ∧ H.symm u = u)
    (hH_lt : ∀ u, ‖u‖ < r_1 → ‖H u‖ < r_1)
    (hCore_inj : ∀ x y : ClosedD2,
      (x.1 ∈ H '' (s2bRayAffFun r_0 θ_p '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε_0) (1 - r_0) ∧ |s 1| ≤ ε_0}) ∨ r_1 ≤ ‖x.1‖) →
      (y.1 ∈ H '' (s2bRayAffFun r_0 θ_p '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε_0) (1 - r_0) ∧ |s 1| ≤ ε_0}) ∨ r_1 ≤ ‖y.1‖) →
      C.disc.core x = C.disc.core y → x = y) :
    let Φ : Euc 2 ≃ₜ Euc 2 := (s2bRayAff r_0 hθn).trans H
    let Ψ : Euc4 → M := fun z => C.disc.extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))
    ∃ (R_Ψ ε_Ψ : ℝ), 0 < R_Ψ ∧ R_Ψ ≤ 1 ∧ 0 < ε_Ψ ∧ ε_Ψ ≤ ε_0 ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ ∧
      ∀ {r_hit : ℝ}, r_1 < r_hit → r_hit < 1 →
        let L : ℝ := r_hit - r_0
        let U_Ψ : Set Euc4 :=
          {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-ε_Ψ) (L + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ}
        IsOpen U_Ψ ∧
        (∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z)) ∧
        Set.InjOn Ψ U_Ψ := by
  intro Φ Ψ
  have hΦ_cd : ContDiff ℝ ∞ Φ := hH_cd.comp (contDiff_s2bRayAffFun r_0 θ_p)
  have hΦinv_cd : ContDiff ℝ ∞ Φ.symm := (contDiff_s2bRayAffInv r_0 θ_p).comp hHinv_cd
  let Box0 : Set (Euc 2) := {s : Euc 2 | s 0 ∈ Set.Icc (-ε_0) (1 - r_0) ∧ |s 1| ≤ ε_0}
  have hBox0_cpt : IsCompact Box0 := by
    have hcl : IsClosed Box0 :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    refine (isCompact_closedBall (0 : Euc 2) (1 + r_0 + 2 * ε_0)).of_isClosed_subset hcl fun s hs => ?_
    rw [mem_closedBall_zero_iff]
    have h0 : |s 0| ≤ 1 + r_0 + ε_0 := abs_le.mpr ⟨by linarith only [hs.1.1, hr0, hε0], by linarith only [hs.1.2, hr0, hε0]⟩
    have hsq : ‖s‖ ^ 2 = s 0 ^ 2 + s 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0s : s 0 ^ 2 ≤ (1 + r_0 + ε_0) ^ 2 := by rw [← sq_abs]; nlinarith only [h0, abs_nonneg (s 0), hr0, hε0]
    have h1s : s 1 ^ 2 ≤ ε_0 ^ 2 := by rw [← sq_abs]; nlinarith only [hs.2, abs_nonneg (s 1), hε0]
    nlinarith only [hsq, h0s, h1s, norm_nonneg s, hr0, hε0]
  let K_all : Set (Euc 2) :=
    (Metric.closedBall (0 : Euc 2) 1) ∩ (Φ '' Box0 ∪ {u : Euc 2 | r_1 ≤ ‖u‖})
  have hKall_cpt : IsCompact K_all :=
    (isCompact_closedBall (0 : Euc 2) 1).inter_right
      ((hBox0_cpt.image hΦ_cd.continuous).isClosed.union (isClosed_le continuous_const continuous_norm))
  let A : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' K_all
  have hA_cpt : IsCompact A :=
    hKall_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hA_Ubij : A ⊆ U_bij := by
    rintro _ ⟨u, hu, rfl⟩
    exact hUbij_sub ⟨(⟨u, hu.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
  have hA_inj : Set.InjOn C.disc.extMap A := by
    have hΦ_im : Φ '' Box0 = H '' (s2bRayAffFun r_0 θ_p '' Box0) :=
      Set.image_comp H (s2bRayAffFun r_0 θ_p) Box0
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
    let x₁ : ClosedD2 := ⟨u₁, hu₁.1⟩
    let x₂ : ClosedD2 := ⟨u₂, hu₂.1⟩
    have hcEq : C.disc.core x₁ = C.disc.core x₂ := by
      change C.disc.framing (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
        C.disc.framing (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← C.disc.extMap_eq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C.disc.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)]; exact hEq
    have hx := hCore_inj x₁ x₂
      (by simpa only [mem_union, mem_ofPred_eq, hΦ_im] using hu₁.2)
      (by simpa only [mem_union, mem_ofPred_eq, hΦ_im] using hu₂.2) hcEq
    have huEq : u₁ = u₂ := congrArg Subtype.val hx
    rw [huEq]
  obtain ⟨r_inj, hrinj0, hrinj_sub, hC_inj_th⟩ := r2b_injOn_open_nhds_of_compact hUbij_open hA_cpt
    hA_Ubij C.disc.contMDiff_extMap.contMDiffOn hUbij hA_inj
  let R_Ψ : ℝ := min 1 (r_inj / 8)
  let ε_Ψ : ℝ := min ε_0 (r_inj / 8)
  have hRΨ0 : 0 < R_Ψ := lt_min zero_lt_one (by positivity)
  have hεΨ0 : 0 < ε_Ψ := lt_min hε0 (by positivity)
  let pre : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z)
  let preInv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, Φ.symm (euc4FstCLM z))
  have hpre_cd : ContDiff ℝ ∞ pre :=
    euc2ProdToEuc4CLM.contDiff.comp ((hΦ_cd.comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)
  have hpreInv_cd : ContDiff ℝ ∞ preInv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk (hΦinv_cd.comp euc4FstCLM.contDiff))
  have hpre_left : Function.LeftInverse preInv pre := fun z => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, Φ.symm (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = z
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, Φ.symm_apply_apply]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hpre_bij (z : Euc4) : Function.Bijective (fderiv ℝ pre z) := by
    have hfd : (fderiv ℝ preInv (pre z)).comp (fderiv ℝ pre z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hpreInv_cd.differentiable (by simp) _) (hpre_cd.differentiable (by simp) _),
        show preInv ∘ pre = id from funext hpre_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ pre z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨R_Ψ, ε_Ψ, hRΨ0, min_le_left _ _, hεΨ0, min_le_left _ _,
    C.disc.contMDiff_extMap.comp hpre_cd.contMDiff, fun {r_hit} hr1_hit hrhit1 => ?_⟩
  intro L U_Ψ
  -- Show `pre '' U_Ψ ⊆ Metric.thickening r_inj A`!
  have hpre_in_th : ∀ z ∈ U_Ψ, pre z ∈ Metric.thickening r_inj A := fun z hz => by
    set s := euc4SndCLM z
    set u := Φ s
    have hεΨ_le0 : ε_Ψ ≤ ε_0 := min_le_left _ _
    have hεΨ_r : ε_Ψ ≤ r_inj / 8 := min_le_right _ _
    have hRΨ_r : R_Ψ ≤ r_inj / 8 := min_le_right _ _
    have hs0_lo : -ε_0 ≤ s 0 := by linarith only [hz.2.1.1, hεΨ_le0]
    have hs1_le : |s 1| ≤ ε_0 := hz.2.2.le.trans hεΨ_le0
    -- Case split on `‖u‖ ≤ 1` vs `1 < ‖u‖`
    by_cases hu1 : ‖u‖ ≤ 1
    · -- `u ∈ K_all` directly (either `s 0 ≤ 1 - r_0` so `u ∈ Φ '' Box0`, or `s 0 > 1 - r_0` so `‖u‖ ≥ r_1`)!
      have hu_K : u ∈ K_all := by
        refine ⟨mem_closedBall_zero_iff.mpr hu1, ?_⟩
        by_cases hs_hi : s 0 ≤ 1 - r_0
        · exact Or.inl ⟨s, ⟨⟨hs0_lo, hs_hi⟩, hs1_le⟩, rfl⟩
        · push Not at hs_hi
          right
          have hnorm_sq := s2bRayAffFun_norm_sq (r_0 := r_0) hθn s
          have hgt1 : 1 < ‖s2bRayAffFun r_0 θ_p s‖ := by
            nlinarith only [hnorm_sq, hs_hi, sq_nonneg (s 1), norm_nonneg (s2bRayAffFun r_0 θ_p s)]
          have hfix := (hH_out (s2bRayAffFun r_0 θ_p s) (hr1.le.trans hgt1.le)).1
          change r_1 ≤ ‖H (s2bRayAffFun r_0 θ_p s)‖; rw [hfix]; linarith only [hr1, hgt1]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨u, hu_K, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : pre z - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, euc4FstCLM z) := by
        ext i; fin_cases i <;> simp [pre, u, s, euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), euc4FstCLM z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), euc4FstCLM z)‖ = ‖euc4FstCLM z‖ := by
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), euc4FstCLM z)), norm_nonneg (euc4FstCLM z)]
      rw [hnm]; linarith only [hz.1, hRΨ_r, hrinj0]
    · -- `1 < ‖u‖`: then `‖s2bRayAffFun r_0 θ_p s‖ ≥ r_1` so `u = s2bRayAffFun r_0 θ_p s` and `‖u‖ < 1 + 2 ε_Ψ`!
      push Not at hu1
      have hraw_ge : r_1 ≤ ‖s2bRayAffFun r_0 θ_p s‖ := by
        by_contra hlt; push Not at hlt
        have h1 := hH_lt (s2bRayAffFun r_0 θ_p s) hlt
        change ‖u‖ < r_1 at h1; linarith only [h1, hu1, hr1]
      have hu_raw : u = s2bRayAffFun r_0 θ_p s := (hH_out _ hraw_ge).1
      have hu_lt : ‖u‖ < 1 + 2 * ε_Ψ := by
        have hsq := s2bRayAffFun_norm_sq (r_0 := r_0) hθn s
        rw [← hu_raw] at hsq
        have hs0_hi : r_0 + s 0 < 1 + ε_Ψ := by
          have : s 0 < L + ε_Ψ := hz.2.1.2; dsimp only [L] at this; linarith only [this, hrhit1]
        have hs0_pos : 0 < r_0 + s 0 := by linarith only [hs0_lo, hε0_le, hr0]
        have hs1_lt : |s 1| < ε_Ψ := hz.2.2
        have h1 : (r_0 + s 0) ^ 2 < (1 + ε_Ψ) ^ 2 := by nlinarith only [hs0_hi, hs0_pos, hεΨ0]
        have h2 : s 1 ^ 2 < ε_Ψ ^ 2 := by rw [← sq_abs]; nlinarith only [hs1_lt, abs_nonneg (s 1), hεΨ0]
        nlinarith only [hsq, h1, h2, norm_nonneg u, hεΨ0]
      let u0 : Euc 2 := ‖u‖⁻¹ • u
      have hu0_n : ‖u0‖ = 1 := by
        dsimp only [u0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hu1])),
          inv_mul_cancel₀ (by linarith only [hu1])]
      have hu0_K : u0 ∈ K_all :=
        ⟨mem_closedBall_zero_iff.mpr hu0_n.le, Or.inr (show r_1 ≤ ‖u0‖ by rw [hu0_n]; exact hr1.le)⟩
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u0, 0), ⟨u0, hu0_K, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : pre z - euc2ProdToEuc4 (u0, 0) = euc2ProdToEuc4 (u - u0, euc4FstCLM z) := by
        ext i; fin_cases i <;> simp [pre, u, s, euc2ProdToEuc4]
      rw [hsub]
      have hdu : ‖u - u0‖ = ‖u‖ - 1 := by
        have heq : u - u0 = (1 - ‖u‖⁻¹) • u := by dsimp only [u0]; rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hu1])]
      have hsq : ‖euc2ProdToEuc4 (u - u0, euc4FstCLM z)‖ ^ 2 = ‖u - u0‖ ^ 2 + ‖euc4FstCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      have hle_sum : ‖euc2ProdToEuc4 (u - u0, euc4FstCLM z)‖ ≤ ‖u - u0‖ + ‖euc4FstCLM z‖ := by
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u - u0, euc4FstCLM z)), norm_nonneg (u - u0), norm_nonneg (euc4FstCLM z)]
      linarith only [hle_sum, hdu, hu_lt, hz.1, hεΨ_r, hRΨ_r, hrinj0]
  refine ⟨?_, ?_, ?_⟩
  · exact (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
       (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const))
  · intro z hz
    have hW_bij := hUbij (pre z) (hrinj_sub (hpre_in_th z hz))
    have hW_diff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (pre z)) ∘ C.disc.extMap) (pre z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (pre z)) ∘ C.disc.extMap) ∘ pre) z)
    rw [fderiv_comp z hW_diff (hpre_cd.differentiable (by simp) z)]
    exact hW_bij.comp (hpre_bij z)
  · intro z₁ hz₁ z₂ hz₂ hEq
    exact hpre_left.injective (hC_inj_th (hpre_in_th z₁ hz₁) (hpre_in_th z₂ hz₂) hEq)

end UniformCapStripChart4D
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s2b_exists_multi_ray_strips_2d
#print axioms Poincare4DModern.Core.s2b_exists_cap_uniform_strip_params
