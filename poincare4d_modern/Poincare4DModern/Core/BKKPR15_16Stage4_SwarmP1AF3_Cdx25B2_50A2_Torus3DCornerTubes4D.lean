import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D

/-! Smooth 90° corner meridian-tube annulus primitives (`-r → -α`, `-α → +r`, `+r → -α`)
in `s31cMerTubeChart4D false` coordinates, built from `s31c_quarter_turn_2d` with a `2 * δ_w`
exit tail guaranteeing strict single-coordinate separation at BOTH endpoints. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Pre-extracted quarter-turn geometry `(M_q, α₁, r₁)` from `s31c_quarter_turn_2d 0 0 0 hLq`,
with exit tail `2 * δ_w` providing strict single-coordinate separation at both ends! -/
structure Cdx25B2QuarterTurnData (L_q : ℝ) where
  M_q : ℝ
  α₁ : ℝ
  r₁ : ℝ
  hMq : 0 < M_q
  hα1_pos : 0 < α₁
  hα1_le : α₁ ≤ L_q
  hr1_nonneg : 0 ≤ r₁
  hr1_le : r₁ ≤ L_q
  build : ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ 1 / (4 * M_q) →
    ∃ F : Euc 2 → Euc 2,
      ContDiff ℝ ∞ F ∧
      (∀ p : Euc 2, |p 1| ≤ 3 / 2 → Bijective (fderiv ℝ F p)) ∧
      InjOn F {p : Euc 2 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ |p 1| ≤ 1} ∧
      (∀ u : ℝ, F (WithLp.toLp 2 ![1, u]) = WithLp.toLp 2 ![0, δ_w * u]) ∧
      (∀ u : ℝ, F (WithLp.toLp 2 ![3 / 2, u]) = WithLp.toLp 2 ![α₁ - δ_w * u, r₁ + 2 * δ_w]) ∧
      (∀ t u : ℝ, 1 ≤ t → t ≤ 3 / 2 → |u| ≤ 1 →
        0 ≤ (F (WithLp.toLp 2 ![t, u])) 0 ∧ (F (WithLp.toLp 2 ![t, u])) 0 ≤ L_q + δ_w ∧
        -δ_w ≤ (F (WithLp.toLp 2 ![t, u])) 1 ∧ (F (WithLp.toLp 2 ![t, u])) 1 ≤ r₁ + 2 * δ_w ∧
        (1 < t → 0 < (F (WithLp.toLp 2 ![t, u])) 0) ∧
        (t < 3 / 2 → (F (WithLp.toLp 2 ![t, u])) 1 < r₁ + 2 * δ_w))

theorem cdx25B2_exists_quarterTurnData {L_q : ℝ} (hLq : 0 < L_q) :
    Nonempty (Cdx25B2QuarterTurnData L_q) := by
  obtain ⟨M_q, hMq, hθ_cd, hα_cd, hr_cd, _, hθ_bd, hα_d, hr_d, hle0, hgeL, hα_bd, hr_bd, hTube⟩ :=
    s31c_quarter_turn_2d 0 0 0 hLq
  have hα1_pos : 0 < (0 + ∫ s in (0 : ℝ)..L_q, Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) := by
    have h0 := (hTube (δ_w := 1 / (4 * M_q)) (by positivity) le_rfl).2.2.2 L_q 0 hLq (by simp)
    simpa using h0
  refine ⟨{
    M_q := M_q
    α₁ := 0 + ∫ s in (0 : ℝ)..L_q, Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))
    r₁ := 0 + ∫ s in (0 : ℝ)..L_q, Real.sin ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))
    hMq := hMq
    hα1_pos := hα1_pos
    hα1_le := by simpa using hα_bd.2
    hr1_nonneg := by simpa using hr_bd.1
    hr1_le := by simpa using hr_bd.2
    build := fun {δ_w} hδw hδw_le => by
      obtain ⟨hFq_cd, hFq_bij, hFq_inj, hFq_gt⟩ := hTube hδw hδw_le
      let S : ℝ := L_q + 2 * δ_w
      have hS0 : 0 < S := by dsimp [S]; linarith
      let reparam : Euc 2 → Euc 2 := fun p => WithLp.toLp 2 ![2 * S * (p 0 - 1), p 1]
      have hrep_cd : ContDiff ℝ ∞ reparam := by
        have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        have hEq : reparam = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i : Fin 2 => match i with | ⟨0, _⟩ => 2 * S * (p 0 - 1) | ⟨1, _⟩ => p 1) := by
          funext p; ext i; fin_cases i <;> rfl
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiff_const.mul (hp0.sub contDiff_const)
        · exact hp1
      have hrep_bij : ∀ p : Euc 2, Bijective (fderiv ℝ reparam p) := fun p => by
        refine ⟨?_, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp ?_⟩
        all_goals
          refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
          have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
            (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
          have hγ : HasDerivAt (fun t : ℝ => reparam (p + t • v)) 0 0 := by
            have h1 : HasFDerivAt reparam (fderiv ℝ reparam p) (p + (0 : ℝ) • v) := by
              simpa using (hrep_cd.differentiable (by simp) p).hasFDerivAt
            have h2 : HasDerivAt (fun t : ℝ => reparam (p + t • v)) ((fderiv ℝ reparam p) v) 0 :=
              h1.comp_hasDerivAt 0 hline
            rwa [show (fderiv ℝ reparam p) v = 0 from hv] at h2
          have hv0 : v 0 = 0 := by
            have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
              (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
            have ha : HasDerivAt (fun t : ℝ => 2 * S * ((p 0 + t * v 0) - 1)) ((2 * S) * v 0) 0 :=
              (h0d.sub_const 1).const_mul (2 * S)
            have hb : HasDerivAt (fun t : ℝ => 2 * S * ((p 0 + t * v 0) - 1)) 0 0 :=
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
                (Eventually.of_forall fun _ => by simp [reparam])
            exact (mul_eq_zero.mp (ha.unique hb)).resolve_left (by linarith)
          have hv1 : v 1 = 0 := by
            have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
              (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
            have hb : HasDerivAt (fun t : ℝ => p 1 + t * v 1) 0 0 :=
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
                (Eventually.of_forall fun _ => by simp [reparam])
            exact h1d.unique hb
          ext i; fin_cases i <;> assumption
      let F_q : Euc 2 → Euc 2 := fun p =>
        WithLp.toLp 2 ![(0 + ∫ s in (0 : ℝ)..p 0, Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) -
            δ_w * p 1 * Real.sin ((Real.pi / 2) * Real.smoothTransition ((p 0 - 0) / L_q)),
          (0 + ∫ s in (0 : ℝ)..p 0, Real.sin ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) +
            δ_w * p 1 * Real.cos ((Real.pi / 2) * Real.smoothTransition ((p 0 - 0) / L_q))]
      refine ⟨F_q ∘ reparam, hFq_cd.comp hrep_cd, fun p hp => ?_, fun p hp q hq hEq => ?_, ?_, ?_, ?_⟩
      · rw [fderiv_comp p (hFq_cd.differentiable (by simp) _) (hrep_cd.differentiable (by simp) _)]
        exact (hFq_bij (reparam p) (by simpa [reparam] using hp)).comp (hrep_bij p)
      · have hrEq := hFq_inj (by simpa [reparam] using hp.2.2) (by simpa [reparam] using hq.2.2) hEq
        have h0 : 2 * S * (p 0 - 1) = 2 * S * (q 0 - 1) := by
          simpa [reparam] using congrArg (fun x : Euc 2 => x 0) hrEq
        have h1 : p 1 = q 1 := by
          simpa [reparam] using congrArg (fun x : Euc 2 => x 1) hrEq
        have hp0 : p 0 = q 0 := by nlinarith
        ext i; fin_cases i <;> assumption
      · intro u
        have h0 := hle0 0 le_rfl
        dsimp only at h0
        have hsub0 : (0 : ℝ) - 0 = 0 := sub_self 0
        rw [hsub0] at h0
        simp only [Function.comp_apply, reparam, F_q, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_self, mul_zero]
        rw [h0.1, Real.sin_zero, Real.cos_zero, mul_zero, sub_zero, mul_one]
        ext i; fin_cases i
        · simp [intervalIntegral.integral_same]
        · simp [intervalIntegral.integral_same]
      · intro u
        have hL := hgeL S (by dsimp [S]; linarith)
        dsimp only at hL
        simp only [zero_add] at hL
        have h2S : 2 * S * ((3 / 2 : ℝ) - 1) = S := by ring
        simp only [Function.comp_apply, reparam, F_q, Matrix.cons_val_zero, Matrix.cons_val_one, h2S]
        rw [hL.1, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero]
        ext i; fin_cases i
        · change (0 + ∫ s in (0 : ℝ)..S, Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) - δ_w * u =
            (0 + ∫ s in (0 : ℝ)..L_q, Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) - δ_w * u
          rw [zero_add, zero_add, hL.2.1]
        · change (0 + ∫ s in (0 : ℝ)..S, Real.sin ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) =
            (0 + ∫ s in (0 : ℝ)..L_q, Real.sin ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))) + 2 * δ_w
          rw [zero_add, zero_add, hL.2.2]; dsimp [S]; ring
      · intro t u ht1 ht2 hu
        let s := 2 * S * (t - 1)
        have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
        have hsS : s ≤ S := by dsimp [s]; nlinarith
        have hα_mono : Monotone (fun x => (0 : ℝ) + ∫ τ in (0 : ℝ)..x, Real.cos ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q))) :=
          monotone_of_deriv_nonneg (hα_cd.differentiable (by simp)) fun x => by
            rw [(hα_d x).deriv]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_bd x).1, Real.pi_pos], (hθ_bd x).2⟩
        have hr_mono : Monotone (fun x => (0 : ℝ) + ∫ τ in (0 : ℝ)..x, Real.sin ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q))) :=
          monotone_of_deriv_nonneg (hr_cd.differentiable (by simp)) fun x => by
            rw [(hr_d x).deriv]; exact Real.sin_nonneg_of_mem_Icc ⟨(hθ_bd x).1, by linarith [(hθ_bd x).2, Real.pi_pos]⟩
        have hF0 : (F_q (reparam (WithLp.toLp 2 ![t, u]))) 0 =
            (0 + ∫ τ in (0 : ℝ)..s, Real.cos ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q))) -
              δ_w * u * Real.sin ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q)) := by
          simp [F_q, reparam, s]
        have hF1 : (F_q (reparam (WithLp.toLp 2 ![t, u]))) 1 =
            (0 + ∫ τ in (0 : ℝ)..s, Real.sin ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q))) +
              δ_w * u * Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q)) := by
          simp [F_q, reparam, s]
        have hα_s_le : (0 : ℝ) + ∫ τ in (0 : ℝ)..s, Real.cos ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q)) ≤ L_q := by
          by_cases h : s ≤ L_q
          · exact (hα_mono h).trans (by simpa using hα_bd.2)
          · have hL := hgeL s (by linarith); dsimp only at hL
            rw [hL.2.1]; simpa using hα_bd.2
        have hsin_le : |δ_w * u * Real.sin ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))| ≤ δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw]
          exact (mul_le_of_le_one_right (mul_nonneg hδw.le (abs_nonneg u)) (Real.abs_sin_le_one _)).trans
            (mul_le_of_le_one_right hδw.le hu)
        have hcos_le : |δ_w * u * Real.cos ((Real.pi / 2) * Real.smoothTransition ((s - 0) / L_q))| ≤ δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw]
          exact (mul_le_of_le_one_right (mul_nonneg hδw.le (abs_nonneg u)) (Real.abs_cos_le_one _)).trans
            (mul_le_of_le_one_right hδw.le hu)
        have hr_nonneg : 0 ≤ (0 : ℝ) + ∫ τ in (0 : ℝ)..s, Real.sin ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q)) := by
          have h0 : (0 : ℝ) + ∫ τ in (0 : ℝ)..0, Real.sin ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q)) = 0 := by
            simp
          simpa [h0] using hr_mono hs0
        have hx_nonneg : 0 ≤ (F_q (reparam (WithLp.toLp 2 ![t, u]))) 0 := by
          by_cases ht_eq : t = 1
          · subst ht_eq; have h0 := hle0 0 le_rfl; dsimp only at h0
            rw [sub_self] at h0
            rw [hF0]; dsimp [s]; simp only [sub_self, mul_zero]; rw [h0.1, h0.2.1]; simp
          · exact (hFq_gt s u (by dsimp [s]; nlinarith [lt_of_le_of_ne ht1 (Ne.symm ht_eq)]) hu).le.trans_eq hF0.symm
        have hy_lt : s < S → (F_q (reparam (WithLp.toLp 2 ![t, u]))) 1 <
            (0 + ∫ τ in (0 : ℝ)..L_q, Real.sin ((Real.pi / 2) * Real.smoothTransition ((τ - 0) / L_q))) + 2 * δ_w := fun hs_lt => by
          rw [hF1]
          by_cases h : s ≤ L_q
          · linarith [hr_mono h, (abs_le.mp hcos_le).2]
          · have hL := hgeL s (by linarith); dsimp only at hL; simp only [zero_add] at hL
            rw [hL.1, Real.cos_pi_div_two, mul_zero, add_zero, hL.2.2]
            dsimp [S] at hs_lt; linarith
        refine ⟨hx_nonneg, ?_, ?_, ?_, fun hlt => ?_, fun hlt => hy_lt (by dsimp [s]; nlinarith)⟩
        · dsimp only [Function.comp_apply]; rw [hF0]; linarith [(abs_le.mp hsin_le).1]
        · dsimp only [Function.comp_apply]; rw [hF1]; linarith [(abs_le.mp hcos_le).1]
        · dsimp only [Function.comp_apply]
          by_cases hs_eq : s = S
          · rw [hF1, hs_eq]
            have hL := hgeL S (by dsimp [S]; linarith); dsimp only at hL; simp only [zero_add] at hL
            rw [hL.1, Real.cos_pi_div_two, mul_zero, add_zero, hL.2.2]; dsimp [S]; linarith
          · exact (hy_lt (lt_of_le_of_ne hsS hs_eq)).le
        · dsimp only [Function.comp_apply]; rw [hF0]; exact hFq_gt s u (by dsimp [s]; nlinarith) hu }⟩

/-- The three 90° corner orientations needed along the Stage-1 torus leg. -/
inductive Cdx25B2CornerKind
  | downToLeft
  | leftToUp
  | upToLeft

/-- **Primitive 3**: Smooth 90° corner tube in `s31cMerTubeChart4D false` coordinates
(covering `-r → -α`, `-α → +r`, and `+r → -α`) with exact normal matching and strict
single-coordinate separation at both ends. -/
theorem cdx25B2_corner_tube4D
    (kind : Cdx25B2CornerKind) {L_q : ℝ} (Q : Cdx25B2QuarterTurnData L_q)
    {α_start ψ₀ r_start δ_w sgn_u : ℝ}
    (hδw : 0 < δ_w) (hδw_le : δ_w ≤ 1 / (4 * Q.M_q)) (hsgn : |sgn_u| = 1)
    (hψ_bd : |ψ₀| + δ_w < 1 / 2)
    (hα_lo : -(1 / 2 : ℝ) < α_start - (L_q + 2 * δ_w))
    (hα_hi : α_start + δ_w < Real.pi)
    (hr_lo : 1 / 2 < r_start - (L_q + δ_w))
    (hr_hi : r_start + (L_q + 2 * δ_w) < 2) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![
            match kind with
            | .downToLeft => α_start - sgn_u * δ_w * q.1.2.1 1
            | .leftToUp => α_start
            | .upToLeft => α_start + sgn_u * δ_w * q.1.2.1 1,
            ψ₀ + δ_w * q.1.2.1 0],
           (match kind with
            | .downToLeft => r_start
            | .leftToUp => r_start + sgn_u * δ_w * q.1.2.1 1
            | .upToLeft => r_start) • q.1.1.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![
            match kind with
            | .downToLeft => α_start - (Q.r₁ + 2 * δ_w)
            | .leftToUp => α_start - Q.α₁ + sgn_u * δ_w * q.1.2.1 1
            | .upToLeft => α_start - (Q.r₁ + 2 * δ_w),
            ψ₀ + δ_w * q.1.2.1 0],
           (match kind with
            | .downToLeft => r_start - Q.α₁ + sgn_u * δ_w * q.1.2.1 1
            | .leftToUp => r_start + (Q.r₁ + 2 * δ_w)
            | .upToLeft => r_start + Q.α₁ + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        |ψ - ψ₀| ≤ δ_w ∧
        (match kind with
         | .downToLeft =>
             α_start - (Q.r₁ + 2 * δ_w) ≤ α ∧ α ≤ α_start + δ_w ∧
             r_start - (L_q + δ_w) ≤ ‖v‖ ∧ ‖v‖ ≤ r_start ∧
             (z ∈ cdx25B_openAnnulus → α_start - (Q.r₁ + 2 * δ_w) < α)
         | .leftToUp =>
             α_start - (L_q + δ_w) ≤ α ∧ α ≤ α_start ∧
             r_start - δ_w ≤ ‖v‖ ∧ ‖v‖ ≤ r_start + (Q.r₁ + 2 * δ_w) ∧
             (z ∈ cdx25B_openAnnulus → ‖v‖ < r_start + (Q.r₁ + 2 * δ_w))
         | .upToLeft =>
             α_start - (Q.r₁ + 2 * δ_w) ≤ α ∧ α ≤ α_start + δ_w ∧
             r_start ≤ ‖v‖ ∧ ‖v‖ ≤ r_start + (L_q + δ_w) ∧
             (z ∈ cdx25B_openAnnulus → α_start - (Q.r₁ + 2 * δ_w) < α)) ∧
        A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
  obtain ⟨F, hF_cd, hF_bij, hF_inj, hF1, hF32, hFbd⟩ := Q.build hδw hδw_le
  let sgn_in : ℝ := match kind with | .upToLeft => -sgn_u | _ => sgn_u
  have hsgn_in : |sgn_in| = 1 := by cases kind <;> simp [sgn_in, abs_neg, hsgn]
  have hsgn_ne : sgn_in ≠ 0 := fun h => by rw [h, abs_zero] at hsgn_in; norm_num at hsgn_in
  let to2 : Euc 3 → Euc 2 := fun p => WithLp.toLp 2 ![p 0, sgn_in * p 2]
  let G : Euc 3 → Euc 3 := fun p =>
    let q := F (to2 p)
    match kind with
    | .downToLeft => WithLp.toLp 2 ![α_start - q 1, ψ₀ + δ_w * p 1, r_start - q 0]
    | .leftToUp   => WithLp.toLp 2 ![α_start - q 0, ψ₀ + δ_w * p 1, r_start + q 1]
    | .upToLeft   => WithLp.toLp 2 ![α_start - q 1, ψ₀ + δ_w * p 1, r_start + q 0]
  let U_3 : Set (Euc 3) := {p : Euc 3 | |p 2| < 3 / 2 ∧
    -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hto2_cd : ContDiff ℝ ∞ to2 := by
    have hEq : to2 = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => p 0 | ⟨1, _⟩ => sgn_in * p 2) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hp0
    · exact contDiff_const.mul hp2
  have hFq_cd : ContDiff ℝ ∞ (F ∘ to2) := hF_cd.comp hto2_cd
  have hq0_cd : ContDiff ℝ ∞ (fun p : Euc 3 => (F (to2 p)) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hFq_cd
  have hq1_cd : ContDiff ℝ ∞ (fun p : Euc 3 => (F (to2 p)) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hFq_cd
  have hG_cd : ContDiff ℝ ∞ G := by
    cases kind <;> dsimp only [G]
    · exact cdx25B2_euc3_mk_contDiff (contDiff_const.sub hq1_cd) (contDiff_const.add (contDiff_const.mul hp1)) (contDiff_const.sub hq0_cd)
    · exact cdx25B2_euc3_mk_contDiff (contDiff_const.sub hq0_cd) (contDiff_const.add (contDiff_const.mul hp1)) (contDiff_const.add hq1_cd)
    · exact cdx25B2_euc3_mk_contDiff (contDiff_const.sub hq1_cd) (contDiff_const.add (contDiff_const.mul hp1)) (contDiff_const.add hq0_cd)
  have hU3_open : IsOpen U_3 := by
    have hg0 : Continuous (fun p => (G p) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cd.continuous
    have hg1 : Continuous (fun p => (G p) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cd.continuous
    have hg2 : Continuous (fun p => (G p) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cd.continuous
    exact (isOpen_lt hp2.continuous.abs continuous_const).inter
      ((isOpen_lt continuous_const hg0).inter
        ((isOpen_lt hg0 continuous_const).inter
          ((isOpen_lt hg1.abs continuous_const).inter
            ((isOpen_lt continuous_const hg2).inter (isOpen_lt hg2 continuous_const)))))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    rintro p ⟨h0a, h0b, h12⟩
    have h1 : |p 1| ≤ 1 := by nlinarith [sq_abs (p 1), sq_nonneg (p 2), abs_nonneg (p 1)]
    have h2 : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2)]
    have hsu : |sgn_in * p 2| ≤ 1 := by rw [abs_mul, hsgn_in, one_mul]; exact h2
    obtain ⟨hx0, hx1, hy0, hy1, _, _⟩ := hFbd (p 0) (sgn_in * p 2) h0a h0b hsu
    have hψabs : |ψ₀ + δ_w * p 1| < 1 / 2 := by
      have ht := abs_add_le ψ₀ (δ_w * p 1)
      rw [abs_mul, abs_of_pos hδw] at ht
      linarith [mul_le_of_le_one_right hδw.le h1]
    have hq_eq : to2 p = WithLp.toLp 2 ![p 0, sgn_in * p 2] := rfl
    have hLq_pos : 0 < L_q := lt_of_lt_of_le Q.hα1_pos Q.hα1_le
    cases kind <;> simp only [U_3, G, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact ⟨by linarith, by linarith [Q.hr1_le], by linarith, hψabs, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, hψabs, by linarith, by linarith [Q.hr1_le]⟩
    · exact ⟨by linarith, by linarith [Q.hr1_le], by linarith, hψabs, by linarith, by linarith⟩
  have hG_bij : ∀ p ∈ U_3, Bijective (fderiv ℝ G p) := fun p hp => by
    refine cdx25B2_euc3_bij_of_inj ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
    have hγ : HasDerivAt (fun t : ℝ => G (p + t • v)) 0 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
        simpa using (hG_cd.differentiable (by simp) p).hasFDerivAt
      have h2 := h1.comp_hasDerivAt 0 hline; rwa [hv] at h2
    have hv1 : v 1 = 0 := by
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => ψ₀ + δ_w * (p 1 + t * v 1)) (δ_w * v 1) 0 :=
        (h1d.const_mul δ_w).const_add ψ₀
      have hb : HasDerivAt (fun t : ℝ => ψ₀ + δ_w * (p 1 + t * v 1)) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by cases kind <;> simp [G])
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left hδw.ne'
    let v2 : Euc 2 := WithLp.toLp 2 ![v 0, sgn_in * v 2]
    have hto2_line : HasDerivAt (fun t : ℝ => to2 (p + t • v)) v2 0 := by
      have hEq : (fun t : ℝ => to2 (p + t • v)) = fun t => to2 p + t • v2 := by
        funext t; ext i; fin_cases i <;> simp [to2, v2, mul_add, mul_left_comm]
      rw [hEq]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const v2).const_add (to2 p)).congr_deriv (one_smul ℝ v2)
    have hF_d : HasDerivAt (fun t : ℝ => F (to2 (p + t • v))) ((fderiv ℝ F (to2 p)) v2) 0 := by
      have h1 : HasFDerivAt F (fderiv ℝ F (to2 p)) (to2 (p + (0 : ℝ) • v)) := by
        simpa using (hF_cd.differentiable (by simp) (to2 p)).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hto2_line
    have hG0 : HasDerivAt (fun t : ℝ => (G (p + t • v)) 0) 0 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hG2 : HasDerivAt (fun t : ℝ => (G (p + t • v)) 2) 0 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hFd0 : HasDerivAt (fun t : ℝ => (F (to2 (p + t • v))) 0) ((fderiv ℝ F (to2 p) v2) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hF_d
    have hFd1 : HasDerivAt (fun t : ℝ => (F (to2 (p + t • v))) 1) ((fderiv ℝ F (to2 p) v2) 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hF_d
    have hFv0 : (fderiv ℝ F (to2 p) v2) = 0 := by
      cases kind
      · have h0 : -((fderiv ℝ F (to2 p) v2) 1) = 0 := (hFd1.const_sub α_start).unique
          (hG0.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G]))
        have h2 : -((fderiv ℝ F (to2 p) v2) 0) = 0 := (hFd0.const_sub r_start).unique
          (hG2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G]))
        ext i; fin_cases i
        · exact show (fderiv ℝ F (to2 p) v2) 0 = 0 by linarith
        · exact show (fderiv ℝ F (to2 p) v2) 1 = 0 by linarith
      · have h0 : -((fderiv ℝ F (to2 p) v2) 0) = 0 := (hFd0.const_sub α_start).unique
          (hG0.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G]))
        have h2 : (fderiv ℝ F (to2 p) v2) 1 = 0 := (hFd1.const_add r_start).unique
          (hG2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G]))
        ext i; fin_cases i
        · exact show (fderiv ℝ F (to2 p) v2) 0 = 0 by linarith
        · exact show (fderiv ℝ F (to2 p) v2) 1 = 0 by linarith
      · have h0 : -((fderiv ℝ F (to2 p) v2) 1) = 0 := (hFd1.const_sub α_start).unique
          (hG0.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G]))
        have h2 : (fderiv ℝ F (to2 p) v2) 0 = 0 := (hFd0.const_add r_start).unique
          (hG2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G]))
        ext i; fin_cases i
        · exact show (fderiv ℝ F (to2 p) v2) 0 = 0 by linarith
        · exact show (fderiv ℝ F (to2 p) v2) 1 = 0 by linarith
    have hto2_1 : |(to2 p) 1| ≤ 3 / 2 := by
      change |sgn_in * p 2| ≤ 3 / 2; rw [abs_mul, hsgn_in, one_mul]; exact hp.1.le
    have hv2_zero : v2 = 0 := (injective_iff_map_eq_zero _).mp (hF_bij (to2 p) hto2_1).1 v2 hFv0
    have hv0 : v 0 = 0 := by simpa [v2] using congrArg (fun x : Euc 2 => x 0) hv2_zero
    have hv2' : v 2 = 0 := mul_left_cancel₀ hsgn_ne (by simpa [v2] using congrArg (fun x : Euc 2 => x 1) hv2_zero)
    ext i; fin_cases i <;> assumption
  have hG_inj : InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hp q hq hEq
    have h0 : (G p) 0 = (G q) 0 := congrArg (fun x : Euc 3 => x 0) hEq
    have h1 : (G p) 1 = (G q) 1 := congrArg (fun x : Euc 3 => x 1) hEq
    have h2 : (G p) 2 = (G q) 2 := congrArg (fun x : Euc 3 => x 2) hEq
    have hp1_eq : p 1 = q 1 := by
      cases kind <;> (simp only [G, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; exact mul_left_cancel₀ hδw.ne' (by linarith))
    have hF_eq : F (to2 p) = F (to2 q) := by
      cases kind
      · change α_start - (F (to2 p)) 1 = α_start - (F (to2 q)) 1 at h0
        change r_start - (F (to2 p)) 0 = r_start - (F (to2 q)) 0 at h2
        ext i; fin_cases i
        · exact show (F (to2 p)) 0 = (F (to2 q)) 0 by linarith
        · exact show (F (to2 p)) 1 = (F (to2 q)) 1 by linarith
      · change α_start - (F (to2 p)) 0 = α_start - (F (to2 q)) 0 at h0
        change r_start + (F (to2 p)) 1 = r_start + (F (to2 q)) 1 at h2
        ext i; fin_cases i
        · exact show (F (to2 p)) 0 = (F (to2 q)) 0 by linarith
        · exact show (F (to2 p)) 1 = (F (to2 q)) 1 by linarith
      · change α_start - (F (to2 p)) 1 = α_start - (F (to2 q)) 1 at h0
        change r_start + (F (to2 p)) 0 = r_start + (F (to2 q)) 0 at h2
        ext i; fin_cases i
        · exact show (F (to2 p)) 0 = (F (to2 q)) 0 by linarith
        · exact show (F (to2 p)) 1 = (F (to2 q)) 1 by linarith
    have hp2_le : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2), hp.2.2]
    have hq2_le : |q 2| ≤ 1 := by nlinarith [sq_abs (q 2), sq_nonneg (q 1), abs_nonneg (q 2), hq.2.2]
    have hto2_eq := hF_inj
      ⟨hp.1, hp.2.1, by change |sgn_in * p 2| ≤ 1; rw [abs_mul, hsgn_in, one_mul]; exact hp2_le⟩
      ⟨hq.1, hq.2.1, by change |sgn_in * q 2| ≤ 1; rw [abs_mul, hsgn_in, one_mul]; exact hq2_le⟩
      hF_eq
    have hp0_eq : p 0 = q 0 := by simpa [to2] using congrArg (fun x : Euc 2 => x 0) hto2_eq
    have hp2_eq : p 2 = q 2 := mul_left_cancel₀ hsgn_ne (by simpa [to2] using congrArg (fun x : Euc 2 => x 1) hto2_eq)
    ext i; fin_cases i <;> assumption
  obtain ⟨A, hAF⟩ := cdx25B2_lift_3D_to_regularAnnulus 0 hU3_open hU3_sub hG_cd.contDiffOn
    hG_bij hG_inj (fun _ hp => hp.2) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 q.1)).2 = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    simp only [h1, h2, hnq, inv_one, one_smul, s31cCircleIso_zero]
    have hF1' : F (to2 (WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1])) =
        WithLp.toLp 2 ![0, δ_w * (sgn_in * q.1.2.1 1)] := by
      simpa [to2] using hF1 (sgn_in * q.1.2.1 1)
    cases kind <;> simp only [G, hF1', sgn_in, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
        (Prod.ext (by ext i; fin_cases i <;> (simp; try ring)) (congrArg (· • q.1.1.1) (by ring)))
    · exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
        (Prod.ext (by ext i; fin_cases i <;> simp) (congrArg (· • q.1.1.1) (by ring)))
    · exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
        (Prod.ext (by ext i; fin_cases i <;> (simp; try ring)) (congrArg (· • q.1.1.1) (by ring)))
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1 = (3 / 2 : ℝ) • q.1.1.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 = q.1.2.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hun : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by rw [smul_smul]; norm_num
    simp only [h1, h2, hnq, hun, s31cCircleIso_zero]
    have hF32' : F (to2 (WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1])) =
        WithLp.toLp 2 ![Q.α₁ - δ_w * (sgn_in * q.1.2.1 1), Q.r₁ + 2 * δ_w] := by
      simpa [to2] using hF32 (sgn_in * q.1.2.1 1)
    cases kind <;> simp only [G, hF32', sgn_in, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
        (Prod.ext (by ext i; fin_cases i <;> simp) (congrArg (· • q.1.1.1) (by ring)))
    · exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
        (Prod.ext (by ext i; fin_cases i <;> (simp; try ring)) rfl)
    · exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
        (Prod.ext (by ext i; fin_cases i <;> simp) (congrArg (· • q.1.1.1) (by ring)))
  · intro z hz
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let p : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hsu : |sgn_in * w 1| ≤ 1 := by rw [abs_mul, hsgn_in, one_mul]; exact hw1
    obtain ⟨hx0, hx1, hy0, hy1, hxgt, hylt⟩ := hFbd ‖u‖ (sgn_in * w 1) hz.1 hz.2.1 hsu
    have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])), inv_mul_cancel₀ (by linarith [hz.1])]
    let v := (G p) 2 • (‖u‖⁻¹ • u)
    have hLq_pos : 0 < L_q := lt_of_lt_of_le Q.hα1_pos Q.hα1_le
    have hG2_pos : 0 < (G p) 2 := by
      cases kind <;> simp only [G, to2, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith
    have hvn : ‖v‖ = (G p) 2 := by
      rw [norm_smul, Real.norm_of_nonneg hG2_pos.le, hθ, mul_one]
    have hψ_d : |(G p) 1 - ψ₀| ≤ δ_w := by
      cases kind <;> (simp only [G, p, Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left, abs_mul, abs_of_pos hδw]; exact mul_le_of_le_one_right hδw.le hw0)
    refine ⟨(G p) 0, (G p) 1, v, hψ_d, ?_, ?_⟩
    · cases kind <;> simp only [hvn, G, to2, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact ⟨by linarith, by linarith, by linarith, by linarith, fun ho => by linarith [hylt ho.2.1]⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith, fun ho => by linarith [hylt ho.2.1]⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith, fun ho => by linarith [hylt ho.2.1]⟩
    · rw [hAF]; simp only [s31cCircleIso_zero, v, p, u, w]

#print axioms cdx25B2_exists_quarterTurnData
#print axioms cdx25B2_corner_tube4D

end Poincare4DModern.Core
