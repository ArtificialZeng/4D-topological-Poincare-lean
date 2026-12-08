import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A1_TorusArcAndSlide4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07A2: Vertical Morph & Curved Cap
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A2_TorusVertCapAndSep4D`)

Provides:
1. `sub25ChildAGlue_torusVertMorph4D`: vertical `+r` riser interpolating `α` and `ψ` to a sine-warped exit profile (`T4, T8`).
2. `sub25ChildAGlue_torusCurvedCap4D`: vertical `+r` curved cap reaching `r_end(w₁) = 1 + ε_s - (1+d) ε_t0 cos((σ/8) w₁)` (`T9`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Vertical Morph (`T4, T8`) and Curved Cap (`T9`) -/

section VertAndCap

/-- Vertical `+r` riser interpolating `α` from linear to sine-warped and `ψ` from `δ` to `c_ψ`
(`T4` with `c_lin = δ, c_a = 0, c_s = 0, c_ψ = δ`, and `T8` with `c_lin = 0, c_a = ε_t1*(1+d), c_s = σ/8, c_ψ = σ/8`). -/
theorem sub25ChildAGlue_torusVertMorph4D
    (s_star lam_c α₀ ψ₀ r₀ r₁ σ_a δ c_lin c_a c_s c_ψ : ℝ)
    (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c ≤ 1)
    (hr_lt : r₀ < r₁) (hσa : σ_a = 1 ∨ σ_a = -1)
    (hδ0 : 0 < δ) (hcψ0 : 0 < c_ψ)
    (hc_nonneg : 0 ≤ c_lin ∧ 0 ≤ c_a ∧ 0 ≤ c_s ∧ c_s ≤ 1 / 4 ∧ 0 < c_lin + c_a * c_s)
    (hBox : ∀ (t w₁ w₂ : ℝ), 1 ≤ t → t ≤ 3 / 2 → w₁ ^ 2 + w₂ ^ 2 ≤ 1 →
      let s := 2 * (t - 1);
      let α := α₀ + σ_a * ((1 - s) * δ * w₂ + s * (c_lin * w₂ + c_a * Real.sin (c_s * w₂)));
      let ψ := ψ₀ + ((1 - s) * δ + s * c_ψ) * w₁;
      let r := r₀ + s * (r₁ - r₀);
      (-1 / 2 : ℝ) < α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ 1 / 2 < r ∧ r < 2) :
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀ + σ_a * δ * q.1.2.1 1, ψ₀ + δ * q.1.2.1 0],
           r₀ • s31cCircleIso false s_star lam_c q.1.1.1))) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀ + σ_a * (c_lin * q.1.2.1 1 + c_a * Real.sin (c_s * q.1.2.1 1)),
            ψ₀ + c_ψ * q.1.2.1 0],
           r₁ • s31cCircleIso false s_star lam_c q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let s := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1);
        let w := (euc4ToEuc2Prod z).2;
        Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀ + σ_a * ((1 - s) * δ * w 1 + s * (c_lin * w 1 + c_a * Real.sin (c_s * w 1))),
            ψ₀ + ((1 - s) * δ + s * c_ψ) * w 0],
           (r₀ + s * (r₁ - r₀)) • s31cCircleIso false s_star lam_c (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)))) := by
  let G : Euc 3 → Euc 3 := fun p =>
    let s := 2 * (p 0 - 1)
    WithLp.toLp 2 ![α₀ + σ_a * ((1 - s) * δ * p 2 + s * (c_lin * p 2 + c_a * Real.sin (c_s * p 2))),
      ψ₀ + ((1 - s) * δ + s * c_ψ) * p 1, r₀ + s * (r₁ - r₀)]
  have hG_cd : ContDiff ℝ ∞ G := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hs : ContDiff ℝ ∞ (fun p : Euc 3 => 2 * (p 0 - 1)) := contDiff_const.mul (hp0.sub contDiff_const)
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul
        ((((contDiff_const.sub hs).mul contDiff_const).mul hp2).add
          (hs.mul ((contDiff_const.mul hp2).add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hp2)))))))
    · exact contDiff_const.add ((((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_const)).mul hp1)
    · exact contDiff_const.add (hs.mul contDiff_const)
  let dψ (p : Euc 3) : ℝ := (1 - 2 * (p 0 - 1)) * δ + 2 * (p 0 - 1) * c_ψ
  let dα (p : Euc 3) : ℝ := (1 - 2 * (p 0 - 1)) * δ + 2 * (p 0 - 1) * (c_lin + c_a * c_s * Real.cos (c_s * p 2))
  let U_3 : Set (Euc 3) := {p : Euc 3 | 0 < dψ p ∧ 0 < dα p ∧
    (-1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧ |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hG_cont := hG_cd.continuous
  have hp0c := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hp2c := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hdψ_cont : Continuous dψ :=
    ((continuous_const.sub (continuous_const.mul (hp0c.sub continuous_const))).mul continuous_const).add
      ((continuous_const.mul (hp0c.sub continuous_const)).mul continuous_const)
  have hdα_cont : Continuous dα :=
    ((continuous_const.sub (continuous_const.mul (hp0c.sub continuous_const))).mul continuous_const).add
      ((continuous_const.mul (hp0c.sub continuous_const)).mul
        (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hp2c)))))
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const hdψ_cont).inter ((isOpen_lt continuous_const hdα_cont).inter
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cont)).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cont) continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cont).abs continuous_const).inter
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cont)).inter
     (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cont) continuous_const))))))
  have hcos_pos : ∀ w₂ : ℝ, |w₂| ≤ 1 → (1 / 2 : ℝ) ≤ Real.cos (c_s * w₂) := fun w₂ hw₂ => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := c_s * w₂)
    have hab : |c_s * w₂| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hc_nonneg.2.2.1]; nlinarith [hc_nonneg.2.2.2.1, hw₂]
    have hsq : (c_s * w₂) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hab]
    linarith
  have hdα_pos_box : ∀ t w₂ : ℝ, 1 ≤ t → t ≤ 3 / 2 → |w₂| ≤ 1 →
      0 < (1 - 2 * (t - 1)) * δ + 2 * (t - 1) * (c_lin + c_a * c_s * Real.cos (c_s * w₂)) := fun t w₂ ht1 ht2 hw2 => by
    have hc := hcos_pos w₂ hw2
    have h2 : 0 < c_lin + c_a * c_s * Real.cos (c_s * w₂) := by
      nlinarith [hc, hc_nonneg.1, hc_nonneg.2.1, hc_nonneg.2.2.1, hc_nonneg.2.2.2.2]
    nlinarith [ht1, ht2, hδ0, h2]
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hp
    have hw2 : |p 2| ≤ 1 := by
      have hsq : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp.2.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨by dsimp only [dψ]; nlinarith [hp.1, hp.2.1, hδ0, hcψ0],
      hdα_pos_box (p 0) (p 2) hp.1 hp.2.1 hw2, hBox (p 0) (p 1) (p 2) hp.1 hp.2.1 hp.2.2⟩
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := by
    intro p hp
    have hs_d : HasFDerivAt (fun x : Euc 3 => 2 * (x 0 - 1)) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
      ((sub25Torus_proj3_hasFDerivAt 0 p).sub_const 1).const_mul 2
    have h1ms_d := hs_d.const_sub 1
    have h2_d := (hs_d.mul_const (r₁ - r₀)).const_add r₀
    have h1_d := (((h1ms_d.mul_const δ).add (hs_d.mul_const c_ψ)).mul (sub25Torus_proj3_hasFDerivAt 1 p)).const_add ψ₀
    have hsin_d := (Real.hasDerivAt_sin (c_s * p 2)).comp_hasFDerivAt p ((sub25Torus_proj3_hasFDerivAt 2 p).const_mul c_s)
    have h0_d := ((((h1ms_d.mul_const δ).mul (sub25Torus_proj3_hasFDerivAt 2 p)).add
      (hs_d.mul (((sub25Torus_proj3_hasFDerivAt 2 p).const_mul c_lin).add (hsin_d.const_mul c_a)))).const_mul σ_a).const_add α₀
    refine sub25Torus_bij_of_mk3_det h0_d h1_d h2_d ?_
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sub25Torus_proj3_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    have hσne : σ_a ≠ 0 := by rcases hσa with rfl | rfl <;> norm_num
    have hne : -(σ_a * dα p * dψ p * (2 * (r₁ - r₀))) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hσne hp.2.1.ne') hp.1.ne') (by linarith))
    convert hne using 1
    dsimp only [dα, dψ]; ring
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 : (G p₁) 0 = (G p₂) 0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 : (G p₁) 1 = (G p₂) 1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 : (G p₁) 2 = (G p₂) 2 := congrArg (fun v : Euc 3 => v 2) hEq
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hp0 : p₁ 0 = p₂ 0 := by nlinarith only [h2, hr_lt]
    have hdψp : 0 < (1 - 2 * (p₁ 0 - 1)) * δ + 2 * (p₁ 0 - 1) * c_ψ := by nlinarith [hp₁.1, hp₁.2.1, hδ0, hcψ0]
    have hp1 : p₁ 1 = p₂ 1 := by rw [hp0] at h1; nlinarith only [h1, hdψp]
    have hp2 : p₁ 2 = p₂ 2 := by
      rw [hp0] at h0
      let f : ℝ → ℝ := fun x => (1 - 2 * (p₂ 0 - 1)) * δ * x + 2 * (p₂ 0 - 1) * (c_lin * x + c_a * Real.sin (c_s * x))
      have hf_eq : f (p₁ 2) = f (p₂ 2) := by rcases hσa with rfl | rfl <;> linarith
      have hw1 : p₁ 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg (p₁ 1), hp₁.2.2], by nlinarith [sq_nonneg (p₁ 1), hp₁.2.2]⟩
      have hw2 : p₂ 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg (p₂ 1), hp₂.2.2], by nlinarith [sq_nonneg (p₂ 1), hp₂.2.2]⟩
      have hf_mono : StrictMonoOn f (Set.Icc (-1 : ℝ) 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1) ?_ ?_
        · exact (((continuous_const.mul continuous_id).add (continuous_const.mul ((continuous_const.mul continuous_id).add
            (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))).continuousOn
        · intro x hx
          have hx' : |x| ≤ 1 := abs_le.mpr ⟨(interior_subset hx).1, (interior_subset hx).2⟩
          have hd : HasDerivAt f ((1 - 2 * (p₂ 0 - 1)) * δ + 2 * (p₂ 0 - 1) * (c_lin + c_a * c_s * Real.cos (c_s * x))) x := by
            have h1 := (hasDerivAt_id x).const_mul ((1 - 2 * (p₂ 0 - 1)) * δ)
            have h2 := (((hasDerivAt_id x).const_mul c_lin).add
              (((Real.hasDerivAt_sin (c_s * x)).comp x ((hasDerivAt_id x).const_mul c_s)).const_mul c_a)).const_mul (2 * (p₂ 0 - 1))
            exact (h1.add h2).congr_deriv (by ring)
          rw [hd.deriv]
          exact hdα_pos_box (p₂ 0) x hp₂.1 hp₂.2.1 hx'
      exact hf_mono.injOn hw1 hw2 hf_eq
    ext i; fin_cases i <;> assumption
  have h4 := s31c_merTube4D_of_3D false s_star (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
    hU3_open hU3_sub hG_cd.contDiffOn hG_bij hG_inj
    (fun p hp => by have h := hp.2.2; exact ⟨by linarith [h.1], h.2⟩)
    (lam := fun _ => lam_c) contDiff_const (fun _ => ⟨hlam0, hlam1⟩)
  refine ⟨_, _, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, ?_, ?_, fun _ _ => rfl⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 := sub25Torus_p3_of_handle q
    dsimp only; rw [hp3]; simp [G, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
  · intro q
    have hp3 := sub25Torus_p3_of_outer q
    have hun := sub25Torus_unit_of_outer q
    dsimp only; rw [hp3]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hun]
    apply congrArg (s31cMerTubeChart4D false); apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp [G] <;> ring
    · congr 1; simp [G]; ring

/-- Curved vertical cap `T9` rising from flat height `r_flat` to `1 + ε_s - (1+d) ε_t0 cos((σ/8) w₁)`. -/
theorem sub25ChildAGlue_torusCurvedCap4D
    (s_star τ φ ε_s ε_t0 ε_t1 d σ r_flat σ_a : ℝ)
    (hεt0 : 0 < ε_t0) (hεt1 : 0 < ε_t1) (hd0 : 0 < d) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσa : σ_a = 1 ∨ σ_a = -1)
    (hflat_lo : 1 / 2 < r_flat) (hflat_hi : r_flat < 1 + ε_s - (1 + d) * ε_t0)
    (hBox : ∀ (t w₁ w₂ : ℝ), 1 ≤ t → t ≤ 3 / 2 → w₁ ^ 2 + w₂ ^ 2 ≤ 1 →
      let α := τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * w₂);
      let ψ := φ + (σ / 8) * w₁;
      let r_e := 1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * w₂);
      let r := r_flat + 2 * (r_e - r_flat) * (t - 1);
      (-1 / 2 : ℝ) < α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ 1 / 2 < r ∧ r < 2) :
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * q.1.2.1 1),
            φ + (σ / 8) * q.1.2.1 0],
           r_flat • s31cCircleIso false s_star 1 q.1.1.1))) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * q.1.2.1 1),
            φ + (σ / 8) * q.1.2.1 0],
           (1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * q.1.2.1 1)) • s31cCircleIso false s_star 1 q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let s := ‖(euc4ToEuc2Prod z).1‖;
        let w := (euc4ToEuc2Prod z).2;
        let r_e := 1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * w 1);
        Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * w 1), φ + (σ / 8) * w 0],
           (r_flat + 2 * (r_e - r_flat) * (s - 1)) • s31cCircleIso false s_star 1 (s⁻¹ • (euc4ToEuc2Prod z).1)))) := by
  let rEnd (w₂ : ℝ) : ℝ := 1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * w₂)
  have hrEnd_gt : ∀ w₂ : ℝ, r_flat < rEnd w₂ := fun w₂ => by
    dsimp only [rEnd]
    have h1 : (1 + d) * ε_t0 * Real.cos ((σ / 8) * w₂) ≤ (1 + d) * ε_t0 :=
      mul_le_of_le_one_right (mul_nonneg (by linarith) hεt0.le) (Real.cos_le_one _)
    linarith
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * p 2),
      φ + (σ / 8) * p 1, r_flat + 2 * (rEnd (p 2) - r_flat) * (p 0 - 1)]
  have hG_cd : ContDiff ℝ ∞ G := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hrE : ContDiff ℝ ∞ (fun p : Euc 3 => rEnd (p 2)) :=
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hp2)))
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hp2)))
    · exact contDiff_const.add (contDiff_const.mul hp1)
    · exact contDiff_const.add ((contDiff_const.mul (hrE.sub contDiff_const)).mul (hp0.sub contDiff_const))
  let U_3 : Set (Euc 3) := {p : Euc 3 | 0 < Real.cos ((σ / 8) * p 2) ∧
    (-1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧ |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hG_cont := hG_cd.continuous
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))).inter
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cont)).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cont) continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cont).abs continuous_const).inter
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cont)).inter
     (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cont) continuous_const)))))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hp
    have hw2 : |p 2| ≤ 1 := by
      have hsq : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp.2.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hcos : 0 < Real.cos ((σ / 8) * p 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(abs_le.mp hw2).1, hσ0, hσ1, Real.pi_gt_three],
        by nlinarith [(abs_le.mp hw2).2, hσ0, hσ1, Real.pi_gt_three]⟩
    exact ⟨hcos, hBox (p 0) (p 1) (p 2) hp.1 hp.2.1 hp.2.2⟩
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := by
    intro p hp
    have h0_d := (((Real.hasDerivAt_sin ((σ / 8) * p 2)).comp_hasFDerivAt p
      ((sub25Torus_proj3_hasFDerivAt 2 p).const_mul (σ / 8))).const_mul (σ_a * ε_t1 * (1 + d))).const_add τ
    have h1_d := ((sub25Torus_proj3_hasFDerivAt 1 p).const_mul (σ / 8)).const_add φ
    have hrE_d := (((Real.hasDerivAt_cos ((σ / 8) * p 2)).comp_hasFDerivAt p
      ((sub25Torus_proj3_hasFDerivAt 2 p).const_mul (σ / 8))).const_mul ((1 + d) * ε_t0)).const_sub (1 + ε_s)
    have h2_d := (((hrE_d.sub_const r_flat).const_mul 2).mul ((sub25Torus_proj3_hasFDerivAt 0 p).sub_const 1)).const_add r_flat
    refine sub25Torus_bij_of_mk3_det h0_d h1_d h2_d ?_
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sub25Torus_proj3_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    have hσne : σ_a ≠ 0 := by rcases hσa with rfl | rfl <;> norm_num
    have hne : -(σ_a * ε_t1 * (1 + d) * Real.cos ((σ / 8) * p 2) * (σ / 8) *
        (σ / 8) * (2 * (rEnd (p 2) - r_flat))) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσne hεt1.ne')
        (by linarith)) hp.1.ne') (by positivity)) (by positivity)) (by linarith [hrEnd_gt (p 2)]))
    convert hne using 1
    dsimp only [rEnd]; ring
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 : (G p₁) 0 = (G p₂) 0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 : (G p₁) 1 = (G p₂) 1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 : (G p₁) 2 = (G p₂) 2 := congrArg (fun v : Euc 3 => v 2) hEq
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hsin : Real.sin ((σ / 8) * p₁ 2) = Real.sin ((σ / 8) * p₂ 2) := by
      have hcoef : σ_a * ε_t1 * (1 + d) ≠ 0 := by
        rcases hσa with rfl | rfl <;> [exact mul_ne_zero (mul_ne_zero one_ne_zero hεt1.ne') (by linarith);
          exact mul_ne_zero (mul_ne_zero (by norm_num) hεt1.ne') (by linarith)]
      exact mul_left_cancel₀ hcoef (by linarith)
    have hw1 : |p₁ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (p₁ 1), hp₁.2.2], by nlinarith [sq_nonneg (p₁ 1), hp₁.2.2]⟩
    have hw2 : |p₂ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (p₂ 1), hp₂.2.2], by nlinarith [sq_nonneg (p₂ 1), hp₂.2.2]⟩
    have harg1 : (σ / 8) * p₁ 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [(abs_le.mp hw1).1, hσ0, hσ1, Real.pi_gt_three], by nlinarith [(abs_le.mp hw1).2, hσ0, hσ1, Real.pi_gt_three]⟩
    have harg2 : (σ / 8) * p₂ 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [(abs_le.mp hw2).1, hσ0, hσ1, Real.pi_gt_three], by nlinarith [(abs_le.mp hw2).2, hσ0, hσ1, Real.pi_gt_three]⟩
    have hp2 : p₁ 2 = p₂ 2 := by
      have harg_eq := Real.strictMonoOn_sin.injOn harg1 harg2 hsin
      exact mul_left_cancel₀ (by positivity : σ / 8 ≠ 0) harg_eq
    have hp1 : p₁ 1 = p₂ 1 := by nlinarith only [h1, hσ0]
    have hp0 : p₁ 0 = p₂ 0 := by rw [hp2] at h2; nlinarith only [h2, hrEnd_gt (p₂ 2)]
    ext i; fin_cases i <;> assumption
  have h4 := s31c_merTube4D_of_3D false s_star (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
    hU3_open hU3_sub hG_cd.contDiffOn hG_bij hG_inj
    (fun p hp => by have h := hp.2; exact ⟨by linarith [h.1], h.2⟩)
    (lam := fun _ => 1) contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨_, _, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, ?_, ?_, fun _ _ => rfl⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 := sub25Torus_p3_of_handle q
    dsimp only; rw [hp3]; simp [G, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
  · intro q
    have hp3 := sub25Torus_p3_of_outer q
    have hun := sub25Torus_unit_of_outer q
    dsimp only; rw [hp3]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hun]
    apply congrArg (s31cMerTubeChart4D false); apply congrArg euc2ProdToEuc4; apply Prod.ext
    · rfl
    · congr 1; dsimp only [G, rEnd]; ring

end VertAndCap

#print axioms Poincare4DModern.Core.sub25ChildAGlue_torusVertMorph4D
#print axioms Poincare4DModern.Core.sub25ChildAGlue_torusCurvedCap4D

end Poincare4DModern.Core
