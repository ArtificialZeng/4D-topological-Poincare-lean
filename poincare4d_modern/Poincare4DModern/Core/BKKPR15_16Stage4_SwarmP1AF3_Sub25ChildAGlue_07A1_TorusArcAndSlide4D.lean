import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07A1: Torus 3D Helpers, Quarter-Arc & Horizontal Slide
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A1_TorusArcAndSlide4D`)

Provides shared 3D Jacobian/boundary helpers plus:
1. `sub25ChildAGlue_torusQuarterArc4D`: 90° polar quarter-turn in `(α, r)` (`T1, T3, T5, T7`).
2. `sub25ChildAGlue_torusHorizSlide4D`: affine `-α` slide with `ψ`-drift and smooth `lam` isotopy (`T2, T6`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 3×3 Determinant & Helper Lemmas -/

section Helpers3D

lemma sub25Torus_bij_of_det3 {L : Euc 3 →L[ℝ] Euc 3}
    (hdet :
      let e0 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
      let e1 : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
      let e2 : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
      L e0 0 * (L e1 1 * L e2 2 - L e2 1 * L e1 2) -
      L e1 0 * (L e0 1 * L e2 2 - L e2 1 * L e0 2) +
      L e2 0 * (L e0 1 * L e1 2 - L e1 1 * L e0 2) ≠ 0) :
    Function.Bijective L := by
  let e0 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
  let e1 : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
  let e2 : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  suffices hinj : Function.Injective L from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]; intro h hh
  have hdec : h = h 0 • e0 + h 1 • e1 + h 2 • e2 := by
    ext i; fin_cases i <;> simp [e0, e1, e2]
  have hL : h 0 • L e0 + h 1 • L e1 + h 2 • L e2 = 0 := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hdec, hh]
  have r0 : h 0 * L e0 0 + h 1 * L e1 0 + h 2 * L e2 0 = 0 := by
    simpa using congrArg (fun v : Euc 3 => v 0) hL
  have r1 : h 0 * L e0 1 + h 1 * L e1 1 + h 2 * L e2 1 = 0 := by
    simpa using congrArg (fun v : Euc 3 => v 1) hL
  have r2 : h 0 * L e0 2 + h 1 * L e1 2 + h 2 * L e2 2 = 0 := by
    simpa using congrArg (fun v : Euc 3 => v 2) hL
  set D := L e0 0 * (L e1 1 * L e2 2 - L e2 1 * L e1 2) -
      L e1 0 * (L e0 1 * L e2 2 - L e2 1 * L e0 2) +
      L e2 0 * (L e0 1 * L e1 2 - L e1 1 * L e0 2)
  have h0 : D * h 0 = 0 := by
    linear_combination (L e1 1 * L e2 2 - L e2 1 * L e1 2) * r0 -
      (L e1 0 * L e2 2 - L e2 0 * L e1 2) * r1 + (L e1 0 * L e2 1 - L e2 0 * L e1 1) * r2
  have h1 : D * h 1 = 0 := by
    linear_combination -(L e0 1 * L e2 2 - L e2 1 * L e0 2) * r0 +
      (L e0 0 * L e2 2 - L e2 0 * L e0 2) * r1 - (L e0 0 * L e2 1 - L e2 0 * L e0 1) * r2
  have h2 : D * h 2 = 0 := by
    linear_combination (L e0 1 * L e1 2 - L e1 1 * L e0 2) * r0 -
      (L e0 0 * L e1 2 - L e1 0 * L e0 2) * r1 + (L e0 0 * L e1 1 - L e1 0 * L e0 1) * r2
  have hz0 : h 0 = 0 := (mul_eq_zero.mp h0).resolve_left hdet
  have hz1 : h 1 = 0 := (mul_eq_zero.mp h1).resolve_left hdet
  have hz2 : h 2 = 0 := (mul_eq_zero.mp h2).resolve_left hdet
  ext i; fin_cases i <;> simp [hz0, hz1, hz2]

lemma sub25Torus_fderiv_mk3 {f0 f1 f2 : Euc 3 → ℝ} {p : Euc 3}
    {L0 L1 L2 : Euc 3 →L[ℝ] ℝ}
    (h0 : HasFDerivAt f0 L0 p) (h1 : HasFDerivAt f1 L1 p) (h2 : HasFDerivAt f2 L2 p) :
    HasFDerivAt (fun x : Euc 3 => (WithLp.toLp 2 ![f0 x, f1 x, f2 x] : Euc 3))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with | ⟨0, _⟩ => L0 | ⟨1, _⟩ => L1 | ⟨2, _⟩ => L2)) p := by
  have hpi : HasFDerivAt (fun x : Euc 3 => fun i : Fin 3 =>
        match i with | ⟨0, _⟩ => f0 x | ⟨1, _⟩ => f1 x | ⟨2, _⟩ => f2 x)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with | ⟨0, _⟩ => L0 | ⟨1, _⟩ => L1 | ⟨2, _⟩ => L2) p := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hEq : (fun x : Euc 3 => (WithLp.toLp 2 ![f0 x, f1 x, f2 x] : Euc 3)) =
      fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i : Fin 3 =>
        match i with | ⟨0, _⟩ => f0 x | ⟨1, _⟩ => f1 x | ⟨2, _⟩ => f2 x) := by
    funext x; ext i; fin_cases i <;> rfl
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p hpi

lemma sub25Torus_proj3_apply (i : Fin 3) (x : Euc 3) :
    EuclideanSpace.proj (𝕜 := ℝ) i x = x i := rfl

lemma sub25Torus_bij_of_mk3_det {f0 f1 f2 : Euc 3 → ℝ} {p : Euc 3}
    {L0 L1 L2 : Euc 3 →L[ℝ] ℝ}
    (h0 : HasFDerivAt f0 L0 p) (h1 : HasFDerivAt f1 L1 p) (h2 : HasFDerivAt f2 L2 p)
    (hdet :
      L0 (WithLp.toLp 2 ![1, 0, 0]) * (L1 (WithLp.toLp 2 ![0, 1, 0]) * L2 (WithLp.toLp 2 ![0, 0, 1]) -
        L1 (WithLp.toLp 2 ![0, 0, 1]) * L2 (WithLp.toLp 2 ![0, 1, 0])) -
      L0 (WithLp.toLp 2 ![0, 1, 0]) * (L1 (WithLp.toLp 2 ![1, 0, 0]) * L2 (WithLp.toLp 2 ![0, 0, 1]) -
        L1 (WithLp.toLp 2 ![0, 0, 1]) * L2 (WithLp.toLp 2 ![1, 0, 0])) +
      L0 (WithLp.toLp 2 ![0, 0, 1]) * (L1 (WithLp.toLp 2 ![1, 0, 0]) * L2 (WithLp.toLp 2 ![0, 1, 0]) -
        L1 (WithLp.toLp 2 ![0, 1, 0]) * L2 (WithLp.toLp 2 ![1, 0, 0])) ≠ 0) :
    Function.Bijective (fderiv ℝ (fun x : Euc 3 => (WithLp.toLp 2 ![f0 x, f1 x, f2 x] : Euc 3)) p) := by
  rw [(sub25Torus_fderiv_mk3 h0 h1 h2).fderiv]
  apply sub25Torus_bij_of_det3
  exact hdet

lemma sub25Torus_proj3_hasFDerivAt (i : Fin 3) (p : Euc 3) :
    HasFDerivAt (fun x : Euc 3 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

lemma sub25Torus_p3_of_handle (q : attachingRegion) :
    (WithLp.toLp 2 ![‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖,
      (euc4ToEuc2Prod (handleToEuc4 q.1)).2 0,
      (euc4ToEuc2Prod (handleToEuc4 q.1)).2 1] : Euc 3) =
      WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1] := by
  ext i; fin_cases i <;>
    simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]

lemma sub25Torus_p3_of_outer (q : attachingRegion) :
    (WithLp.toLp 2 ![‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1‖,
      (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 0,
      (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 1] : Euc 3) =
      WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1] := by
  have hn : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
  ext i; fin_cases i <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4, hn]

lemma sub25Torus_unit_of_outer (q : attachingRegion) :
    ‖(3 / 2 : ℝ) • q.1.1.1‖⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
  have hn : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
  rw [hn, smul_smul]; norm_num

end Helpers3D

/-! ## Section 2: Quarter-Arc 4D Torus Tube (`T1, T3, T5, T7`) -/

section QuarterArc

/-- 90° polar quarter-turn 4D tube in `(α, ψ, r)` coordinates with circle-isotopy parameter `lam_c ∈ {0, 1}`. -/
theorem sub25ChildAGlue_torusQuarterArc4D
    (s_star lam_c α_c ψ_c r_c R θ₀ Δθ σ_r δ : ℝ)
    (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c ≤ 1)
    (hR0 : 0 < R) (hδ0 : 0 < δ) (hδR : δ < R / 2)
    (hΔθ_ne : Δθ ≠ 0) (hΔθ_lt : |Δθ| ≤ Real.pi / 2)
    (hσr : σ_r = 1 ∨ σ_r = -1)
    (hBox : ∀ (t w₁ w₂ : ℝ), 1 ≤ t → t ≤ 3 / 2 → w₁ ^ 2 + w₂ ^ 2 ≤ 1 →
      let rad := R + σ_r * δ * w₂;
      let θ := θ₀ + 2 * Δθ * (t - 1);
      (-1 / 2 : ℝ) < α_c + rad * Real.cos θ ∧ α_c + rad * Real.cos θ < Real.pi ∧
      |ψ_c + δ * w₁| < 1 / 2 ∧ 1 / 2 < r_c + rad * Real.sin θ ∧ r_c + rad * Real.sin θ < 2) :
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        let rad := R + σ_r * δ * q.1.2.1 1;
        Φ (handleToEuc4 q.1) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_c + rad * Real.cos θ₀, ψ_c + δ * q.1.2.1 0],
           (r_c + rad * Real.sin θ₀) • s31cCircleIso false s_star lam_c q.1.1.1))) ∧
      (∀ q : attachingRegion,
        let rad := R + σ_r * δ * q.1.2.1 1;
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_c + rad * Real.cos (θ₀ + Δθ), ψ_c + δ * q.1.2.1 0],
           (r_c + rad * Real.sin (θ₀ + Δθ)) • s31cCircleIso false s_star lam_c q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let s := ‖(euc4ToEuc2Prod z).1‖;
        let w := (euc4ToEuc2Prod z).2;
        let rad := R + σ_r * δ * w 1;
        let θ := θ₀ + 2 * Δθ * (s - 1);
        Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_c + rad * Real.cos θ, ψ_c + δ * w 0],
           (r_c + rad * Real.sin θ) • s31cCircleIso false s_star lam_c (s⁻¹ • (euc4ToEuc2Prod z).1)))) := by
  let G : Euc 3 → Euc 3 := fun p =>
    let rad := R + σ_r * δ * p 2
    let θ := θ₀ + 2 * Δθ * (p 0 - 1)
    WithLp.toLp 2 ![α_c + rad * Real.cos θ, ψ_c + δ * p 1, r_c + rad * Real.sin θ]
  have hG_cd : ContDiff ℝ ∞ G := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hrad : ContDiff ℝ ∞ (fun p : Euc 3 => R + σ_r * δ * p 2) :=
      contDiff_const.add (contDiff_const.mul hp2)
    have hθ : ContDiff ℝ ∞ (fun p : Euc 3 => θ₀ + 2 * Δθ * (p 0 - 1)) :=
      contDiff_const.add (contDiff_const.mul (hp0.sub contDiff_const))
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (hrad.mul (Real.contDiff_cos.comp hθ))
    · exact contDiff_const.add (contDiff_const.mul hp1)
    · exact contDiff_const.add (hrad.mul (Real.contDiff_sin.comp hθ))
  let U_3 : Set (Euc 3) := {p : Euc 3 | 0 < R + σ_r * δ * p 2 ∧
    (-1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hG_cont := hG_cd.continuous
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))).inter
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
    have hrad_pos : 0 < R + σ_r * δ * p 2 := by
      rcases hσr with rfl | rfl <;> nlinarith [(abs_le.mp hw2).1, (abs_le.mp hw2).2, hδ0, hδR]
    exact ⟨hrad_pos, hBox (p 0) (p 1) (p 2) hp.1 hp.2.1 hp.2.2⟩
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := by
    intro p hp
    set rad := R + σ_r * δ * p 2
    set θ := θ₀ + 2 * Δθ * (p 0 - 1)
    have hrad_d : HasFDerivAt (fun x : Euc 3 => R + σ_r * δ * x 2)
        ((σ_r * δ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      ((sub25Torus_proj3_hasFDerivAt 2 p).const_mul (σ_r * δ)).const_add R
    have hθ_d : HasFDerivAt (fun x : Euc 3 => θ₀ + 2 * Δθ * (x 0 - 1))
        ((2 * Δθ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
      (((sub25Torus_proj3_hasFDerivAt 0 p).sub_const 1).const_mul (2 * Δθ)).const_add θ₀
    have h0_d := (hrad_d.mul ((Real.hasDerivAt_cos θ).comp_hasFDerivAt p hθ_d)).const_add α_c
    have h1_d := ((sub25Torus_proj3_hasFDerivAt 1 p).const_mul δ).const_add ψ_c
    have h2_d := (hrad_d.mul ((Real.hasDerivAt_sin θ).comp_hasFDerivAt p hθ_d)).const_add r_c
    refine sub25Torus_bij_of_mk3_det h0_d h1_d h2_d ?_
    simp only [add_apply, smul_apply, smul_eq_mul, sub25Torus_proj3_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, mul_zero, add_zero, zero_add]
    have hσne : σ_r ≠ 0 := by rcases hσr with rfl | rfl <;> norm_num
    have hrpos : 0 < rad := hp.1
    have hne : -(rad * (2 * Δθ) * σ_r * δ ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hrpos.ne' (mul_ne_zero two_ne_zero hΔθ_ne)) hσne) (pow_ne_zero 2 hδ0.ne'))
    convert hne using 1
    dsimp only [rad, θ]
    linear_combination -(rad * (2 * Δθ) * σ_r * δ ^ 2) * Real.cos_sq_add_sin_sq θ
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 : (G p₁) 0 = (G p₂) 0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 : (G p₁) 1 = (G p₂) 1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 : (G p₁) 2 = (G p₂) 2 := congrArg (fun v : Euc 3 => v 2) hEq
    have hp1_eq : p₁ 1 = p₂ 1 := by
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one] at h1; nlinarith only [h1, hδ0]
    have hr1_pos : 0 < R + σ_r * δ * p₁ 2 := (hU3_sub hp₁).1
    have hr2_pos : 0 < R + σ_r * δ * p₂ 2 := (hU3_sub hp₂).1
    have hrad_sq : (R + σ_r * δ * p₁ 2) ^ 2 = (R + σ_r * δ * p₂ 2) ^ 2 := by
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h2
      have ha : (R + σ_r * δ * p₁ 2) * Real.cos (θ₀ + 2 * Δθ * (p₁ 0 - 1)) =
          (R + σ_r * δ * p₂ 2) * Real.cos (θ₀ + 2 * Δθ * (p₂ 0 - 1)) := by linarith
      have hb : (R + σ_r * δ * p₁ 2) * Real.sin (θ₀ + 2 * Δθ * (p₁ 0 - 1)) =
          (R + σ_r * δ * p₂ 2) * Real.sin (θ₀ + 2 * Δθ * (p₂ 0 - 1)) := by linarith
      have hsq : ((R + σ_r * δ * p₁ 2) * Real.cos (θ₀ + 2 * Δθ * (p₁ 0 - 1))) ^ 2 +
          ((R + σ_r * δ * p₁ 2) * Real.sin (θ₀ + 2 * Δθ * (p₁ 0 - 1))) ^ 2 =
          ((R + σ_r * δ * p₂ 2) * Real.cos (θ₀ + 2 * Δθ * (p₂ 0 - 1))) ^ 2 +
          ((R + σ_r * δ * p₂ 2) * Real.sin (θ₀ + 2 * Δθ * (p₂ 0 - 1))) ^ 2 := by rw [ha, hb]
      linear_combination hsq - (R + σ_r * δ * p₁ 2) ^ 2 * Real.cos_sq_add_sin_sq (θ₀ + 2 * Δθ * (p₁ 0 - 1)) +
        (R + σ_r * δ * p₂ 2) ^ 2 * Real.cos_sq_add_sin_sq (θ₀ + 2 * Δθ * (p₂ 0 - 1))
    have hrad_eq : R + σ_r * δ * p₁ 2 = R + σ_r * δ * p₂ 2 := by nlinarith only [hrad_sq, hr1_pos, hr2_pos]
    have hp2_eq : p₁ 2 = p₂ 2 := by
      rcases hσr with rfl | rfl <;> nlinarith only [hrad_eq, hδ0]
    have hcos : Real.cos (θ₀ + 2 * Δθ * (p₁ 0 - 1)) = Real.cos (θ₀ + 2 * Δθ * (p₂ 0 - 1)) := by
      simp only [G, Matrix.cons_val_zero] at h0; rw [hrad_eq] at h0; exact mul_left_cancel₀ hr2_pos.ne' (by linarith)
    have hsin : Real.sin (θ₀ + 2 * Δθ * (p₁ 0 - 1)) = Real.sin (θ₀ + 2 * Δθ * (p₂ 0 - 1)) := by
      simp only [G, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
      rw [hrad_eq] at h2; exact mul_left_cancel₀ hr2_pos.ne' (by linarith)
    have hθ_eq : θ₀ + 2 * Δθ * (p₁ 0 - 1) = θ₀ + 2 * Δθ * (p₂ 0 - 1) := by
      refine s31c_angle_eq_of_cos_sin_lt_two_pi hcos hsin ?_
      have hsub : θ₀ + 2 * Δθ * (p₁ 0 - 1) - (θ₀ + 2 * Δθ * (p₂ 0 - 1)) = 2 * Δθ * (p₁ 0 - p₂ 0) := by ring
      rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdp : |p₁ 0 - p₂ 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp₁.1, hp₂.2.1], by linarith [hp₁.2.1, hp₂.1]⟩
      nlinarith [hΔθ_lt, Real.pi_pos, abs_nonneg Δθ]
    have hp0_eq : p₁ 0 = p₂ 0 := by
      have : 2 * Δθ * (p₁ 0 - p₂ 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hΔθ_ne))
    ext i; fin_cases i <;> assumption
  have h4 := s31c_merTube4D_of_3D false s_star (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
    hU3_open hU3_sub hG_cd.contDiffOn hG_bij hG_inj
    (fun p hp => by have h := hp.2; exact ⟨by linarith [h.1], h.2⟩)
    (lam := fun _ => lam_c) contDiff_const (fun _ => ⟨hlam0, hlam1⟩)
  refine ⟨_, _, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, ?_, ?_, fun _ _ => rfl⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 := sub25Torus_p3_of_handle q
    dsimp only; rw [hp3]
    simp [G, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
  · intro q
    have hp3 := sub25Torus_p3_of_outer q
    have hun := sub25Torus_unit_of_outer q
    dsimp only; rw [hp3]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hun]
    apply congrArg (s31cMerTubeChart4D false); apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · simp only [G, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        rw [show θ₀ + 2 * Δθ * (3 / 2 - 1) = θ₀ + Δθ by ring]
      · simp only [G, PiLp.toLp_apply, Matrix.cons_val_one]
    · congr 1
      simp only [G, PiLp.toLp_apply, Matrix.cons_val_two]
      rw [show θ₀ + 2 * Δθ * (3 / 2 - 1) = θ₀ + Δθ by ring]

end QuarterArc

/-! ## Section 3: Horizontal Slide (`T2, T6`) -/

section HorizSlide

/-- Horizontal `-α` slide 4D tube with linear `ψ`-drift and arbitrary smooth `lam : ℝ → [0, 1]` isotopy. -/
theorem sub25ChildAGlue_torusHorizSlide4D
    (s_star α₀ α₁ ψ₀ ψ₁ r₀ σ_r δ : ℝ)
    (hα_ne : α₁ ≠ α₀) (hδ0 : 0 < δ) (hσr : σ_r = 1 ∨ σ_r = -1)
    {lam : ℝ → ℝ} (hlam_cd : ContDiff ℝ ∞ lam) (hlam_bd : ∀ t, 0 ≤ lam t ∧ lam t ≤ 1)
    (hBox : ∀ (t w₁ w₂ : ℝ), 1 ≤ t → t ≤ 3 / 2 → w₁ ^ 2 + w₂ ^ 2 ≤ 1 →
      (-1 / 2 : ℝ) < α₀ + 2 * (α₁ - α₀) * (t - 1) ∧ α₀ + 2 * (α₁ - α₀) * (t - 1) < Real.pi ∧
      |ψ₀ + 2 * (ψ₁ - ψ₀) * (t - 1) + δ * w₁| < 1 / 2 ∧
      1 / 2 < r₀ + σ_r * δ * w₂ ∧ r₀ + σ_r * δ * w₂ < 2) :
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀, ψ₀ + δ * q.1.2.1 0],
           (r₀ + σ_r * δ * q.1.2.1 1) • s31cCircleIso false s_star (lam 1) q.1.1.1))) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₁, ψ₁ + δ * q.1.2.1 0],
           (r₀ + σ_r * δ * q.1.2.1 1) • s31cCircleIso false s_star (lam (3 / 2)) q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let s := ‖(euc4ToEuc2Prod z).1‖;
        let w := (euc4ToEuc2Prod z).2;
        Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀ + 2 * (α₁ - α₀) * (s - 1), ψ₀ + 2 * (ψ₁ - ψ₀) * (s - 1) + δ * w 0],
           (r₀ + σ_r * δ * w 1) • s31cCircleIso false s_star (lam s) (s⁻¹ • (euc4ToEuc2Prod z).1)))) := by
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![α₀ + 2 * (α₁ - α₀) * (p 0 - 1), ψ₀ + 2 * (ψ₁ - ψ₀) * (p 0 - 1) + δ * p 1, r₀ + σ_r * δ * p 2]
  have hG_cd : ContDiff ℝ ∞ G := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul (hp0.sub contDiff_const))
    · exact (contDiff_const.add (contDiff_const.mul (hp0.sub contDiff_const))).add (contDiff_const.mul hp1)
    · exact contDiff_const.add (contDiff_const.mul hp2)
  let U_3 : Set (Euc 3) := {p : Euc 3 | (-1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hG_cont := hG_cd.continuous
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cont)).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cont) continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cont).abs continuous_const).inter
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cont)).inter
     (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cont) continuous_const))))
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := by
    intro p _
    have h0_d := (((sub25Torus_proj3_hasFDerivAt 0 p).sub_const 1).const_mul (2 * (α₁ - α₀))).const_add α₀
    have h1_d := ((((sub25Torus_proj3_hasFDerivAt 0 p).sub_const 1).const_mul (2 * (ψ₁ - ψ₀))).const_add ψ₀).add
      ((sub25Torus_proj3_hasFDerivAt 1 p).const_mul δ)
    have h2_d := ((sub25Torus_proj3_hasFDerivAt 2 p).const_mul (σ_r * δ)).const_add r₀
    refine sub25Torus_bij_of_mk3_det h0_d h1_d h2_d ?_
    simp only [add_apply, smul_apply, smul_eq_mul, sub25Torus_proj3_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    have hσne : σ_r ≠ 0 := by rcases hσr with rfl | rfl <;> norm_num
    have hne : 2 * (α₁ - α₀) * (δ * (σ_r * δ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα_ne)) (mul_ne_zero hδ0.ne' (mul_ne_zero hσne hδ0.ne'))
    convert hne using 1; ring
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p₁ _ p₂ _ hEq
    have h0 : (G p₁) 0 = (G p₂) 0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 : (G p₁) 1 = (G p₂) 1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 : (G p₁) 2 = (G p₂) 2 := congrArg (fun v : Euc 3 => v 2) hEq
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hp0 : p₁ 0 = p₂ 0 := by
      have : 2 * (α₁ - α₀) * (p₁ 0 - p₂ 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα_ne)))
    have hp1 : p₁ 1 = p₂ 1 := by rw [hp0] at h1; nlinarith only [h1, hδ0]
    have hp2 : p₁ 2 = p₂ 2 := by rcases hσr with rfl | rfl <;> nlinarith only [h2, hδ0]
    ext i; fin_cases i <;> assumption
  have h4 := s31c_merTube4D_of_3D false s_star (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
    hU3_open (fun p hp => hBox (p 0) (p 1) (p 2) hp.1 hp.2.1 hp.2.2)
    hG_cd.contDiffOn hG_bij hG_inj
    (fun _ hp => ⟨by linarith [hp.1], hp.2⟩) hlam_cd hlam_bd
  refine ⟨_, _, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, ?_, ?_, fun _ _ => rfl⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 := sub25Torus_p3_of_handle q
    dsimp only; rw [hp3]; simp [G, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 := sub25Torus_p3_of_outer q
    have hun := sub25Torus_unit_of_outer q
    have hn : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    dsimp only; rw [hp3]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hun]
    rw [hn]
    apply congrArg (s31cMerTubeChart4D false); apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> (simp [G]; ring)
    · congr 1; simp only [G, PiLp.toLp_apply, Matrix.cons_val_two]

end HorizSlide

#print axioms Poincare4DModern.Core.sub25ChildAGlue_torusQuarterArc4D
#print axioms Poincare4DModern.Core.sub25ChildAGlue_torusHorizSlide4D

end Poincare4DModern.Core
