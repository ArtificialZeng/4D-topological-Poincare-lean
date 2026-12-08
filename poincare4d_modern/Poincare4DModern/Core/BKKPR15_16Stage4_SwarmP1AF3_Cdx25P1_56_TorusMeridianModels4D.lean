import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_65A_DescentFramedEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# Frontier #3 `Sub2.5` Joint Same-Body Closure — Module `Cdx25P1_56`: Torus Meridian 4D Leg Models
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_56_TorusMeridianModels4D`)

Pure Euclidean 4D meridian-tube models in Stage-1 torus coordinates (`s31cMerTubeChart4D false`),
built directly on the already-compiled `S31C_04B2A1.s31c_merTube4D_of_3D`,
`S31C_04B2A1.s31c_quarter_turn_2d`, and `CdxUltra25_RadialTaperMeridian4D.cdxUltra25_radialTaperTwist`:
1. `cdx25p1_torusTurn1_model`: `-r → -α` quarter-turn annulus starting at exact
   `s31cMerTubeChart4D false (q_ex + δ_1 • L_end w, r_end • u)`, with `r < r_end` on `{1 < ‖u‖}`
   and `α > α_1` on `{‖u‖ < 3/2}`.
2. `cdx25p1_torusGlideMid_model`: lower-triangular `-α` glide + smooth rise from `r_bot` to `r_shelf`
   confined to `[α_lo_rise, α_hi_rise]`, with `α < α_1` on `{1 < ‖u‖}` and `α > α_2` on `{‖u‖ < 3/2}`.
3. `cdx25p1_torusTurn4_model`: `-α → +r` quarter-turn annulus from `(α_2, φ_star, r_shelf)` to
   horizontal face `(τ_star + s_α * δ_4 * w₁, φ_star + δ_ψ * w₀, r_lo)`, with `α < α_2` on `{1 < ‖u‖}`
   and `r < r_lo` on `{‖u‖ < 3/2}`.
4. `cdx25p1_torusAscent_model`: radially-tapered vertical ascent with `s31cCircleIso` and
   `cdxUltra25_radialTaperTwist` matching the exact narrowed inner boundary of
   `cdx25B_actual_sphereClearExit_into_descentReserve`, with `r > r_lo` on `{1 < ‖u‖}` and strict
   ellipse separation `((α - τ_star)/ε_t1)² + ((1 + ε_s - r)/ε_t0)² > (1 + d)²` on `{‖u‖ < 3/2}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TorusMeridianModels

/-- Norm-preserving linear isometry `L_end s_α (w₀, w₁) = (-s_α * w₁, w₀)` for `s_α ∈ {1, -1}`. -/
def cdx25p1_seamLend (s_α : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  ContinuousLinearMap.mk
    { toFun := fun w => WithLp.toLp 2 ![-s_α * w 1, w 0]
      map_add' := fun x y => by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x => by
        ext i; fin_cases i
        · simp; ring
        · simp }
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))

lemma cdx25p1_seamLend_apply (s_α : ℝ) (w : Euc 2) :
    cdx25p1_seamLend s_α w = WithLp.toLp 2 ![-s_α * w 1, w 0] := rfl

lemma cdx25p1_seamLend_norm {s_α : ℝ} (hs : s_α = 1 ∨ s_α = -1) (w : Euc 2) :
    ‖cdx25p1_seamLend s_α w‖ = ‖w‖ := by
  have hsq : ‖cdx25p1_seamLend s_α w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cdx25p1_seamLend_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rcases hs with rfl | rfl <;> ring
  nlinarith only [hsq, norm_nonneg (cdx25p1_seamLend s_α w), norm_nonneg w]

lemma cdx25p1_seamLend_bij {s_α : ℝ} (hs : s_α = 1 ∨ s_α = -1) :
    Function.Bijective (cdx25p1_seamLend s_α) := by
  have hinj : Function.Injective (cdx25p1_seamLend s_α) := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hn := cdx25p1_seamLend_norm hs w
    rw [hw, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Helper: 3D affine-plus-2D map `G(s, w₀, w₁) = ![c₀ + σ₀ * (F(a + b*s, s_α * w₁)) 0, ψ₀ + δ_ψ * w₀, c₂ + (F(a + b*s, s_α * w₁)) 1]`
is `C^∞`, `fderiv`-bijective, and `InjOn` wherever `F` is. -/
private lemma cdx25p1_lift2D_to_3D_regular
    {F : Euc 2 → Euc 2} {c₀ σ₀ ψ₀ δ_ψ c₂ a b s_α : ℝ}
    (hσ : σ₀ ≠ 0) (hδψ : δ_ψ ≠ 0) (hb : b ≠ 0) (hs : s_α ≠ 0)
    (hF_cd : ContDiff ℝ ∞ F)
    (hF_bij : ∀ p : Euc 2, |p 1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ F p))
    (hF_inj : Set.InjOn F {p : Euc 2 | |p 1| ≤ 1}) (hs1 : |s_α| = 1) :
    let G : Euc 3 → Euc 3 := fun p =>
      let q := F (WithLp.toLp 2 ![a + b * p 0, s_α * p 2])
      WithLp.toLp 2 ![c₀ + σ₀ * q 0, ψ₀ + δ_ψ * p 1, c₂ + q 1]
    let U : Set (Euc 3) := {p : Euc 3 | |p 2| < 3 / 2}
    IsOpen U ∧
    ContDiff ℝ ∞ G ∧
    (∀ p ∈ U, Function.Bijective (fderiv ℝ G p)) ∧
    Set.InjOn G {p : Euc 3 | (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
  intro G U
  have hU_open : IsOpen U := isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs) continuous_const
  let e3 : Euc 3 ≃L[ℝ] (Euc 2 × ℝ) :=
    { toFun := fun p => (WithLp.toLp 2 ![p 0, p 2], p 1)
      invFun := fun x => WithLp.toLp 2 ![x.1 0, x.2, x.1 1]
      map_add' := fun x y => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      map_smul' := fun c x => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      left_inv := fun p => by ext i; fin_cases i <;> rfl
      right_inv := fun x => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      continuous_toFun :=
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      continuous_invFun :=
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
          · exact continuous_snd
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst) }
  let L_in : Euc 2 → Euc 2 := fun x => WithLp.toLp 2 ![a + b * x 0, s_α * x 1]
  let L_out : Euc 2 → Euc 2 := fun y => WithLp.toLp 2 ![c₀ + σ₀ * y 0, c₂ + y 1]
  let linIn : Euc 2 →L[ℝ] Euc 2 :=
    ContinuousLinearMap.mk
      { toFun := fun x => WithLp.toLp 2 ![b * x 0, s_α * x 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  let linOut : Euc 2 →L[ℝ] Euc 2 :=
    ContinuousLinearMap.mk
      { toFun := fun y => WithLp.toLp 2 ![σ₀ * y 0, y 1]
        map_add' := fun x y => by
          ext i; fin_cases i
          · simp; ring
          · simp
        map_smul' := fun c x => by
          ext i; fin_cases i
          · simp; ring
          · simp }
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hLinIn_bij : Function.Bijective linIn := by
    have hinj : Function.Injective linIn := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have h0 : b * x 0 = 0 := congrArg (fun v : Euc 2 => v 0) hx
      have h1 : s_α * x 1 = 0 := congrArg (fun v : Euc 2 => v 1) hx
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hb
      · exact (mul_eq_zero.mp h1).resolve_left hs
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLinOut_bij : Function.Bijective linOut := by
    have hinj : Function.Injective linOut := by
      rw [injective_iff_map_eq_zero]; intro y hy
      have h0 : σ₀ * y 0 = 0 := congrArg (fun v : Euc 2 => v 0) hy
      have h1 : y 1 = 0 := congrArg (fun v : Euc 2 => v 1) hy
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hσ
      · exact h1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLinIn_eq : L_in = fun x => WithLp.toLp 2 ![a, 0] + linIn x := by
    funext x; ext i; fin_cases i
    · change a + b * x 0 = a + b * x 0; rfl
    · change s_α * x 1 = 0 + s_α * x 1; ring
  have hLinOut_eq : L_out = fun y => WithLp.toLp 2 ![c₀, c₂] + linOut y := by
    funext y; ext i; fin_cases i
    · change c₀ + σ₀ * y 0 = c₀ + σ₀ * y 0; rfl
    · change c₂ + y 1 = c₂ + y 1; rfl
  have hG_eq : G = fun p => e3.symm (L_out (F (L_in (e3 p).1)), ψ₀ + δ_ψ * (e3 p).2) := by
    funext p; ext i; fin_cases i <;> rfl
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [hG_eq]
    have h1 : ContDiff ℝ ∞ (fun p : Euc 3 => L_out (F (L_in (e3 p).1))) := by
      rw [hLinOut_eq, hLinIn_eq]
      exact (contDiff_const.add linOut.contDiff).comp
        (hF_cd.comp ((contDiff_const.add linIn.contDiff).comp (contDiff_fst.comp e3.contDiff)))
    have h2 : ContDiff ℝ ∞ (fun p : Euc 3 => ψ₀ + δ_ψ * (e3 p).2) :=
      contDiff_const.add (contDiff_const.mul (contDiff_snd.comp e3.contDiff))
    exact e3.symm.contDiff.comp (h1.prodMk h2)
  have hG_bij : ∀ p ∈ U, Function.Bijective (fderiv ℝ G p) := fun p hp => by
    have h2d_d : HasFDerivAt (fun x : Euc 2 => L_out (F (L_in x)))
        (linOut.comp ((fderiv ℝ F (L_in (e3 p).1)).comp linIn)) (e3 p).1 := by
      have hIn : HasFDerivAt L_in linIn (e3 p).1 := by
        rw [hLinIn_eq]; exact linIn.hasFDerivAt.const_add _
      have hOut : HasFDerivAt L_out linOut (F (L_in (e3 p).1)) := by
        rw [hLinOut_eq]; exact linOut.hasFDerivAt.const_add _
      exact hOut.comp (e3 p).1 ((hF_cd.differentiable (by simp) (L_in (e3 p).1)).hasFDerivAt.comp (e3 p).1 hIn)
    have h1d_d : HasFDerivAt (fun t : ℝ => ψ₀ + δ_ψ * t) (δ_ψ • ContinuousLinearMap.id ℝ ℝ) (e3 p).2 := by
      have h := (((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := (e3 p).2)).const_mul δ_ψ).const_add ψ₀
      refine h.congr_fderiv ?_; ext; simp
    have hProd_d : HasFDerivAt (fun z : Euc 2 × ℝ => (L_out (F (L_in z.1)), ψ₀ + δ_ψ * z.2))
        ((linOut.comp ((fderiv ℝ F (L_in (e3 p).1)).comp linIn)).prodMap (δ_ψ • ContinuousLinearMap.id ℝ ℝ))
        (e3 p) := h2d_d.prodMap (e3 p) h1d_d
    have hGd : HasFDerivAt G
        ((e3.symm.toContinuousLinearMap.comp
          ((linOut.comp ((fderiv ℝ F (L_in (e3 p).1)).comp linIn)).prodMap (δ_ψ • ContinuousLinearMap.id ℝ ℝ))).comp
          e3.toContinuousLinearMap) p := by
      rw [hG_eq]; exact e3.symm.hasFDerivAt.comp p (hProd_d.comp p e3.hasFDerivAt)
    rw [hGd.fderiv]
    have hq1 : |(L_in (e3 p).1) 1| ≤ 3 / 2 := by
      change |s_α * p 2| ≤ 3 / 2; rw [abs_mul, hs1, one_mul]; exact hp.le
    have hFbij := hF_bij _ hq1
    have hMbij : Function.Bijective (linOut.comp ((fderiv ℝ F (L_in (e3 p).1)).comp linIn)) :=
      hLinOut_bij.comp (hFbij.comp hLinIn_bij)
    have hSbij : Function.Bijective (δ_ψ • ContinuousLinearMap.id ℝ ℝ) :=
      ⟨fun x y h => mul_left_cancel₀ hδψ (by simpa using h),
       fun y => ⟨δ_ψ⁻¹ * y, by simp [mul_inv_cancel_left₀ hδψ]⟩⟩
    exact e3.symm.bijective.comp ((hMbij.prodMap hSbij).comp e3.bijective)
  have hG_inj : Set.InjOn G {p : Euc 3 | (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := fun p₁ hp₁ p₂ hp₂ hEq => by
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have hp1_eq : p₁ 1 = p₂ 1 := mul_left_cancel₀ hδψ (add_left_cancel h1)
    have hq0 : (F (WithLp.toLp 2 ![a + b * p₁ 0, s_α * p₁ 2])) 0 =
        (F (WithLp.toLp 2 ![a + b * p₂ 0, s_α * p₂ 2])) 0 :=
      mul_left_cancel₀ hσ (add_left_cancel h0)
    have hq1 : (F (WithLp.toLp 2 ![a + b * p₁ 0, s_α * p₁ 2])) 1 =
        (F (WithLp.toLp 2 ![a + b * p₂ 0, s_α * p₂ 2])) 1 := add_left_cancel h2
    have hFeq : F (WithLp.toLp 2 ![a + b * p₁ 0, s_α * p₁ 2]) =
        F (WithLp.toLp 2 ![a + b * p₂ 0, s_α * p₂ 2]) := by ext i; fin_cases i <;> assumption
    have hle1 : |p₁ 2| ≤ 1 := by
      change (p₁ 1) ^ 2 + (p₁ 2) ^ 2 ≤ 1 at hp₁
      have : (p₁ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p₁ 1), hp₁]
      nlinarith [sq_abs (p₁ 2), abs_nonneg (p₁ 2)]
    have hle2 : |p₂ 2| ≤ 1 := by
      change (p₂ 1) ^ 2 + (p₂ 2) ^ 2 ≤ 1 at hp₂
      have : (p₂ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p₂ 1), hp₂]
      nlinarith [sq_abs (p₂ 2), abs_nonneg (p₂ 2)]
    have harg := hF_inj (by change |s_α * p₁ 2| ≤ 1; rw [abs_mul, hs1, one_mul]; exact hle1)
      (by change |s_α * p₂ 2| ≤ 1; rw [abs_mul, hs1, one_mul]; exact hle2) hFeq
    have harg0 : a + b * p₁ 0 = a + b * p₂ 0 := by simpa using congrArg (fun v : Euc 2 => v 0) harg
    have hp0_eq : p₁ 0 = p₂ 0 := mul_left_cancel₀ hb (add_left_cancel harg0)
    have harg1 : s_α * p₁ 2 = s_α * p₂ 2 := by simpa using congrArg (fun v : Euc 2 => v 1) harg
    have hp2_eq : p₁ 2 = p₂ 2 := mul_left_cancel₀ hs harg1
    ext i; fin_cases i
    · exact hp0_eq
    · exact hp1_eq
    · exact hp2_eq
  exact ⟨hU_open, hG_cd, hG_bij, hG_inj⟩

/-- **Torus Turn 1 Model (`cdx25p1_torusTurn1_model`)**:
`-r → -α` quarter-turn 4D annulus in `s31cMerTubeChart4D false`, connecting exact
`s31cMerTubeChart4D false (q_ex + δ_1 • cdx25p1_seamLend s_α w, r_end • u)` at `‖u‖ = 1`
to `s31cMerTubeChart4D false ((α_1, δ_1 * w₀), (r_bot + s_α * δ_1 * w₁) • u)` at `‖u‖ = 3/2`. -/
theorem cdx25p1_torusTurn1_model
    {α_ex r_end L_pre L_q L_post s_α : ℝ}
    (hs : s_α = 1 ∨ s_α = -1)
    (hLpre : 0 < L_pre) (hLq : 0 < L_q) (hLpost : 0 < L_post)
    (hα_lo : 0 < α_ex - L_q - L_post) (hα_hi : α_ex + 1 / 16 < Real.pi)
    (hr_lo : 1 < r_end - L_q - L_pre) (hr_hi : r_end < 3 / 2) :
    ∃ (α_1 r_bot δ_1_max : ℝ),
      α_ex - L_q - L_post ≤ α_1 ∧ α_1 ≤ α_ex - L_post ∧
      r_end - L_q - L_pre ≤ r_bot ∧ r_bot ≤ r_end - L_pre ∧
      0 < δ_1_max ∧
      ∀ {δ_1 : ℝ}, 0 < δ_1 → δ_1 ≤ δ_1_max →
        ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
          IsOpen U ∧ cdx25B_annulus ⊆ U ∧
          ContDiffOn ℝ ∞ Φ U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
          Set.InjOn Φ cdx25B_annulus ∧
          (∀ q : attachingRegion,
            Φ (handleToEuc4 q.1) =
              s31cMerTubeChart4D false
                (euc2ProdToEuc4 (WithLp.toLp 2 ![α_ex, 0] + δ_1 • cdx25p1_seamLend s_α q.1.2.1, r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              s31cMerTubeChart4D false
                (euc2ProdToEuc4 (WithLp.toLp 2 ![α_1, δ_1 * q.1.2.1 0],
                  (r_bot + s_α * δ_1 * q.1.2.1 1) • q.1.1.1))) ∧
          (∀ z ∈ cdx25B_annulus,
            ∃ α ψ r : ℝ, ∃ u : Euc 2, ‖u‖ = 1 ∧
              Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • u)) ∧
              α_1 ≤ α ∧ α ≤ α_ex + δ_1 ∧
              |ψ| ≤ δ_1 ∧
              r_bot - δ_1 ≤ r ∧ r ≤ r_end ∧
              (1 < ‖(euc4ToEuc2Prod z).1‖ → r < r_end) ∧
              (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → α_1 < α)) := by
  obtain ⟨M_q, hMq0, hθ_cd, hα_cd, hr_cd, _, hθ_bd, hα_d, hr_d, hlo_q, hhi_q, hα_end, hr_end, hTube⟩ :=
    s31c_quarter_turn_2d 0 0 0 hLq
  let θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - 0) / L_q)
  let α_q : ℝ → ℝ := fun t => 0 + ∫ s in (0 : ℝ)..t, Real.cos (θ_q s)
  let r_q : ℝ → ℝ := fun t => 0 + ∫ s in (0 : ℝ)..t, Real.sin (θ_q s)
  change ∀ t, t ≤ 0 → θ_q t = 0 ∧ α_q t = 0 + (t - 0) ∧ r_q t = 0 at hlo_q
  change ∀ t, 0 + L_q ≤ t → θ_q t = Real.pi / 2 ∧ α_q t = α_q (0 + L_q) ∧
    r_q t = r_q (0 + L_q) + (t - (0 + L_q)) at hhi_q
  change 0 ≤ α_q (0 + L_q) ∧ α_q (0 + L_q) ≤ 0 + L_q at hα_end
  change 0 ≤ r_q (0 + L_q) ∧ r_q (0 + L_q) ≤ 0 + L_q at hr_end
  simp only [zero_add, sub_zero] at hlo_q hhi_q hα_end hr_end
  let α_1 : ℝ := α_ex - α_q L_q - L_post
  let r_bot : ℝ := r_end - r_q L_q - L_pre
  have hα1_lo : α_ex - L_q - L_post ≤ α_1 := by dsimp only [α_1]; linarith [hα_end.2]
  have hα1_hi : α_1 ≤ α_ex - L_post := by dsimp only [α_1]; linarith [hα_end.1]
  have hrbot_lo : r_end - L_q - L_pre ≤ r_bot := by dsimp only [r_bot]; linarith [hr_end.2]
  have hrbot_hi : r_bot ≤ r_end - L_pre := by dsimp only [r_bot]; linarith [hr_end.1]
  let δ_max : ℝ := min (1 / (4 * M_q))
    (min (min (L_pre / 2) (L_post / 2)) (min (min (r_bot - 1) (1 / 16)) (min (α_1 / 2) (1 / 4))))
  have hδmax0 : 0 < δ_max :=
    lt_min (by positivity) (lt_min (lt_min (half_pos hLpre) (half_pos hLpost))
      (lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith) (by norm_num))))
  refine ⟨α_1, r_bot, δ_max, hα1_lo, hα1_hi, hrbot_lo, hrbot_hi, hδmax0, ?_⟩
  intro δ_1 hδ1 hδ1_le
  have hδ_Mq : δ_1 ≤ 1 / (4 * M_q) := hδ1_le.trans (min_le_left _ _)
  have hδ_Lpre : δ_1 ≤ L_pre / 2 := hδ1_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_Lpost : δ_1 ≤ L_post / 2 := hδ1_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_rbot : δ_1 ≤ r_bot - 1 := hδ1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hδ_16 : δ_1 ≤ 1 / 16 := hδ1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hδ_α1 : δ_1 ≤ α_1 / 2 := hδ1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hFq_cd, hFq_bij, hFq_inj, _⟩ := hTube hδ1 hδ_Mq
  let F_q : Euc 2 → Euc 2 := fun p =>
    WithLp.toLp 2 ![α_q (p 0) - δ_1 * p 1 * Real.sin (θ_q (p 0)),
                    r_q (p 0) + δ_1 * p 1 * Real.cos (θ_q (p 0))]
  let L_tot : ℝ := L_q + L_pre + L_post
  have hLtot : 0 < L_tot := by dsimp only [L_tot]; linarith
  let a_lin : ℝ := L_q + L_pre + 2 * L_tot
  let b_lin : ℝ := -(2 * L_tot)
  have hτ_val : ∀ s : ℝ, a_lin + b_lin * s = (L_q + L_pre) - 2 * (s - 1) * L_tot := fun s => by
    dsimp only [a_lin, b_lin]; ring
  let G : Euc 3 → Euc 3 := fun p =>
    let q := F_q (WithLp.toLp 2 ![a_lin + b_lin * p 0, s_α * p 2])
    WithLp.toLp 2 ![(α_ex - α_q L_q) + 1 * q 0, 0 + δ_1 * p 1, (r_end - r_q L_q - L_pre) + q 1]
  have hsne : s_α ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsabs : |s_α| = 1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨hU3_open, hG_cd, hG_bij, hG_inj⟩ :=
    cdx25p1_lift2D_to_3D_regular (c₀ := α_ex - α_q L_q) (σ₀ := 1) (ψ₀ := 0) (δ_ψ := δ_1)
      (c₂ := r_end - r_q L_q - L_pre) (a := a_lin) (b := b_lin) (s_α := s_α)
      one_ne_zero hδ1.ne' (by dsimp only [b_lin]; linarith) hsne hFq_cd hFq_bij hFq_inj hsabs
  -- Monotonicity of `α_q` and `r_q`:
  have hαq_mono : Monotone α_q := monotone_of_deriv_nonneg (hα_cd.differentiable (by simp)) fun t => by
    rw [(hα_d t).deriv]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_bd t).1, Real.pi_pos], (hθ_bd t).2⟩
  have hrq_mono : Monotone r_q := monotone_of_deriv_nonneg (hr_cd.differentiable (by simp)) fun t => by
    rw [(hr_d t).deriv]; exact Real.sin_nonneg_of_mem_Icc ⟨(hθ_bd t).1, by linarith [(hθ_bd t).2, Real.pi_pos]⟩
  -- Pointwise bounds on `G p` for `p ∈ [1, 3/2] × ClosedD2`:
  have hG_mem : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      α_1 ≤ (G p) 0 ∧ (G p) 0 ≤ α_ex + δ_1 ∧ |(G p) 1| ≤ δ_1 ∧
      r_bot - δ_1 ≤ (G p) 2 ∧ (G p) 2 ≤ r_end ∧
      (1 < p 0 → (G p) 2 < r_end) ∧ (p 0 < 3 / 2 → α_1 < (G p) 0) := fun p hp0 hp1 hp2 => by
    let τ := a_lin + b_lin * p 0
    have hτ_lo : -L_post ≤ τ := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
    have hτ_hi : τ ≤ L_q + L_pre := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
    have hp1a : |p 1| ≤ 1 := by
      have : (p 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 2), hp2]
      nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
    have hp2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    have hu1 : |s_α * p 2| ≤ 1 := by rw [abs_mul, hsabs, one_mul]; exact hp2a
    have hsin : |δ_1 * (s_α * p 2) * Real.sin (θ_q τ)| ≤ δ_1 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ1]
      exact (mul_le_of_le_one_right (mul_nonneg hδ1.le (abs_nonneg _)) (Real.abs_sin_le_one _)).trans
        (mul_le_of_le_one_right hδ1.le hu1)
    have hcos : |δ_1 * (s_α * p 2) * Real.cos (θ_q τ)| ≤ δ_1 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ1]
      exact (mul_le_of_le_one_right (mul_nonneg hδ1.le (abs_nonneg _)) (Real.abs_cos_le_one _)).trans
        (mul_le_of_le_one_right hδ1.le hu1)
    have hG0 : (G p) 0 = (α_ex - α_q L_q) + (α_q τ - δ_1 * (s_α * p 2) * Real.sin (θ_q τ)) := by
      simp [G, F_q, τ]
    have hG1 : (G p) 1 = δ_1 * p 1 := by simp [G]
    have hG2 : (G p) 2 = r_bot + (r_q τ + δ_1 * (s_α * p 2) * Real.cos (θ_q τ)) := by
      simp [G, F_q, τ, r_bot]
    have hαq_hi : α_q τ ≤ α_q L_q := by
      by_cases hle : τ ≤ L_q
      · exact hαq_mono hle
      · have hhi := hhi_q τ (by linarith); rw [hhi.2.1]
    have hαq_lo : -L_post ≤ α_q τ ∧ (0 ≤ τ → 0 ≤ α_q τ) := by
      have h0 : α_q 0 = 0 := (hlo_q 0 le_rfl).2.1
      refine ⟨?_, fun h => h0 ▸ hαq_mono h⟩
      by_cases h0' : τ ≤ 0
      · have := (hlo_q τ h0').2.1; linarith
      · linarith [h0 ▸ hαq_mono (le_of_not_ge h0')]
    have hrq_lo : 0 ≤ r_q τ := by
      have h0 : r_q 0 = 0 := (hlo_q 0 le_rfl).2.2
      by_cases h0' : τ ≤ 0
      · rw [(hlo_q τ h0').2.2]
      · exact h0 ▸ hrq_mono (le_of_not_ge h0')
    have hrq_hi : r_q τ ≤ r_q L_q + L_pre := by
      by_cases hle : τ ≤ L_q
      · linarith [hrq_mono hle]
      · rw [(hhi_q τ (by linarith)).2.2]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hG0]; by_cases h0' : τ ≤ 0
      · rw [(hlo_q τ h0').1, Real.sin_zero, mul_zero, sub_zero, (hlo_q τ h0').2.1]
        dsimp only [α_1]; linarith
      · have h0 := hαq_lo.2 (le_of_not_ge h0')
        dsimp only [α_1]; linarith [(abs_le.mp hsin).2, hδ_Lpost]
    · rw [hG0]; linarith [(abs_le.mp hsin).1]
    · rw [hG1, abs_mul, abs_of_pos hδ1]; exact mul_le_of_le_one_right hδ1.le hp1a
    · rw [hG2]; linarith [(abs_le.mp hcos).1]
    · rw [hG2]; by_cases hle : L_q ≤ τ
      · rw [(hhi_q τ hle).1, Real.cos_pi_div_two, mul_zero, add_zero, (hhi_q τ hle).2.2]
        dsimp only [r_bot]; linarith
      · have h1 := hrq_mono (le_of_not_ge hle)
        dsimp only [r_bot]; linarith [(abs_le.mp hcos).2, hδ_Lpre]
    · intro hgt
      have hτ_lt : τ < L_q + L_pre := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
      rw [hG2]; by_cases hle : L_q ≤ τ
      · rw [(hhi_q τ hle).1, Real.cos_pi_div_two, mul_zero, add_zero, (hhi_q τ hle).2.2]
        dsimp only [r_bot]; linarith
      · have h1 := hrq_mono (le_of_not_ge hle)
        dsimp only [r_bot]; linarith [(abs_le.mp hcos).2, hδ_Lpre]
    · intro hlt
      have hτ_gt : -L_post < τ := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
      rw [hG0]; by_cases h0' : τ ≤ 0
      · rw [(hlo_q τ h0').1, Real.sin_zero, mul_zero, sub_zero, (hlo_q τ h0').2.1]
        dsimp only [α_1]; linarith
      · have h0 := hαq_lo.2 (le_of_not_ge h0')
        dsimp only [α_1]; linarith [(abs_le.mp hsin).2, hδ_Lpost]
  -- Shrink `U_3` to the open box condition required by `s31c_merTube4D_of_3D`:
  let B_box : Set (Euc 3) := {q : Euc 3 | -(1 / 2 : ℝ) < q 0 ∧ q 0 < Real.pi ∧ |q 1| < 1 / 2 ∧ 1 / 2 < q 2 ∧ q 2 < 2}
  have hBbox_open : IsOpen B_box :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))))
  let U_3 : Set (Euc 3) := {p : Euc 3 | |p 2| < 3 / 2} ∩ G ⁻¹' B_box
  have hU3_open' : IsOpen U_3 := hU3_open.inter (hBbox_open.preimage hG_cd.continuous)
  have hU3_sub : {p : Euc 3 | (1 : ℝ) ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := fun p hp => by
    have hm := hG_mem p hp.1 hp.2.1 hp.2.2
    have hp2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp.2.2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    change |p 2| < 3 / 2 ∧ (-(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧ |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    exact ⟨by linarith [hp2a],
      ⟨by linarith [hm.1, hα1_lo, hα_lo], by linarith [hm.2.1, hδ_16, hα_hi],
       by linarith [hm.2.2.1, hδ_16], by linarith [hm.2.2.2.1, hδ_rbot], by linarith [hm.2.2.2.2.1, hr_hi]⟩⟩
  have hLift := s31c_merTube4D_of_3D false 0 zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
    hU3_open' hU3_sub hG_cd.contDiffOn (fun p hp => hG_bij p hp.1)
    (fun p₁ hp₁ p₂ hp₂ h => hG_inj hp₁.2.2 hp₂.2.2 h) (fun p hp => hp.2)
    (lam := fun _ => 0) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ := hLift
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
      (g 2) • s31cCircleIso false 0 0 (‖u‖⁻¹ • u)))
  let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  refine ⟨U_4, Φ, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 : toP3 (handleToEuc4 q.1) = WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    have hτ1 : a_lin + b_lin * 1 = L_q + L_pre := by rw [hτ_val]; ring
    have hhi1 := hhi_q (L_q + L_pre) (by linarith)
    dsimp only [Φ]
    rw [hp3, show (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 from by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
      hu1, inv_one, one_smul, s31cCircleIso_zero]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · change (α_ex - α_q L_q) + 1 * (α_q (a_lin + b_lin * 1) - δ_1 * (s_α * q.1.2.1 1) * Real.sin (θ_q (a_lin + b_lin * 1))) =
          α_ex + δ_1 * (-s_α * q.1.2.1 1)
        rw [hτ1, hhi1.1, Real.sin_pi_div_two, hhi1.2.1]; ring
      · change 0 + δ_1 * q.1.2.1 0 = 0 + δ_1 * q.1.2.1 0; rfl
    · dsimp only; congr 1
      change (r_end - r_q L_q - L_pre) + (r_q (a_lin + b_lin * 1) + δ_1 * (s_α * q.1.2.1 1) * Real.cos (θ_q (a_lin + b_lin * 1))) = r_end
      rw [hτ1, hhi1.1, Real.cos_pi_div_two, hhi1.2.2]; ring
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hp3 : toP3 (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32]
    have hτ2 : a_lin + b_lin * (3 / 2) = -L_post := by rw [hτ_val]; dsimp only [L_tot]; ring
    have hlo2 := hlo_q (-L_post) (by linarith)
    dsimp only [Φ]
    rw [hp3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, s31cCircleIso_zero]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · change (α_ex - α_q L_q) + 1 * (α_q (a_lin + b_lin * (3 / 2)) - δ_1 * (s_α * q.1.2.1 1) * Real.sin (θ_q (a_lin + b_lin * (3 / 2)))) = α_1
        rw [hτ2, hlo2.1, Real.sin_zero, hlo2.2.1]; dsimp only [α_1]; ring
      · change 0 + δ_1 * q.1.2.1 0 = δ_1 * q.1.2.1 0; ring
    · dsimp only; congr 1
      change (r_end - r_q L_q - L_pre) + (r_q (a_lin + b_lin * (3 / 2)) + δ_1 * (s_α * q.1.2.1 1) * Real.cos (θ_q (a_lin + b_lin * (3 / 2)))) =
        r_bot + s_α * δ_1 * q.1.2.1 1
      rw [hτ2, hlo2.1, Real.cos_zero, hlo2.2.2]; dsimp only [r_bot]; ring
  · intro z hz
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hw_sq : ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
    have hm := hG_mem (toP3 z) hz.1 hz.2.1 hw_sq
    refine ⟨(G (toP3 z)) 0, (G (toP3 z)) 1, (G (toP3 z)) 2, ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'], ?_,
      hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
    dsimp only [Φ]; rw [s31cCircleIso_zero]

/-- **Torus Glide-and-Rise Model (`cdx25p1_torusGlideMid_model`)**:
Lower-triangular shear gliding in `-α` from `α_1` to `α_2`, shifting `ψ` from `0` to `φ_star`,
and rising from `r_bot` to `r_shelf` ONLY inside `[α_lo_rise, α_hi_rise]`! -/
theorem cdx25p1_torusGlideMid_model
    {α_1 α_2 α_lo_rise α_hi_rise φ_star r_bot r_shelf δ_ψ_1 δ_ψ_2 δ_r_1 δ_r_2 s_α : ℝ}
    (hs : s_α = 1 ∨ s_α = -1)
    (hα2 : 0 < α_2) (hα_lo : α_2 < α_lo_rise) (hα_mid : α_lo_rise < α_hi_rise)
    (hα_hi : α_hi_rise < α_1) (hα1_pi : α_1 < Real.pi)
    (hφ_bd : |φ_star| + max δ_ψ_1 δ_ψ_2 < 1 / 2)
    (hr_lo : 1 < r_bot - max δ_r_1 δ_r_2) (hr_le : r_bot ≤ r_shelf)
    (hr_hi : r_shelf + max δ_r_1 δ_r_2 < 2)
    (hδψ1 : 0 < δ_ψ_1) (hδψ2 : 0 < δ_ψ_2) (hδr1 : 0 < δ_r_1) (hδr2 : 0 < δ_r_2) :
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) =
          s31cMerTubeChart4D false
            (euc2ProdToEuc4 (WithLp.toLp 2 ![α_1, δ_ψ_1 * q.1.2.1 0],
              (r_bot + s_α * δ_r_1 * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false
            (euc2ProdToEuc4 (WithLp.toLp 2 ![α_2, φ_star + δ_ψ_2 * q.1.2.1 0],
              (r_shelf + s_α * δ_r_2 * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        ∃ α ψ r : ℝ, ∃ u : Euc 2, ‖u‖ = 1 ∧
          Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • u)) ∧
          α_2 ≤ α ∧ α ≤ α_1 ∧
          (1 < ‖(euc4ToEuc2Prod z).1‖ → α < α_1) ∧
          (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → α_2 < α) ∧
          |ψ| ≤ |φ_star| + max δ_ψ_1 δ_ψ_2 ∧
          r_bot - max δ_r_1 δ_r_2 ≤ r ∧ r ≤ r_shelf + max δ_r_1 δ_r_2 ∧
          (α_hi_rise ≤ α → |ψ| ≤ δ_ψ_1 ∧ r ≤ r_bot + δ_r_1) ∧
          (α ≤ α_lo_rise → |ψ - φ_star| ≤ δ_ψ_2 ∧ r_shelf - δ_r_2 ≤ r)) := by
  have hsne : s_α ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsabs : |s_α| = 1 := by rcases hs with rfl | rfl <;> simp
  let lam : ℝ → ℝ := fun s => 2 * (s - 1)
  let α_f : ℝ → ℝ := fun s => α_1 - lam s * (α_1 - α_2)
  let st_rise : ℝ → ℝ := fun s => Real.smoothTransition ((α_hi_rise - α_f s) / (α_hi_rise - α_lo_rise))
  let wψ : ℝ → ℝ := fun s => (1 - st_rise s) * δ_ψ_1 + st_rise s * δ_ψ_2
  let wr : ℝ → ℝ := fun s => (1 - st_rise s) * δ_r_1 + st_rise s * δ_r_2
  let ψ_c : ℝ → ℝ := fun s => st_rise s * φ_star
  let r_c : ℝ → ℝ := fun s => r_bot + st_rise s * (r_shelf - r_bot)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![α_f (p 0), ψ_c (p 0) + wψ (p 0) * p 1, r_c (p 0) + s_α * wr (p 0) * p 2]
  have hst_bd : ∀ s : ℝ, 0 ≤ st_rise s ∧ st_rise s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hwψ_pos : ∀ s : ℝ, 0 < wψ s := fun s => by
    have ⟨h0, h1⟩ := hst_bd s
    have hlo : min δ_ψ_1 δ_ψ_2 ≤ wψ s := by
      dsimp only [wψ]
      linarith [mul_le_mul_of_nonneg_left (min_le_left δ_ψ_1 δ_ψ_2) (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left (min_le_right δ_ψ_1 δ_ψ_2) h0]
    exact (lt_min hδψ1 hδψ2).trans_le hlo
  have hwr_pos : ∀ s : ℝ, 0 < wr s := fun s => by
    have ⟨h0, h1⟩ := hst_bd s
    have hlo : min δ_r_1 δ_r_2 ≤ wr s := by
      dsimp only [wr]
      linarith [mul_le_mul_of_nonneg_left (min_le_left δ_r_1 δ_r_2) (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left (min_le_right δ_r_1 δ_r_2) h0]
    exact (lt_min hδr1 hδr2).trans_le hlo
  have hwψ_le : ∀ s : ℝ, wψ s ≤ max δ_ψ_1 δ_ψ_2 := fun s => by
    have ⟨h0, h1⟩ := hst_bd s
    dsimp only [wψ]; nlinarith [le_max_left δ_ψ_1 δ_ψ_2, le_max_right δ_ψ_1 δ_ψ_2]
  have hwr_le : ∀ s : ℝ, wr s ≤ max δ_r_1 δ_r_2 := fun s => by
    have ⟨h0, h1⟩ := hst_bd s
    dsimp only [wr]; nlinarith [le_max_left δ_r_1 δ_r_2, le_max_right δ_r_1 δ_r_2]
  have hlam_cd : ContDiff ℝ ∞ lam := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hαf_cd : ContDiff ℝ ∞ α_f := contDiff_const.sub (hlam_cd.mul contDiff_const)
  have hst_cd : ContDiff ℝ ∞ st_rise :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hαf_cd).div_const _)
  have hwψ_cd : ContDiff ℝ ∞ wψ := ((contDiff_const.sub hst_cd).mul contDiff_const).add (hst_cd.mul contDiff_const)
  have hwr_cd : ContDiff ℝ ∞ wr := ((contDiff_const.sub hst_cd).mul contDiff_const).add (hst_cd.mul contDiff_const)
  have hψc_cd : ContDiff ℝ ∞ ψ_c := hst_cd.mul contDiff_const
  have hrc_cd : ContDiff ℝ ∞ r_c := contDiff_const.add (hst_cd.mul contDiff_const)
  have hG_cd : ContDiff ℝ ∞ G :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hαf_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      · exact (hψc_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
          ((hwψ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
      · exact (hrc_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
          ((contDiff_const.mul (hwr_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).mul
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  -- Lower-triangular bijectivity of `fderiv ℝ G p` for ALL `p : Euc 3`:
  have hG_bij : ∀ p : Euc 3, Function.Bijective (fderiv ℝ G p) := fun p => by
    suffices hinj : Function.Injective (fderiv ℝ G p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hGd := (hG_cd.differentiable (by simp) p).hasFDerivAt
    have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
        ((-2 * (α_1 - α_2)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
      have hEq : (fun x : Euc 3 => (G x) 0) = fun x => α_1 - 2 * (x 0 - 1) * (α_1 - α_2) := by
        funext x; rfl
      rw [hEq]
      have h1 := (hasFDerivAt_const α_1 p).sub
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.sub_const 1).const_mul 2).mul_const (α_1 - α_2))
      refine h1.congr_fderiv ?_; ext v; simp; ring
    rw [injective_iff_map_eq_zero]; intro h hh
    have hh0 : h 0 = 0 := by
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hGd).unique h0d
      have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
      simp only [ContinuousLinearMap.comp_apply, hh, map_zero, smul_apply, smul_eq_mul] at hval
      change (0 : ℝ) = (-2 * (α_1 - α_2)) * h 0 at hval
      exact (mul_eq_zero.mp hval.symm).resolve_left (by linarith)
    have hh1 : h 1 = 0 := by
      have h1d' : HasFDerivAt (fun x : Euc 3 => ψ_c (x 0) + wψ (x 0) * x 1)
          ((deriv ψ_c (p 0) + deriv wψ (p 0) * p 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            wψ (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) p := by
        have hψ' : HasFDerivAt (fun x : Euc 3 => ψ_c (x 0))
            (deriv ψ_c (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          have := ((hψc_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          exact this.congr_fderiv (by ext v; simp [mul_comm])
        have hw' : HasFDerivAt (fun x : Euc 3 => wψ (x 0))
            (deriv wψ (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          have := ((hwψ_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          exact this.congr_fderiv (by ext v; simp [mul_comm])
        refine (hψ'.add (hw'.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt)).congr_fderiv ?_
        ext v; simp [mul_comm]; ring
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p hGd).unique h1d'
      have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
      simp only [ContinuousLinearMap.comp_apply, hh, map_zero, add_apply, smul_apply, smul_eq_mul] at hval
      change (0 : ℝ) = (deriv ψ_c (p 0) + deriv wψ (p 0) * p 1) * h 0 + wψ (p 0) * h 1 at hval
      rw [hh0, mul_zero, zero_add] at hval
      exact (mul_eq_zero.mp hval.symm).resolve_left (hwψ_pos (p 0)).ne'
    have hh2 : h 2 = 0 := by
      have h2d' : HasFDerivAt (fun x : Euc 3 => r_c (x 0) + s_α * wr (x 0) * x 2)
          ((deriv r_c (p 0) + s_α * deriv wr (p 0) * p 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            (s_α * wr (p 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
        have hr' : HasFDerivAt (fun x : Euc 3 => r_c (x 0))
            (deriv r_c (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          have := ((hrc_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          exact this.congr_fderiv (by ext v; simp [mul_comm])
        have hw' : HasFDerivAt (fun x : Euc 3 => s_α * wr (x 0))
            ((s_α * deriv wr (p 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          have := (((hwr_cd.differentiable (by simp) (p 0)).hasDerivAt).const_mul s_α).comp_hasFDerivAt p
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          exact this.congr_fderiv (by ext v; simp [mul_comm])
        refine (hr'.add (hw'.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt)).congr_fderiv ?_
        ext v; simp [mul_comm]; ring
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hGd).unique h2d'
      have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
      simp only [ContinuousLinearMap.comp_apply, hh, map_zero, add_apply, smul_apply, smul_eq_mul] at hval
      change (0 : ℝ) = (deriv r_c (p 0) + s_α * deriv wr (p 0) * p 2) * h 0 + (s_α * wr (p 0)) * h 2 at hval
      rw [hh0, mul_zero, zero_add] at hval
      exact (mul_eq_zero.mp hval.symm).resolve_left (mul_ne_zero hsne (hwr_pos (p 0)).ne')
    ext i; fin_cases i <;> assumption
  have hG_inj : Function.Injective G := fun p₁ p₂ hEq => by
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G, α_f, lam] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have hp0 : p₁ 0 = p₂ 0 := by nlinarith [hα_lo, hα_mid, hα_hi]
    rw [hp0] at h1 h2
    have hp1 : p₁ 1 = p₂ 1 := mul_left_cancel₀ (hwψ_pos (p₂ 0)).ne' (add_left_cancel h1)
    have hp2 : p₁ 2 = p₂ 2 := mul_left_cancel₀ (mul_ne_zero hsne (hwr_pos (p₂ 0)).ne') (add_left_cancel h2)
    ext i; fin_cases i <;> assumption
  let B_box : Set (Euc 3) := {q : Euc 3 | -(1 / 2 : ℝ) < q 0 ∧ q 0 < Real.pi ∧ |q 1| < 1 / 2 ∧ 1 / 2 < q 2 ∧ q 2 < 2}
  have hBbox_open : IsOpen B_box :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))))
  let U_3 : Set (Euc 3) := G ⁻¹' B_box
  have hU3_open : IsOpen U_3 := hBbox_open.preimage hG_cd.continuous
  have hG_bds : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      α_2 ≤ (G p) 0 ∧ (G p) 0 ≤ α_1 ∧
      (1 < p 0 → (G p) 0 < α_1) ∧ (p 0 < 3 / 2 → α_2 < (G p) 0) ∧
      |(G p) 1| ≤ |φ_star| + max δ_ψ_1 δ_ψ_2 ∧
      r_bot - max δ_r_1 δ_r_2 ≤ (G p) 2 ∧ (G p) 2 ≤ r_shelf + max δ_r_1 δ_r_2 ∧
      (α_hi_rise ≤ (G p) 0 → |(G p) 1| ≤ δ_ψ_1 ∧ (G p) 2 ≤ r_bot + δ_r_1) ∧
      ((G p) 0 ≤ α_lo_rise → |(G p) 1 - φ_star| ≤ δ_ψ_2 ∧ r_shelf - δ_r_2 ≤ (G p) 2) := fun p hp0 hp1 hp2 => by
    have hp1a : |p 1| ≤ 1 := by
      have : (p 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 2), hp2]
      nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
    have hp2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    have ⟨hsr0, hsr1⟩ := hst_bd (p 0)
    have hwr_abs : |s_α * wr (p 0) * p 2| ≤ max δ_r_1 δ_r_2 := by
      rw [abs_mul, abs_mul, hsabs, one_mul, abs_of_pos (hwr_pos _)]
      exact (mul_le_of_le_one_right (hwr_pos _).le hp2a).trans (hwr_le _)
    have hwψ_abs : |wψ (p 0) * p 1| ≤ max δ_ψ_1 δ_ψ_2 := by
      rw [abs_mul, abs_of_pos (hwψ_pos _)]
      exact (mul_le_of_le_one_right (hwψ_pos _).le hp1a).trans (hwψ_le _)
    have hψc_abs : |ψ_c (p 0)| ≤ |φ_star| := by
      dsimp only [ψ_c]; rw [abs_mul, abs_of_nonneg hsr0]
      exact mul_le_of_le_one_left (abs_nonneg _) hsr1
    refine ⟨by change α_2 ≤ α_f (p 0); dsimp only [α_f, lam]; nlinarith,
      by change α_f (p 0) ≤ α_1; dsimp only [α_f, lam]; nlinarith,
      fun h => by change α_f (p 0) < α_1; dsimp only [α_f, lam]; nlinarith,
      fun h => by change α_2 < α_f (p 0); dsimp only [α_f, lam]; nlinarith,
      by change |ψ_c (p 0) + wψ (p 0) * p 1| ≤ _; exact (abs_add_le _ _).trans (add_le_add hψc_abs hwψ_abs),
      by change _ ≤ r_c (p 0) + s_α * wr (p 0) * p 2; dsimp only [r_c]; nlinarith [(abs_le.mp hwr_abs).1, hsr0, hr_le],
      by change r_c (p 0) + s_α * wr (p 0) * p 2 ≤ _; dsimp only [r_c]; nlinarith [(abs_le.mp hwr_abs).2, hsr1, hr_le],
      fun hhi => by
        have h0 : st_rise (p 0) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by change α_hi_rise ≤ α_f (p 0) at hhi; linarith) (by linarith))
        refine ⟨?_, ?_⟩
        · change |ψ_c (p 0) + wψ (p 0) * p 1| ≤ δ_ψ_1
          dsimp only [ψ_c, wψ]; simp only [h0, zero_mul, sub_zero, one_mul, zero_add, add_zero]
          rw [abs_mul, abs_of_pos hδψ1]
          exact mul_le_of_le_one_right hδψ1.le hp1a
        · change r_c (p 0) + s_α * wr (p 0) * p 2 ≤ r_bot + δ_r_1
          dsimp only [r_c, wr]; simp only [h0, zero_mul, sub_zero, one_mul, add_zero]
          have : |s_α * δ_r_1 * p 2| ≤ δ_r_1 := by
            rw [abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hδr1]; exact mul_le_of_le_one_right hδr1.le hp2a
          linarith [(abs_le.mp this).2],
      fun hlo => by
        have h1 : st_rise (p 0) = 1 :=
          Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by change α_f (p 0) ≤ α_lo_rise at hlo; linarith))
        refine ⟨?_, ?_⟩
        · change |ψ_c (p 0) + wψ (p 0) * p 1 - φ_star| ≤ δ_ψ_2
          dsimp only [ψ_c, wψ]; simp only [h1, one_mul, sub_self, zero_mul, zero_add, add_sub_cancel_left]
          rw [abs_mul, abs_of_pos hδψ2]
          exact mul_le_of_le_one_right hδψ2.le hp1a
        · change r_shelf - δ_r_2 ≤ r_c (p 0) + s_α * wr (p 0) * p 2
          dsimp only [r_c, wr]; simp only [h1, one_mul, sub_self, zero_mul, zero_add, add_sub_cancel]
          have : |s_α * δ_r_2 * p 2| ≤ δ_r_2 := by
            rw [abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hδr2]; exact mul_le_of_le_one_right hδr2.le hp2a
          linarith [(abs_le.mp this).1]⟩
  have hU3_sub : {p : Euc 3 | (1 : ℝ) ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := fun p hp => by
    have hm := hG_bds p hp.1 hp.2.1 hp.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hLift := s31c_merTube4D_of_3D false 0 zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
    hU3_open hU3_sub hG_cd.contDiffOn (fun p _ => hG_bij p) (hG_inj.injOn) (fun _ hp => hp)
    (lam := fun _ => 0) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ := hLift
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
      (g 2) • s31cCircleIso false 0 0 (‖u‖⁻¹ • u)))
  let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  refine ⟨U_4, Φ, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 : toP3 (handleToEuc4 q.1) = WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    have hl0 : lam 1 = 0 := by simp [lam]
    have hα1 : α_f 1 = α_1 := by simp [α_f, hl0]
    have hsr0 : st_rise 1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by rw [hα1]; linarith) (by linarith))
    dsimp only [Φ]
    rw [hp3, show (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 from by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
      hu1, inv_one, one_smul, s31cCircleIso_zero]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · change α_f 1 = α_1; exact hα1
      · change ψ_c 1 + wψ 1 * q.1.2.1 0 = δ_ψ_1 * q.1.2.1 0
        dsimp only [ψ_c, wψ]; rw [hsr0]; ring
    · dsimp only; congr 1
      change r_c 1 + s_α * wr 1 * q.1.2.1 1 = r_bot + s_α * δ_r_1 * q.1.2.1 1
      dsimp only [r_c, wr]; rw [hsr0]; ring
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hp3 : toP3 (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32]
    have hl1 : lam (3 / 2) = 1 := by norm_num [lam]
    have hα2' : α_f (3 / 2) = α_2 := by simp [α_f, hl1]
    have hsr1 : st_rise (3 / 2) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by rw [hα2']; linarith))
    dsimp only [Φ]
    rw [hp3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, s31cCircleIso_zero]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · change α_f (3 / 2) = α_2; exact hα2'
      · change ψ_c (3 / 2) + wψ (3 / 2) * q.1.2.1 0 = φ_star + δ_ψ_2 * q.1.2.1 0
        dsimp only [ψ_c, wψ]; rw [hsr1]; ring
    · dsimp only; congr 1
      change r_c (3 / 2) + s_α * wr (3 / 2) * q.1.2.1 1 = r_shelf + s_α * δ_r_2 * q.1.2.1 1
      dsimp only [r_c, wr]; rw [hsr1]; ring
  · intro z hz
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hw_sq : ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
    have hm := hG_bds (toP3 z) hz.1 hz.2.1 hw_sq
    refine ⟨(G (toP3 z)) 0, (G (toP3 z)) 1, (G (toP3 z)) 2, ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'], ?_,
      hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
    dsimp only [Φ]; rw [s31cCircleIso_zero]

/-- **Torus Turn 4 Model (`cdx25p1_torusTurn4_model`)**:
`-α → +r` quarter-turn 4D annulus from `(α_2, φ_star, r_shelf)` to horizontal face
`(τ_star + s_α * δ_4 * w₁, φ_star + δ_ψ * w₀, r_lo)`, with `α < α_2` on `{1 < ‖u‖}`
and `r < r_lo` on `{‖u‖ < 3/2}`. -/
theorem cdx25p1_torusTurn4_model
    {τ_star φ_star r_shelf r_lo L_pre4 L_4 s_α : ℝ}
    (hs : s_α = 1 ∨ s_α = -1)
    (hLpre : 0 < L_pre4) (hL4 : 0 < L_4)
    (hL4_r : L_4 < (r_lo - r_shelf) / 2)
    (hτ_lo : 0 < τ_star) (hτ_hi : τ_star + L_4 + L_pre4 < 1 / 4)
    (hr_lo : 1 < r_shelf) (hr_hi : r_lo < 3 / 2) (hφ_bd : |φ_star| < 1 / 4) :
    ∃ (α_2 δ_4_max : ℝ),
      τ_star + L_pre4 ≤ α_2 ∧ α_2 ≤ τ_star + L_4 + L_pre4 ∧
      0 < δ_4_max ∧
      ∀ {δ_4 δ_ψ : ℝ}, 0 < δ_4 → δ_4 ≤ δ_4_max → 0 < δ_ψ → δ_ψ ≤ 1 / 16 →
        ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
          IsOpen U ∧ cdx25B_annulus ⊆ U ∧
          ContDiffOn ℝ ∞ Φ U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
          Set.InjOn Φ cdx25B_annulus ∧
          (∀ q : attachingRegion,
            Φ (handleToEuc4 q.1) =
              s31cMerTubeChart4D false
                (euc2ProdToEuc4 (WithLp.toLp 2 ![α_2, φ_star + δ_ψ * q.1.2.1 0],
                  (r_shelf + s_α * δ_4 * q.1.2.1 1) • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              s31cMerTubeChart4D false
                (euc2ProdToEuc4 (WithLp.toLp 2 ![τ_star + s_α * δ_4 * q.1.2.1 1, φ_star + δ_ψ * q.1.2.1 0],
                  r_lo • q.1.1.1))) ∧
          (∀ z ∈ cdx25B_annulus,
            ∃ α ψ r : ℝ, ∃ u : Euc 2, ‖u‖ = 1 ∧
              Φ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • u)) ∧
              τ_star - δ_4 ≤ α ∧ α ≤ α_2 ∧
              |ψ - φ_star| ≤ δ_ψ ∧
              r_shelf - δ_4 ≤ r ∧ r ≤ r_lo ∧
              (1 < ‖(euc4ToEuc2Prod z).1‖ → α < α_2) ∧
              (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → r < r_lo)) := by
  obtain ⟨M_q, hMq0, hθ_cd, hα_cd, hr_cd, _, hθ_bd, hα_d, hr_d, hlo_q, hhi_q, hα_end, hr_end, hTube⟩ :=
    s31c_quarter_turn_2d 0 0 0 hL4
  let θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - 0) / L_4)
  let α_q : ℝ → ℝ := fun t => 0 + ∫ s in (0 : ℝ)..t, Real.cos (θ_q s)
  let r_q : ℝ → ℝ := fun t => 0 + ∫ s in (0 : ℝ)..t, Real.sin (θ_q s)
  change ∀ t, t ≤ 0 → θ_q t = 0 ∧ α_q t = 0 + (t - 0) ∧ r_q t = 0 at hlo_q
  change ∀ t, 0 + L_4 ≤ t → θ_q t = Real.pi / 2 ∧ α_q t = α_q (0 + L_4) ∧
    r_q t = r_q (0 + L_4) + (t - (0 + L_4)) at hhi_q
  change 0 ≤ α_q (0 + L_4) ∧ α_q (0 + L_4) ≤ 0 + L_4 at hα_end
  change 0 ≤ r_q (0 + L_4) ∧ r_q (0 + L_4) ≤ 0 + L_4 at hr_end
  simp only [zero_add, sub_zero] at hlo_q hhi_q hα_end hr_end
  let α_2 : ℝ := τ_star + α_q L_4 + L_pre4
  let L_post4 : ℝ := r_lo - r_shelf - r_q L_4
  have hLpost4 : 0 < L_post4 := by dsimp only [L_post4]; linarith [hr_end.2]
  let δ_max : ℝ := min (1 / (4 * M_q))
    (min (min (L_pre4 / 2) (L_post4 / 2)) (min (min (r_shelf - 1) (τ_star / 2)) (1 / 16)))
  have hδmax0 : 0 < δ_max :=
    lt_min (by positivity) (lt_min (lt_min (half_pos hLpre) (half_pos hLpost4))
      (lt_min (lt_min (by linarith) (half_pos hτ_lo)) (by norm_num)))
  refine ⟨α_2, δ_max, by dsimp only [α_2]; linarith [hα_end.1], by dsimp only [α_2]; linarith [hα_end.2], hδmax0, ?_⟩
  intro δ_4 δ_ψ hδ4 hδ4_le hδψ hδψ_le
  have hδ_Mq : δ_4 ≤ 1 / (4 * M_q) := hδ4_le.trans (min_le_left _ _)
  have hδ_Lpre : δ_4 ≤ L_pre4 / 2 := hδ4_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_Lpost : δ_4 ≤ L_post4 / 2 := hδ4_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_rshelf : δ_4 ≤ r_shelf - 1 := hδ4_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hδ_τ : δ_4 ≤ τ_star / 2 := hδ4_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨hFq_cd, hFq_bij, hFq_inj, _⟩ := hTube hδ4 hδ_Mq
  let F_q : Euc 2 → Euc 2 := fun p =>
    WithLp.toLp 2 ![α_q (p 0) - δ_4 * p 1 * Real.sin (θ_q (p 0)),
                    r_q (p 0) + δ_4 * p 1 * Real.cos (θ_q (p 0))]
  let L_tot : ℝ := L_pre4 + L_4 + L_post4
  have hLtot : 0 < L_tot := by dsimp only [L_tot]; linarith
  let a_lin : ℝ := -L_pre4 - 2 * L_tot
  let b_lin : ℝ := 2 * L_tot
  have hτ_val : ∀ s : ℝ, a_lin + b_lin * s = -L_pre4 + 2 * (s - 1) * L_tot := fun s => by
    dsimp only [a_lin, b_lin]; ring
  let G : Euc 3 → Euc 3 := fun p =>
    let q := F_q (WithLp.toLp 2 ![a_lin + b_lin * p 0, s_α * p 2])
    WithLp.toLp 2 ![(τ_star + α_q L_4) + (-1) * q 0, φ_star + δ_ψ * p 1, r_shelf + q 1]
  have hsne : s_α ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsabs : |s_α| = 1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨hU3_open, hG_cd, hG_bij, hG_inj⟩ :=
    cdx25p1_lift2D_to_3D_regular (c₀ := τ_star + α_q L_4) (σ₀ := -1) (ψ₀ := φ_star) (δ_ψ := δ_ψ)
      (c₂ := r_shelf) (a := a_lin) (b := b_lin) (s_α := s_α)
      (by norm_num) hδψ.ne' (by dsimp only [b_lin]; linarith) hsne hFq_cd hFq_bij hFq_inj hsabs
  have hαq_mono : Monotone α_q := monotone_of_deriv_nonneg (hα_cd.differentiable (by simp)) fun t => by
    rw [(hα_d t).deriv]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_bd t).1, Real.pi_pos], (hθ_bd t).2⟩
  have hrq_mono : Monotone r_q := monotone_of_deriv_nonneg (hr_cd.differentiable (by simp)) fun t => by
    rw [(hr_d t).deriv]; exact Real.sin_nonneg_of_mem_Icc ⟨(hθ_bd t).1, by linarith [(hθ_bd t).2, Real.pi_pos]⟩
  have hG_mem : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      τ_star - δ_4 ≤ (G p) 0 ∧ (G p) 0 ≤ α_2 ∧ |(G p) 1 - φ_star| ≤ δ_ψ ∧
      r_shelf - δ_4 ≤ (G p) 2 ∧ (G p) 2 ≤ r_lo ∧
      (1 < p 0 → (G p) 0 < α_2) ∧ (p 0 < 3 / 2 → (G p) 2 < r_lo) := fun p hp0 hp1 hp2 => by
    let τ := a_lin + b_lin * p 0
    have hτ_lo : -L_pre4 ≤ τ := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
    have hτ_hi : τ ≤ L_4 + L_post4 := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
    have hp1a : |p 1| ≤ 1 := by
      have : (p 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 2), hp2]
      nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
    have hp2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    have hu1 : |s_α * p 2| ≤ 1 := by rw [abs_mul, hsabs, one_mul]; exact hp2a
    have hsin : |δ_4 * (s_α * p 2) * Real.sin (θ_q τ)| ≤ δ_4 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ4]
      exact (mul_le_of_le_one_right (mul_nonneg hδ4.le (abs_nonneg _)) (Real.abs_sin_le_one _)).trans
        (mul_le_of_le_one_right hδ4.le hu1)
    have hcos : |δ_4 * (s_α * p 2) * Real.cos (θ_q τ)| ≤ δ_4 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ4]
      exact (mul_le_of_le_one_right (mul_nonneg hδ4.le (abs_nonneg _)) (Real.abs_cos_le_one _)).trans
        (mul_le_of_le_one_right hδ4.le hu1)
    have hG0 : (G p) 0 = (τ_star + α_q L_4) - (α_q τ - δ_4 * (s_α * p 2) * Real.sin (θ_q τ)) := by
      simp [G, F_q, τ]; ring
    have hG1 : (G p) 1 - φ_star = δ_ψ * p 1 := by simp [G]
    have hG2 : (G p) 2 = r_shelf + (r_q τ + δ_4 * (s_α * p 2) * Real.cos (θ_q τ)) := by
      simp [G, F_q, τ]
    have hαq_hi : α_q τ ≤ α_q L_4 := by
      by_cases hle : τ ≤ L_4
      · exact hαq_mono hle
      · rw [(hhi_q τ (by linarith)).2.1]
    have hαq_ge0 : 0 ≤ τ → 0 ≤ α_q τ := fun h => by
      have h0 : α_q 0 = 0 := (hlo_q 0 le_rfl).2.1
      exact h0 ▸ hαq_mono h
    have hrq_lo : 0 ≤ r_q τ := by
      have h0 : r_q 0 = 0 := (hlo_q 0 le_rfl).2.2
      by_cases h0' : τ ≤ 0
      · rw [(hlo_q τ h0').2.2]
      · exact h0 ▸ hrq_mono (le_of_not_ge h0')
    refine ⟨by rw [hG0]; linarith [(abs_le.mp hsin).1], ?_,
      by rw [hG1, abs_mul, abs_of_pos hδψ]; exact mul_le_of_le_one_right hδψ.le hp1a,
      by rw [hG2]; linarith [(abs_le.mp hcos).1], ?_, ?_, ?_⟩
    · rw [hG0]; by_cases h0' : τ ≤ 0
      · rw [(hlo_q τ h0').1, Real.sin_zero, mul_zero, sub_zero, (hlo_q τ h0').2.1]
        dsimp only [α_2]; linarith
      · have h0 := hαq_ge0 (le_of_not_ge h0')
        dsimp only [α_2]; linarith [(abs_le.mp hsin).2, hδ_Lpre]
    · rw [hG2]; by_cases hle : L_4 ≤ τ
      · rw [(hhi_q τ hle).1, Real.cos_pi_div_two, mul_zero, add_zero, (hhi_q τ hle).2.2]
        dsimp only [L_post4] at *; linarith
      · have h1 := hrq_mono (le_of_not_ge hle)
        dsimp only [L_post4] at *; linarith [(abs_le.mp hcos).2, hδ_Lpost]
    · intro hgt
      have hτ_gt : -L_pre4 < τ := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
      rw [hG0]; by_cases h0' : τ ≤ 0
      · rw [(hlo_q τ h0').1, Real.sin_zero, mul_zero, sub_zero, (hlo_q τ h0').2.1]
        dsimp only [α_2]; linarith
      · have h0 := hαq_ge0 (le_of_not_ge h0')
        dsimp only [α_2]; linarith [(abs_le.mp hsin).2, hδ_Lpre]
    · intro hlt
      have hτ_lt : τ < L_4 + L_post4 := by dsimp only [τ]; rw [hτ_val]; dsimp only [L_tot]; nlinarith
      rw [hG2]; by_cases hle : L_4 ≤ τ
      · rw [(hhi_q τ hle).1, Real.cos_pi_div_two, mul_zero, add_zero, (hhi_q τ hle).2.2]
        dsimp only [L_post4] at *; linarith
      · have h1 := hrq_mono (le_of_not_ge hle)
        dsimp only [L_post4] at *; linarith [(abs_le.mp hcos).2, hδ_Lpost]
  let B_box : Set (Euc 3) := {q : Euc 3 | -(1 / 2 : ℝ) < q 0 ∧ q 0 < Real.pi ∧ |q 1| < 1 / 2 ∧ 1 / 2 < q 2 ∧ q 2 < 2}
  have hBbox_open : IsOpen B_box :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))))
  let U_3 : Set (Euc 3) := {p : Euc 3 | |p 2| < 3 / 2} ∩ G ⁻¹' B_box
  have hU3_open' : IsOpen U_3 := hU3_open.inter (hBbox_open.preimage hG_cd.continuous)
  have hU3_sub : {p : Euc 3 | (1 : ℝ) ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := fun p hp => by
    have hm := hG_mem p hp.1 hp.2.1 hp.2.2
    have hp2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp.2.2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    have hψ_abs : |(G p) 1| < 1 / 2 := by
      have := abs_add_le ((G p) 1 - φ_star) φ_star
      rw [sub_add_cancel] at this; linarith
    change |p 2| < 3 / 2 ∧ (-(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧ |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    exact ⟨by linarith [hp2a],
      ⟨by linarith [hm.1, hδ_τ, hτ_lo], by linarith [hm.2.1, hτ_hi, hα_end.2, Real.pi_gt_three],
       hψ_abs, by linarith [hm.2.2.2.1, hδ_rshelf], by linarith [hm.2.2.2.2.1, hr_hi]⟩⟩
  have hLift := s31c_merTube4D_of_3D false 0 zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
    hU3_open' hU3_sub hG_cd.contDiffOn (fun p hp => hG_bij p hp.1)
    (fun p₁ hp₁ p₂ hp₂ h => hG_inj hp₁.2.2 hp₂.2.2 h) (fun p hp => hp.2)
    (lam := fun _ => 0) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ := hLift
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
      (g 2) • s31cCircleIso false 0 0 (‖u‖⁻¹ • u)))
  let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  refine ⟨U_4, Φ, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 : toP3 (handleToEuc4 q.1) = WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    have hτ1 : a_lin + b_lin * 1 = -L_pre4 := by rw [hτ_val]; ring
    have hlo1 := hlo_q (-L_pre4) (by linarith)
    dsimp only [Φ]
    rw [hp3, show (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 from by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
      hu1, inv_one, one_smul, s31cCircleIso_zero]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · change (τ_star + α_q L_4) + (-1) * (α_q (a_lin + b_lin * 1) - δ_4 * (s_α * q.1.2.1 1) * Real.sin (θ_q (a_lin + b_lin * 1))) = α_2
        rw [hτ1, hlo1.1, Real.sin_zero, hlo1.2.1]; dsimp only [α_2]; ring
      · change φ_star + δ_ψ * q.1.2.1 0 = φ_star + δ_ψ * q.1.2.1 0; rfl
    · dsimp only; congr 1
      change r_shelf + (r_q (a_lin + b_lin * 1) + δ_4 * (s_α * q.1.2.1 1) * Real.cos (θ_q (a_lin + b_lin * 1))) =
        r_shelf + s_α * δ_4 * q.1.2.1 1
      rw [hτ1, hlo1.1, Real.cos_zero, hlo1.2.2]; ring
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hp3 : toP3 (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32]
    have hτ2 : a_lin + b_lin * (3 / 2) = L_4 + L_post4 := by rw [hτ_val]; dsimp only [L_tot]; ring
    have hhi2 := hhi_q (L_4 + L_post4) (by linarith)
    dsimp only [Φ]
    rw [hp3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, s31cCircleIso_zero]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i
      · change (τ_star + α_q L_4) + (-1) * (α_q (a_lin + b_lin * (3 / 2)) - δ_4 * (s_α * q.1.2.1 1) * Real.sin (θ_q (a_lin + b_lin * (3 / 2)))) =
          τ_star + s_α * δ_4 * q.1.2.1 1
        rw [hτ2, hhi2.1, Real.sin_pi_div_two, hhi2.2.1]; ring
      · change φ_star + δ_ψ * q.1.2.1 0 = φ_star + δ_ψ * q.1.2.1 0; rfl
    · dsimp only; congr 1
      change r_shelf + (r_q (a_lin + b_lin * (3 / 2)) + δ_4 * (s_α * q.1.2.1 1) * Real.cos (θ_q (a_lin + b_lin * (3 / 2)))) = r_lo
      rw [hτ2, hhi2.1, Real.cos_pi_div_two, hhi2.2.2]; dsimp only [L_post4]; ring
  · intro z hz
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hw_sq : ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
    have hm := hG_mem (toP3 z) hz.1 hz.2.1 hw_sq
    refine ⟨(G (toP3 z)) 0, (G (toP3 z)) 1, (G (toP3 z)) 2, ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'], ?_,
      hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
    dsimp only [Φ]; rw [s31cCircleIso_zero]

/-- **Torus Tapered Ascent Model (`cdx25p1_torusAscent_model`)**:
Ascends from `(τ_star + s_α * δ_4 * w₁, φ_star + (σ/8) * w₀, 1 + μ/4)` at `‖u‖ = 1`
up to exact `cdxUltra25_widePinchedA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap (rotAngle2D ((1/8)*(σ • w) 0) torusAntiE0) u ((1+d) • rotAngle2D ((1/8)*(σ • w) 1) torusAntiE0))`
at `‖u‖ = 3/2`, staying strictly inside `cdxUltra25_radialTaperTwist '' cdxUltra25_radialDescentBand`,
with `‖torusThickInvV‖ > 1 + μ/4` on `{1 < ‖u‖}` and strict ellipse separation from the wide exit on `{‖u‖ < 3/2}`! -/
theorem cdx25p1_torusAscent_model
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 μ d σ δ_band : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1)
    (hμ : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0)
    (hd : 0 < d) (hd_le : d ≤ 1 / 16)
    (hσ : 0 < σ) (hσ_le : σ ≤ 1)
    (hσ_cos : (9 / 128 : ℝ) * σ ^ 2 * (1 + d) < d)
    (_hδ_band : 0 < δ_band)
    (hδ_α : (1 + d) * ε_t1 * ((1 / 8 : ℝ) * σ) ≤ δ_band)
    (hδ_ψ : (1 / 8 : ℝ) * σ ≤ δ_band)
    (hτ_bd : |τ_star| + δ_band < 1 / 2) (hφ_bd : |φ_star| + δ_band < 1 / 2)
    (sgn : Bool) :
    let s_α : ℝ := if sgn then 1 else -1
    let δ_4 : ℝ := (1 + d) * ε_t1 * ((1 / 8 : ℝ) * σ)
    let r_lo : ℝ := 1 + μ / 4
    let r_mid : ℝ := 1 + μ / 2
    ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContDiffOn ℝ ∞ Φ U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) =
          s31cMerTubeChart4D false
            (euc2ProdToEuc4 (WithLp.toLp 2 ![τ_star + s_α * δ_4 * q.1.2.1 1, φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0],
              r_lo • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          cdxUltra25_widePinchedA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 1) torusAntiE0))) ∧
      (∀ z ∈ cdx25B_annulus,
        ∃ z_pre ∈ cdxUltra25_radialDescentBand τ_star φ_star δ_band r_lo (1 + ε_s - ε_t0),
          Φ z = cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) r_lo r_mid z_pre ∧
          ‖torusThickInvV z_pre‖ < 1 + ε_s - ε_t0 ∧
          (1 < ‖(euc4ToEuc2Prod z).1‖ → r_lo < ‖torusThickInvV z_pre‖) ∧
          (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 →
            ∃ α : ℝ, |α - τ_star| ≤ δ_band ∧
              torusThickInvTheta z_pre = rotAngle2D α torusAntiE0 ∧
              ((α - τ_star) / ε_t1) ^ 2 + ((1 + ε_s - ‖torusThickInvV z_pre‖) / ε_t0) ^ 2 > (1 + d) ^ 2)) := by
  intro s_α δ_4 r_lo r_mid
  have hsne : s_α ≠ 0 := by cases sgn <;> norm_num [s_α]
  have hsabs : |s_α| = 1 := by cases sgn <;> simp [s_α]
  have hsq_sα : s_α ^ 2 = 1 := by cases sgn <;> norm_num [s_α]
  have hcos_pos : ∀ w1 : ℝ, |w1| ≤ 3 / 2 → 1 / 2 < Real.cos ((1 / 8 : ℝ) * σ * w1) := fun w1 hw1 => by
    have ha : |(1 / 8 : ℝ) * σ * w1| ≤ 3 / 16 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hσ]; nlinarith
    have hsq : ((1 / 8 : ℝ) * σ * w1) ^ 2 ≤ 9 / 256 := by
      have := mul_self_le_mul_self (abs_nonneg _) ha
      rw [← sq, sq_abs] at this; linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * σ * w1)
    linarith
  let r_end : ℝ → ℝ := fun w1 => 1 + ε_s - (1 + d) * ε_t0 * Real.cos ((1 / 8 : ℝ) * σ * w1)
  have her_gt : ∀ w1 : ℝ, |w1| ≤ 3 / 2 → r_mid < r_end w1 := fun w1 hw1 => by
    have hle1 : Real.cos ((1 / 8 : ℝ) * σ * w1) ≤ 1 := Real.cos_le_one _
    have heBound := hp.hεt0_le.trans hp.hεt1_le
    have hprod : (1 + d) * ε_t0 * Real.cos ((1 / 8 : ℝ) * σ * w1) ≤ (1 + d) * ε_t0 :=
      mul_le_of_le_one_right (mul_nonneg (by linarith) hp.hεt0_pos.le) hle1
    have h1d : (1 + d) * ε_t0 ≤ (17 / 16 : ℝ) * ε_t0 := by nlinarith [hd_le, hp.hεt0_pos]
    dsimp only [r_mid, r_end]
    linarith [hμ_le, hp.hεt0_pos, hp.hεs0, heBound, hprod, h1d]
  have her_lt_top : ∀ w1 : ℝ, |w1| ≤ 3 / 2 → r_end w1 < 1 + ε_s - ε_t0 := fun w1 hw1 => by
    have hx_abs : |(1 / 8 : ℝ) * σ * w1| ≤ (3 / 16 : ℝ) * σ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hσ]; nlinarith
    have hx_sq : ((1 / 8 : ℝ) * σ * w1) ^ 2 ≤ (9 / 256 : ℝ) * σ ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hx_abs
      rw [← sq, sq_abs] at this; linarith
    have hcos_ge : 1 - (9 / 512 : ℝ) * σ ^ 2 ≤ Real.cos ((1 / 8 : ℝ) * σ * w1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * σ * w1)
      linarith
    have hprod_gt : 1 < (1 + d) * Real.cos ((1 / 8 : ℝ) * σ * w1) := by
      have h1 : (1 + d) * (1 - (9 / 512 : ℝ) * σ ^ 2) ≤ (1 + d) * Real.cos ((1 / 8 : ℝ) * σ * w1) :=
        mul_le_mul_of_nonneg_left hcos_ge (by linarith)
      nlinarith [sq_nonneg σ]
    dsimp only [r_end]
    nlinarith [hp.hεt0_pos]
  let r_flat : ℝ := (r_lo + r_mid) / 2
  have hr_step : 0 < r_flat - r_lo := by dsimp only [r_flat, r_lo, r_mid]; linarith
  have hrend_flat : ∀ w1 : ℝ, |w1| ≤ 3 / 2 → 0 < r_end w1 - r_flat := fun w1 hw1 => by
    have := her_gt w1 hw1; dsimp only [r_flat, r_lo, r_mid] at *; linarith
  let χ₁ : ℝ → ℝ := fun s => Real.smoothTransition ((s - 17 / 16) / (1 / 8))
  let χ₂ : ℝ → ℝ := fun s => Real.smoothTransition ((s - 5 / 4) / (3 / 16))
  let lam : ℝ → ℝ := fun s => Real.smoothTransition ((s - 17 / 16) / (3 / 8))
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hlam_cd : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ₁_bd : ∀ s, 0 ≤ χ₁ s ∧ χ₁ s ≤ 1 := fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₂_bd : ∀ s, 0 ≤ χ₂ s ∧ χ₂ s ≤ 1 := fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlam_bd : ∀ s, 0 ≤ lam s ∧ lam s ≤ 1 := fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₁_zero : ∀ s, s ≤ 17 / 16 → χ₁ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have hχ₁_one : ∀ s, 19 / 16 ≤ s → χ₁ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  have hχ₂_zero : ∀ s, s ≤ 5 / 4 → χ₂ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have hχ₂_one : ∀ s, 23 / 16 ≤ s → χ₂ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  have hχ₂_mono : Monotone χ₂ := fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have hχ₂_deriv_nn : ∀ s, 0 ≤ deriv χ₂ s := fun s => hχ₂_mono.deriv_nonneg
  let angBlend : ℝ → ℝ → ℝ := fun s w1 =>
    (1 - χ₁ s) * ((1 / 8 : ℝ) * σ * w1) + χ₁ s * Real.sin ((1 / 8 : ℝ) * σ * w1)
  let α_up : ℝ → ℝ → ℝ := fun s w1 => τ_star + s_α * (1 + d) * ε_t1 * angBlend s w1
  let r_up : ℝ → ℝ → ℝ := fun s w1 => r_lo + 2 * (s - 1) * (r_flat - r_lo) + χ₂ s * (r_end w1 - r_flat)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![α_up (p 0) (p 2), φ_star + ((1 / 8 : ℝ) * σ) * p 1, r_up (p 0) (p 2)]
  -- Convex blend of `x` and `sin x` bounds: `|sin x| ≤ |(1 - c) x + c sin x| ≤ |x|` for `|x| ≤ 1`:
  have hconv_sin : ∀ c x : ℝ, 0 ≤ c → c ≤ 1 → |x| ≤ 1 →
      |Real.sin x| ≤ |(1 - c) * x + c * Real.sin x| ∧ |(1 - c) * x + c * Real.sin x| ≤ |x| := fun c x hc0 hc1 hx => by
    rcases le_total 0 x with hx0 | hx0
    · have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [(abs_le.mp hx).2, Real.two_le_pi])
      have hsin_le : Real.sin x ≤ x := Real.sin_le hx0
      have hlo : Real.sin x ≤ (1 - c) * x + c * Real.sin x := by nlinarith
      have hhi : (1 - c) * x + c * Real.sin x ≤ x := by nlinarith
      rw [abs_of_nonneg hsin0, abs_of_nonneg (hsin0.trans hlo), abs_of_nonneg hx0]
      exact ⟨hlo, hhi⟩
    · have hx' : 0 ≤ -x := by linarith
      have hsin0 : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi hx' (by linarith [(abs_le.mp hx).1, Real.two_le_pi])
      have hsin_le : Real.sin (-x) ≤ -x := Real.sin_le hx'
      have hsin_neg : Real.sin x = -Real.sin (-x) := by rw [Real.sin_neg, neg_neg]
      have hlo : x ≤ (1 - c) * x + c * Real.sin x := by rw [hsin_neg]; nlinarith
      have hhi : (1 - c) * x + c * Real.sin x ≤ Real.sin x := by rw [hsin_neg]; nlinarith
      have hsin_np : Real.sin x ≤ 0 := by linarith
      rw [abs_of_nonpos hsin_np, abs_of_nonpos (hhi.trans hsin_np), abs_of_nonpos hx0]
      exact ⟨by linarith, by linarith⟩
  have hG_cd : ContDiff ℝ ∞ G := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hx_cd : ContDiff ℝ ∞ (fun p : Euc 3 => (1 / 8 : ℝ) * σ * p 2) := (contDiff_const.mul hp2)
    have hrend_cd : ContDiff ℝ ∞ (fun p : Euc 3 => r_end (p 2)) :=
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hx_cd))
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul
        (((contDiff_const.sub (hχ₁_cd.comp hp0)).mul hx_cd).add
          ((hχ₁_cd.comp hp0).mul (Real.contDiff_sin.comp hx_cd))))
    · exact contDiff_const.add (contDiff_const.mul hp1)
    · exact (contDiff_const.add ((contDiff_const.mul (hp0.sub contDiff_const)).mul contDiff_const)).add
        ((hχ₂_cd.comp hp0).mul (hrend_cd.sub contDiff_const))
  -- Exact triangular bijectivity of `fderiv ℝ G p` on `{|p 2| < 3/2}`:
  have hG_bij : ∀ p : Euc 3, |p 2| < 3 / 2 → Function.Bijective (fderiv ℝ G p) := fun p hp2 => by
    suffices hinj : Function.Injective (fderiv ℝ G p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hGd := (hG_cd.differentiable (by simp) p).hasFDerivAt
    have hcos_p : 1 / 2 < Real.cos ((1 / 8 : ℝ) * σ * p 2) := hcos_pos (p 2) hp2.le
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        (((1 / 8 : ℝ) * σ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) p := by
      have hEq : (fun x : Euc 3 => (G x) 1) = fun x => φ_star + ((1 / 8 : ℝ) * σ) * x 1 := funext fun _ => rfl
      rw [hEq]
      refine ((hasFDerivAt_const φ_star p).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul ((1 / 8 : ℝ) * σ))).congr_fderiv ?_
      ext v; simp
    rw [injective_iff_map_eq_zero]; intro h hh
    have hh1 : h 1 = 0 := by
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p hGd).unique h1d
      have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
      simp only [ContinuousLinearMap.comp_apply, hh, map_zero, smul_apply, smul_eq_mul] at hval
      change (0 : ℝ) = ((1 / 8 : ℝ) * σ) * h 1 at hval
      exact (mul_eq_zero.mp hval.symm).resolve_left (by positivity)
    -- Split into the two overlapping regions `p 0 < 5/4` (`χ₂ = 0` locally) and `19/16 < p 0` (`χ₁ = 1` locally):
    rcases lt_or_ge (p 0) (5 / 4) with hlt | hge
    · -- Region 1 (`p 0 < 5/4`): `r_up` depends only on `x 0` locally!
      have hr_loc : (fun x : Euc 3 => (G x) 2) =ᶠ[nhds p]
          (fun x : Euc 3 => r_lo + 2 * (x 0 - 1) * (r_flat - r_lo)) := by
        have hopen : IsOpen {x : Euc 3 | x 0 < 5 / 4} :=
          isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
        filter_upwards [hopen.mem_nhds hlt] with x hx
        change r_lo + 2 * (x 0 - 1) * (r_flat - r_lo) + χ₂ (x 0) * (r_end (x 2) - r_flat) = _
        rw [hχ₂_zero (x 0) (le_of_lt hx), zero_mul, add_zero]
      have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
          ((2 * (r_flat - r_lo)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
        refine ((((hasFDerivAt_const r_lo p).add
          ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.sub_const 1).const_mul 2).mul_const (r_flat - r_lo)))).congr_of_eventuallyEq hr_loc).congr_fderiv ?_
        ext v; simp; ring
      have hh0 : h 0 = 0 := by
        have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hGd).unique h2d
        have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
        simp only [ContinuousLinearMap.comp_apply, hh, map_zero, smul_apply, smul_eq_mul] at hval
        change (0 : ℝ) = (2 * (r_flat - r_lo)) * h 0 at hval
        exact (mul_eq_zero.mp hval.symm).resolve_left (by linarith)
      -- Now differentiate coordinate 0 with respect to `x 0` and `x 2`; `h 0 = 0` isolates `∂α/∂x₂`:
      have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
          ((s_α * (1 + d) * ε_t1 * deriv χ₁ (p 0) * (Real.sin ((1 / 8 : ℝ) * σ * p 2) - (1 / 8 : ℝ) * σ * p 2)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            (s_α * (1 + d) * ε_t1 * ((1 / 8 : ℝ) * σ) *
              ((1 - χ₁ (p 0)) + χ₁ (p 0) * Real.cos ((1 / 8 : ℝ) * σ * p 2))) •
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
        have hχ₁d : HasFDerivAt (fun x : Euc 3 => χ₁ (x 0))
            (deriv χ₁ (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          have := ((hχ₁_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          exact this.congr_fderiv (by ext v; simp [mul_comm])
        have hx2d : HasFDerivAt (fun x : Euc 3 => (1 / 8 : ℝ) * σ * x 2)
            (((1 / 8 : ℝ) * σ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
          refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul ((1 / 8 : ℝ) * σ)).congr_fderiv ?_
          ext v; simp
        have hsind : HasFDerivAt (fun x : Euc 3 => Real.sin ((1 / 8 : ℝ) * σ * x 2))
            ((Real.cos ((1 / 8 : ℝ) * σ * p 2) * ((1 / 8 : ℝ) * σ)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
          have := (Real.hasDerivAt_sin ((1 / 8 : ℝ) * σ * p 2)).comp_hasFDerivAt p hx2d
          exact this.congr_fderiv (by ext v; simp; ring)
        have h1m : HasFDerivAt (fun x : Euc 3 => 1 - χ₁ (x 0))
            ((-deriv χ₁ (p 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          refine ((hasFDerivAt_const (1 : ℝ) p).sub hχ₁d).congr_fderiv ?_
          ext v; simp
        have hcomb := (hasFDerivAt_const τ_star p).add
          (((h1m.mul hx2d).add (hχ₁d.mul hsind)).const_mul (s_α * (1 + d) * ε_t1))
        refine hcomb.congr_fderiv ?_
        ext v; simp; ring
      have hh2 : h 2 = 0 := by
        have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hGd).unique h0d
        have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
        simp only [ContinuousLinearMap.comp_apply, hh, map_zero, add_apply, smul_apply, smul_eq_mul] at hval
        change (0 : ℝ) = _ * h 0 + _ * h 2 at hval
        rw [hh0, mul_zero, zero_add] at hval
        have hcoef_ne : s_α * (1 + d) * ε_t1 * ((1 / 8 : ℝ) * σ) *
            ((1 - χ₁ (p 0)) + χ₁ (p 0) * Real.cos ((1 / 8 : ℝ) * σ * p 2)) ≠ 0 := by
          have hpos_br : 0 < (1 - χ₁ (p 0)) + χ₁ (p 0) * Real.cos ((1 / 8 : ℝ) * σ * p 2) := by
            have := hχ₁_bd (p 0); nlinarith
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsne (by linarith)) hp.hεt1_pos.ne')
            (by positivity)) hpos_br.ne'
        exact (mul_eq_zero.mp hval.symm).resolve_left hcoef_ne
      ext i; fin_cases i <;> assumption
    · -- Region 2 (`5/4 ≤ p 0`, so `19/16 < p 0`): `χ₁ = 1` locally, so `α_up` depends only on `x 2`!
      have hα_loc : (fun x : Euc 3 => (G x) 0) =ᶠ[nhds p]
          (fun x : Euc 3 => τ_star + s_α * (1 + d) * ε_t1 * Real.sin ((1 / 8 : ℝ) * σ * x 2)) := by
        have hopen : IsOpen {x : Euc 3 | 19 / 16 < x 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
        filter_upwards [hopen.mem_nhds (by linarith : (19 / 16 : ℝ) < p 0)] with x hx
        change τ_star + s_α * (1 + d) * ε_t1 * ((1 - χ₁ (x 0)) * ((1 / 8 : ℝ) * σ * x 2) +
            χ₁ (x 0) * Real.sin ((1 / 8 : ℝ) * σ * x 2)) = _
        rw [hχ₁_one (x 0) (le_of_lt hx)]; ring
      have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
          ((s_α * (1 + d) * ε_t1 * Real.cos ((1 / 8 : ℝ) * σ * p 2) * ((1 / 8 : ℝ) * σ)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
        have hx2d : HasFDerivAt (fun x : Euc 3 => (1 / 8 : ℝ) * σ * x 2)
            (((1 / 8 : ℝ) * σ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
          refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul ((1 / 8 : ℝ) * σ)).congr_fderiv ?_
          ext v; simp
        have hsind := (Real.hasDerivAt_sin ((1 / 8 : ℝ) * σ * p 2)).comp_hasFDerivAt p hx2d
        refine (((hasFDerivAt_const τ_star p).add (hsind.const_mul (s_α * (1 + d) * ε_t1))).congr_of_eventuallyEq hα_loc).congr_fderiv ?_
        ext v; simp; ring
      have hh2 : h 2 = 0 := by
        have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hGd).unique h0d
        have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
        simp only [ContinuousLinearMap.comp_apply, hh, map_zero, smul_apply, smul_eq_mul] at hval
        change (0 : ℝ) = (s_α * (1 + d) * ε_t1 * Real.cos ((1 / 8 : ℝ) * σ * p 2) * ((1 / 8 : ℝ) * σ)) * h 2 at hval
        have hcoef_ne : s_α * (1 + d) * ε_t1 * Real.cos ((1 / 8 : ℝ) * σ * p 2) * ((1 / 8 : ℝ) * σ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsne (by linarith)) hp.hεt1_pos.ne')
            (by linarith)) (by positivity)
        exact (mul_eq_zero.mp hval.symm).resolve_left hcoef_ne
      -- Now differentiate coordinate 2; `h 2 = 0` isolates `∂r_up/∂x₀ > 0`:
      have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
          ((2 * (r_flat - r_lo) + deriv χ₂ (p 0) * (r_end (p 2) - r_flat)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            (χ₂ (p 0) * ((1 + d) * ε_t0 * Real.sin ((1 / 8 : ℝ) * σ * p 2) * ((1 / 8 : ℝ) * σ))) •
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
        have hχ₂d : HasFDerivAt (fun x : Euc 3 => χ₂ (x 0))
            (deriv χ₂ (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p := by
          have := ((hχ₂_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
          exact this.congr_fderiv (by ext v; simp [mul_comm])
        have hx2d : HasFDerivAt (fun x : Euc 3 => (1 / 8 : ℝ) * σ * x 2)
            (((1 / 8 : ℝ) * σ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
          refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul ((1 / 8 : ℝ) * σ)).congr_fderiv ?_
          ext v; simp
        have hrend_d : HasFDerivAt (fun x : Euc 3 => r_end (x 2) - r_flat)
            (((1 + d) * ε_t0 * Real.sin ((1 / 8 : ℝ) * σ * p 2) * ((1 / 8 : ℝ) * σ)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p := by
          have hcosd := (Real.hasDerivAt_cos ((1 / 8 : ℝ) * σ * p 2)).comp_hasFDerivAt p hx2d
          refine (((hasFDerivAt_const (1 + ε_s) p).sub (hcosd.const_mul ((1 + d) * ε_t0))).sub_const r_flat).congr_fderiv ?_
          ext v; simp; ring
        have hlin_d := (hasFDerivAt_const r_lo p).add
          ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.sub_const 1).const_mul 2).mul_const (r_flat - r_lo))
        refine (hlin_d.add (hχ₂d.mul hrend_d)).congr_fderiv ?_
        ext v; simp; ring
      have hh0 : h 0 = 0 := by
        have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hGd).unique h2d
        have hval := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L h) hcomp
        simp only [ContinuousLinearMap.comp_apply, hh, map_zero, add_apply, smul_apply, smul_eq_mul] at hval
        change (0 : ℝ) = (2 * (r_flat - r_lo) + deriv χ₂ (p 0) * (r_end (p 2) - r_flat)) * h 0 + _ * h 2 at hval
        rw [hh2, mul_zero, add_zero] at hval
        have hpos_r : 0 < 2 * (r_flat - r_lo) + deriv χ₂ (p 0) * (r_end (p 2) - r_flat) :=
          add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (hχ₂_deriv_nn (p 0)) (hrend_flat (p 2) hp2.le).le)
        exact (mul_eq_zero.mp hval.symm).resolve_left hpos_r.ne'
      ext i; fin_cases i <;> assumption
  -- Global injectivity of `G` on `[1, 3/2] × ClosedD2`:
  have hG_inj : Set.InjOn G {p : Euc 3 | (1 : ℝ) ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 : α_up (p₁ 0) (p₁ 2) = α_up (p₂ 0) (p₂ 2) := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 : φ_star + ((1 / 8 : ℝ) * σ) * p₁ 1 = φ_star + ((1 / 8 : ℝ) * σ) * p₂ 1 :=
      congrArg (fun v : Euc 3 => v 1) hEq
    have h2 : r_up (p₁ 0) (p₁ 2) = r_up (p₂ 0) (p₂ 2) := congrArg (fun v : Euc 3 => v 2) hEq
    have hp1_eq : p₁ 1 = p₂ 1 := mul_left_cancel₀ (by positivity : ((1 / 8 : ℝ) * σ) ≠ 0) (add_left_cancel h1)
    have h2a₁ : |p₁ 2| ≤ 1 := by
      have : (p₁ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p₁ 1), hp₁.2.2]
      nlinarith [sq_abs (p₁ 2), abs_nonneg (p₁ 2)]
    have h2a₂ : |p₂ 2| ≤ 1 := by
      have : (p₂ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p₂ 1), hp₂.2.2]
      nlinarith [sq_abs (p₂ 2), abs_nonneg (p₂ 2)]
    -- First show `p₁ 0 ≤ 5/4 ↔ p₂ 0 ≤ 5/4` via `r_up`:
    have hr_low : ∀ p : Euc 3, p 0 ≤ 5 / 4 → r_up (p 0) (p 2) ≤ r_lo + (1 / 2) * (r_flat - r_lo) := fun p hp => by
      dsimp only [r_up]; rw [hχ₂_zero (p 0) hp, zero_mul, add_zero]; nlinarith [hr_step]
    have hr_high : ∀ p : Euc 3, 5 / 4 < p 0 → |p 2| ≤ 1 →
        r_lo + (1 / 2) * (r_flat - r_lo) < r_up (p 0) (p 2) := fun p hp hpa => by
      dsimp only [r_up]
      have hterm : 0 ≤ χ₂ (p 0) * (r_end (p 2) - r_flat) :=
        mul_nonneg (hχ₂_bd (p 0)).1 (hrend_flat (p 2) (hpa.trans (by norm_num))).le
      nlinarith [hr_step]
    have hcases : (p₁ 0 ≤ 5 / 4 ∧ p₂ 0 ≤ 5 / 4) ∨ (5 / 4 < p₁ 0 ∧ 5 / 4 < p₂ 0) := by
      rcases le_or_gt (p₁ 0) (5 / 4) with hle1 | hgt1 <;> rcases le_or_gt (p₂ 0) (5 / 4) with hle2 | hgt2
      · exact Or.inl ⟨hle1, hle2⟩
      · exfalso; linarith [hr_low p₁ hle1, hr_high p₂ hgt2 h2a₂, h2]
      · exfalso; linarith [hr_low p₂ hle2, hr_high p₁ hgt1 h2a₁, h2]
      · exact Or.inr ⟨hgt1, hgt2⟩
    have h02 : p₁ 0 = p₂ 0 ∧ p₁ 2 = p₂ 2 := by
      rcases hcases with ⟨hle1, hle2⟩ | ⟨hgt1, hgt2⟩
      · dsimp only [r_up] at h2
        rw [hχ₂_zero (p₁ 0) hle1, hχ₂_zero (p₂ 0) hle2, zero_mul, zero_mul, add_zero, add_zero] at h2
        have hp0_eq : p₁ 0 = p₂ 0 := by nlinarith [hr_step]
        rw [hp0_eq] at h0
        dsimp only [α_up] at h0
        have hba : angBlend (p₂ 0) (p₁ 2) = angBlend (p₂ 0) (p₂ 2) :=
          mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsne (by linarith)) hp.hεt1_pos.ne') (add_left_cancel h0)
        -- `w ↦ angBlend s w` is strictly increasing on `[-1, 1]`:
        have hmono : StrictMonoOn (angBlend (p₂ 0)) (Set.Icc (-1) 1) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) ?_ ?_
          · exact ((continuous_const.mul (continuous_const.mul continuous_id)).add
              (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
          · intro w hw
            rw [interior_Icc] at hw
            have hwa : |w| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
            have hdw : HasDerivAt (angBlend (p₂ 0))
                (((1 / 8 : ℝ) * σ) * ((1 - χ₁ (p₂ 0)) + χ₁ (p₂ 0) * Real.cos ((1 / 8 : ℝ) * σ * w))) w := by
              have h1 := ((hasDerivAt_id w).const_mul ((1 / 8 : ℝ) * σ)).const_mul (1 - χ₁ (p₂ 0))
              have h2' := ((Real.hasDerivAt_sin ((1 / 8 : ℝ) * σ * w)).comp w
                ((hasDerivAt_id w).const_mul ((1 / 8 : ℝ) * σ))).const_mul (χ₁ (p₂ 0))
              have hsum := h1.add h2'
              refine hsum.congr_deriv (by ring)
            rw [hdw.deriv]
            have hbr : 0 < (1 - χ₁ (p₂ 0)) + χ₁ (p₂ 0) * Real.cos ((1 / 8 : ℝ) * σ * w) := by
              have := hχ₁_bd (p₂ 0); have := hcos_pos w hwa; nlinarith
            positivity
        exact ⟨hp0_eq, hmono.injOn (abs_le.mp h2a₁) (abs_le.mp h2a₂) hba⟩
      · dsimp only [α_up] at h0
        have hba : angBlend (p₁ 0) (p₁ 2) = angBlend (p₂ 0) (p₂ 2) :=
          mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsne (by linarith)) hp.hεt1_pos.ne') (add_left_cancel h0)
        dsimp only [angBlend] at hba
        rw [hχ₁_one (p₁ 0) (by linarith), hχ₁_one (p₂ 0) (by linarith)] at hba
        have hsin_eq : Real.sin ((1 / 8 : ℝ) * σ * p₁ 2) = Real.sin ((1 / 8 : ℝ) * σ * p₂ 2) := by linarith
        have ha1 : (1 / 8 : ℝ) * σ * p₁ 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          have := abs_le.mp h2a₁; constructor <;> nlinarith [Real.two_le_pi]
        have ha2 : (1 / 8 : ℝ) * σ * p₂ 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          have := abs_le.mp h2a₂; constructor <;> nlinarith [Real.two_le_pi]
        have hx_eq : (1 / 8 : ℝ) * σ * p₁ 2 = (1 / 8 : ℝ) * σ * p₂ 2 := by
          rw [← Real.arcsin_sin ha1.1 ha1.2, ← Real.arcsin_sin ha2.1 ha2.2, hsin_eq]
        have hp2_eq : p₁ 2 = p₂ 2 := mul_left_cancel₀ (by positivity : ((1 / 8 : ℝ) * σ) ≠ 0) hx_eq
        rw [hp2_eq] at h2
        dsimp only [r_up] at h2
        have hp0_eq : p₁ 0 = p₂ 0 := by
          rcases lt_trichotomy (p₁ 0) (p₂ 0) with hlt | heq | hgt
          · exfalso
            have hm := hχ₂_mono hlt.le
            have hrpos := hrend_flat (p₂ 2) (h2a₂.trans (by norm_num))
            nlinarith [hr_step]
          · exact heq
          · exfalso
            have hm := hχ₂_mono hgt.le
            have hrpos := hrend_flat (p₂ 2) (h2a₂.trans (by norm_num))
            nlinarith [hr_step]
        exact ⟨hp0_eq, hp2_eq⟩
    ext i; fin_cases i
    · exact h02.1
    · exact hp1_eq
    · exact h02.2
  -- Bounds on `G p` over `[1, 3/2] × ClosedD2`:
  have hG_bds : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      |(G p) 0 - τ_star| ≤ δ_band ∧ |(G p) 1 - φ_star| ≤ δ_band ∧
      r_lo ≤ (G p) 2 ∧ (G p) 2 < 1 + ε_s - ε_t0 ∧
      (1 < p 0 → r_lo < (G p) 2) ∧
      (p 0 < 3 / 2 → (((G p) 0 - τ_star) / ε_t1) ^ 2 + ((1 + ε_s - (G p) 2) / ε_t0) ^ 2 > (1 + d) ^ 2) := by
    intro p hp0 hp1 hp2
    have h1a : |p 1| ≤ 1 := by
      have : (p 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 2), hp2]
      nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
    have h2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    let x : ℝ := (1 / 8 : ℝ) * σ * p 2
    have hx_le : |x| ≤ (1 / 8 : ℝ) * σ := by
      dsimp only [x]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hσ]
      nlinarith
    have hcs := hconv_sin (χ₁ (p 0)) x (hχ₁_bd (p 0)).1 (hχ₁_bd (p 0)).2 (hx_le.trans (by linarith))
    have hG0_sub : (G p) 0 - τ_star = s_α * (1 + d) * ε_t1 * angBlend (p 0) (p 2) := by
      change τ_star + s_α * (1 + d) * ε_t1 * angBlend (p 0) (p 2) - τ_star = _; ring
    have hG0_bd : |(G p) 0 - τ_star| ≤ δ_band := by
      rw [hG0_sub, abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos (by linarith), abs_of_pos hp.hεt1_pos]
      have h1 : (1 + d) * ε_t1 * |angBlend (p 0) (p 2)| ≤ (1 + d) * ε_t1 * ((1 / 8 : ℝ) * σ) :=
        mul_le_mul_of_nonneg_left (hcs.2.trans hx_le) (mul_nonneg (by linarith) hp.hεt1_pos.le)
      exact h1.trans hδ_α
    have hG1_bd : |(G p) 1 - φ_star| ≤ δ_band := by
      have : (G p) 1 - φ_star = ((1 / 8 : ℝ) * σ) * p 1 := by
        change φ_star + ((1 / 8 : ℝ) * σ) * p 1 - φ_star = _; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) h1a).trans hδ_ψ
    have hrflat_pos := hrend_flat (p 2) (h2a.trans (by norm_num))
    have hG2_ge : r_lo ≤ (G p) 2 := by
      change r_lo ≤ r_lo + 2 * (p 0 - 1) * (r_flat - r_lo) + χ₂ (p 0) * (r_end (p 2) - r_flat)
      have h1 : 0 ≤ χ₂ (p 0) * (r_end (p 2) - r_flat) := mul_nonneg (hχ₂_bd (p 0)).1 hrflat_pos.le
      nlinarith
    have hG2_le_end : (G p) 2 ≤ r_end (p 2) := by
      change r_lo + 2 * (p 0 - 1) * (r_flat - r_lo) + χ₂ (p 0) * (r_end (p 2) - r_flat) ≤ r_end (p 2)
      have h1 : χ₂ (p 0) * (r_end (p 2) - r_flat) ≤ r_end (p 2) - r_flat :=
        mul_le_of_le_one_left hrflat_pos.le (hχ₂_bd (p 0)).2
      nlinarith
    have hG2_lt_top : (G p) 2 < 1 + ε_s - ε_t0 := hG2_le_end.trans_lt (her_lt_top (p 2) (h2a.trans (by norm_num)))
    refine ⟨hG0_bd, hG1_bd, hG2_ge, hG2_lt_top, fun hgt => ?_, fun hlt => ?_⟩
    · change r_lo < r_lo + 2 * (p 0 - 1) * (r_flat - r_lo) + χ₂ (p 0) * (r_end (p 2) - r_flat)
      have h1 : 0 ≤ χ₂ (p 0) * (r_end (p 2) - r_flat) := mul_nonneg (hχ₂_bd (p 0)).1 hrflat_pos.le
      nlinarith
    · -- Strict ellipse inequality when `p 0 < 3 / 2`:
      have hG2_lt_end : (G p) 2 < r_end (p 2) := by
        change r_lo + 2 * (p 0 - 1) * (r_flat - r_lo) + χ₂ (p 0) * (r_end (p 2) - r_flat) < r_end (p 2)
        have h1 : χ₂ (p 0) * (r_end (p 2) - r_flat) ≤ r_end (p 2) - r_flat :=
          mul_le_of_le_one_left hrflat_pos.le (hχ₂_bd (p 0)).2
        nlinarith
      have hterm1 : (1 + d) ^ 2 * (Real.sin x) ^ 2 ≤ (((G p) 0 - τ_star) / ε_t1) ^ 2 := by
        rw [hG0_sub, show s_α * (1 + d) * ε_t1 * angBlend (p 0) (p 2) / ε_t1 =
            s_α * (1 + d) * angBlend (p 0) (p 2) by field_simp [hp.hεt1_pos.ne']]
        have hsq_ge : (Real.sin x) ^ 2 ≤ (angBlend (p 0) (p 2)) ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg _) hcs.1
          rw [← sq, ← sq, sq_abs, sq_abs] at this; exact this
        have : (s_α * (1 + d) * angBlend (p 0) (p 2)) ^ 2 = (1 + d) ^ 2 * (angBlend (p 0) (p 2)) ^ 2 := by
          calc (s_α * (1 + d) * angBlend (p 0) (p 2)) ^ 2
              = s_α ^ 2 * ((1 + d) ^ 2 * (angBlend (p 0) (p 2)) ^ 2) := by ring
            _ = (1 + d) ^ 2 * (angBlend (p 0) (p 2)) ^ 2 := by rw [hsq_sα, one_mul]
        rw [this]
        exact mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg _)
      have hterm2 : (1 + d) ^ 2 * (Real.cos x) ^ 2 < ((1 + ε_s - (G p) 2) / ε_t0) ^ 2 := by
        have hcos_gt0 : 0 < (1 + d) * Real.cos x :=
          mul_pos (by linarith) (by linarith [hcos_pos (p 2) (h2a.trans (by norm_num))])
        have hdiff_gt : (1 + d) * Real.cos x < (1 + ε_s - (G p) 2) / ε_t0 := by
          rw [lt_div_iff₀ hp.hεt0_pos]; dsimp only [r_end] at hG2_lt_end; linarith
        have := mul_self_lt_mul_self hcos_gt0.le hdiff_gt
        rw [← sq, ← sq] at this; linarith [show ((1 + d) * Real.cos x) ^ 2 = (1 + d) ^ 2 * (Real.cos x) ^ 2 by ring]
      have htrig := Real.sin_sq_add_cos_sq x
      nlinarith
  let B_box : Set (Euc 3) := {q : Euc 3 | -(1 / 2 : ℝ) < q 0 ∧ q 0 < Real.pi ∧ |q 1| < 1 / 2 ∧ 1 / 2 < q 2 ∧ q 2 < 2}
  have hBbox_open : IsOpen B_box :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))))
  let U_3 : Set (Euc 3) := {p : Euc 3 | |p 2| < 3 / 2} ∩ G ⁻¹' B_box
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const).inter
      (hBbox_open.preimage hG_cd.continuous)
  have hU3_sub : {p : Euc 3 | (1 : ℝ) ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := fun p hp' => by
    have hm := hG_bds p hp'.1 hp'.2.1 hp'.2.2
    have h2a : |p 2| ≤ 1 := by
      have : (p 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), hp'.2.2]
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    have h0a : |(G p) 0| < 1 / 2 := by
      have := abs_add_le ((G p) 0 - τ_star) τ_star; rw [sub_add_cancel] at this; linarith
    have h1a : |(G p) 1| < 1 / 2 := by
      have := abs_add_le ((G p) 1 - φ_star) φ_star; rw [sub_add_cancel] at this; linarith
    change |p 2| < 3 / 2 ∧ (-(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧ |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    exact ⟨by linarith [h2a], ⟨(abs_lt.mp h0a).1, (abs_lt.mp h0a).2.trans (by linarith [Real.pi_gt_three]),
      h1a, by dsimp only [r_lo] at hm; linarith [hm.2.2.1], by linarith [hm.2.2.2.1, hp.hεs_le, hp.hεt0_pos]⟩⟩
  have hLift := s31c_merTube4D_of_3D false s_star zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
    hU3_open hU3_sub hG_cd.contDiffOn (fun p hp' => hG_bij p hp'.1) hG_inj (fun _ hp' => hp'.2)
    hlam_cd hlam_bd
  obtain ⟨hU4_open, hU4_sub, hΦ₀_cd, hΦ₀_bij, hΦ₀_inj⟩ := hLift
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ₀ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
      (g 2) • s31cCircleIso false s_star (lam ‖u‖) (‖u‖⁻¹ • u)))
  let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  -- Every `Φ₀ z` (`z ∈ U_4`) lies in `torusThickOpenDom`:
  have hΦ₀_mem_thick : MapsTo Φ₀ U_4 torusThickOpenDom := fun z hz => by
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := norm_pos_iff.mpr hz.1
    have hbox := hz.2.2
    have hθ_n : ‖rotAngle2D ((G (toP3 z)) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hφ_n : ‖rotAngle2D ((G (toP3 z)) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    let v : Euc 2 := (G (toP3 z)) 2 • s31cCircleIso false s_star (lam ‖(euc4ToEuc2Prod z).1‖)
      (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
    have hv_n : ‖v‖ = (G (toP3 z)) 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hbox.2.2.2.1]), s31cCircleIso_norm,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne', mul_one]
    have hv_lt (i : Fin 2) : |v i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv_n.symm ▸ hbox.2.2.2.2)
    have hEq : Φ₀ z = torusThickMap (rotAngle2D ((G (toP3 z)) 0) torusAntiE0)
        (rotAngle2D ((G (toP3 z)) 1) torusBaseE0) v := by
      dsimp only [Φ₀, v]; rw [s31cMerTubeChart4D_apply]; rfl
    rw [hEq]
    exact (torusThickInv_leftInverse_open hθ_n hφ_n (hv_lt 0) (hv_lt 1)).2.2.2
  let Tw : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) r_lo r_mid
  let Φ : Euc4 → Euc4 := Tw ∘ Φ₀
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_4 :=
    (cdxUltra25_radialTaperTwist_smooth (Real.pi / 2 + 1 / 8) r_lo r_mid).comp hΦ₀_cd hΦ₀_mem_thick
  have hΦ_bij : ∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have h1 := ((cdxUltra25_radialTaperTwist_smooth (Real.pi / 2 + 1 / 8) r_lo r_mid).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds (hΦ₀_mem_thick hz))).differentiableAt (by simp)
    have h2 := (hΦ₀_cd.contDiffAt (hU4_open.mem_nhds hz)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (Tw ∘ Φ₀) z)
    rw [fderiv_comp z h1 h2]
    exact (cdxUltra25_radialTaperTwist_bijective_fderiv (Real.pi / 2 + 1 / 8) r_lo r_mid (hΦ₀_mem_thick hz)).comp
      (hΦ₀_bij z hz)
  have hΦ_inj : Set.InjOn Φ cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΦ₀_inj hz₁ hz₂ ((cdxUltra25_radialTaperTwist_leftInverse (Real.pi / 2 + 1 / 8) r_lo r_mid).injective hEq)
  refine ⟨U_4, Φ, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · -- Inner boundary `‖u‖ = 1`:
    intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp3 : toP3 (handleToEuc4 q.1) = WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    have hlam0 : lam 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hχ₁0 : χ₁ 1 = 0 := hχ₁_zero 1 (by norm_num)
    have hχ₂0 : χ₂ 1 = 0 := hχ₂_zero 1 (by norm_num)
    have hΦ₀_eq : Φ₀ (handleToEuc4 q.1) = s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ_star + s_α * δ_4 * q.1.2.1 1, φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0],
          r_lo • q.1.1.1)) := by
      dsimp only [Φ₀]
      rw [hp3, show (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 from by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
        hu1, inv_one, one_smul, hlam0, s31cCircleIso_zero]
      congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
      · ext i; fin_cases i
        · change α_up 1 (q.1.2.1 1) = τ_star + s_α * δ_4 * q.1.2.1 1
          dsimp only [α_up, angBlend, δ_4]; rw [hχ₁0]; ring
        · change φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0 = φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0; rfl
      · dsimp only; congr 1
        change r_up 1 (q.1.2.1 1) = r_lo
        dsimp only [r_up]; rw [hχ₂0]; ring
    have hinvV : ‖torusThickInvV (Φ₀ (handleToEuc4 q.1))‖ = r_lo := by
      rw [hΦ₀_eq, s31cMerTubeChart4D_apply]
      have hvn : ‖r_lo • q.1.1.1‖ = r_lo := by rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_lo]; linarith), hu1, mul_one]
      have hvlt (i : Fin 2) : |(r_lo • q.1.1.1) i| < 2 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (r_lo • q.1.1.1) i).trans_lt (hvn.symm ▸ by dsimp [r_lo]; linarith [hp.hεs_le, hp.hεt0_pos])
      change ‖torusThickInvV (torusThickMap (rotAngle2D _ torusAntiE0) (rotAngle2D _ torusBaseE0) (r_lo • q.1.1.1))‖ = r_lo
      rw [(torusThickInv_leftInverse_open (θ := rotAngle2D _ torusAntiE0) (φ := rotAngle2D _ torusBaseE0)
        (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hvlt 0) (hvlt 1)).2.2.1, hvn]
    dsimp only [Φ, Function.comp, Tw]
    rw [cdxUltra25_radialTaperTwist_eq_id _ (by dsimp [r_lo]; linarith) (by dsimp [r_lo, r_mid]; linarith) (by rw [hinvV]), hΦ₀_eq]
  · -- Outer boundary `‖u‖ = 3 / 2`:
    intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hp3 : toP3 (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32]
    have hlam1 : lam (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hχ₁1 : χ₁ (3 / 2) = 1 := hχ₁_one (3 / 2) (by norm_num)
    have hχ₂1 : χ₂ (3 / 2) = 1 := hχ₂_one (3 / 2) (by norm_num)
    have h2a : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrend_gt : r_mid < r_end (q.1.2.1 1) := her_gt (q.1.2.1 1) (h2a.trans (by norm_num))
    let ev_q : Euc 2 := (1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 1) torusAntiE0
    have hev_norm : ‖ev_q‖ = 1 + d := by
      dsimp only [ev_q]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hev_lt (i : Fin 2) : |ev_q i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ev_q i).trans_lt (hev_norm.symm ▸ by linarith)
    have hev0 : (tgReflY2D (!sgn) ev_q) 0 = -(1 + d) * Real.cos ((1 / 8 : ℝ) * σ * q.1.2.1 1) := by
      dsimp only [ev_q]; cases sgn <;> simp [tgReflY2D, rotAngle2D_torusAntiE0, mul_assoc] <;> ring
    have hev1 : (tgReflY2D (!sgn) ev_q) 1 = s_α * (1 + d) * Real.sin ((1 / 8 : ℝ) * σ * q.1.2.1 1) := by
      dsimp only [ev_q, s_α]
      cases sgn
      · simp [tgReflY2D, rotAngle2D_torusAntiE0, mul_assoc]; ring
      · simp [tgReflY2D, rotAngle2D_torusAntiE0, mul_assoc]
    have hΦ₀_eq : Φ₀ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0) q.1.1.1 ev_q) := by
      have hThetaFlip (x : ℝ) : -rotAngle2D x torusAntiE0 = rotAngle2D x torusBaseE0 := by
        ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
      unfold s2bShellPinched
      rw [s2bPinchTorus_on_thick (hev_lt 1)]
      change Φ₀ _ = s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0) (s2bPinch2D q.1.1.1) ev_q)
      rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_s2bPinch2D, hu1]) (hev_lt 0) (hev_lt 1), hThetaFlip, ← rotAngle2D_add]
      dsimp only [Φ₀]
      rw [hp3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
        hlam1, s31cCircleIso_one, s31cMerTubeChart4D_apply]
      change torusThickMap (rotAngle2D (α_up (3 / 2) (q.1.2.1 1)) torusAntiE0)
          (rotAngle2D (φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0) torusBaseE0)
          (r_up (3 / 2) (q.1.2.1 1) • rotAngle2D s_star (s2bPinch2D q.1.1.1)) = _
      have hα_eq : α_up (3 / 2) (q.1.2.1 1) = τ_star + ε_t1 * (tgReflY2D (!sgn) ev_q) 1 := by
        dsimp only [α_up, angBlend]; rw [hχ₁1, hev1]; ring
      have hφ_eq : φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0 = φ_star + (1 / 8 : ℝ) * (σ • q.1.2.1) 0 := by
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hr_eq : r_up (3 / 2) (q.1.2.1 1) = 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) ev_q) 0 := by
        dsimp only [r_up, r_end]; rw [hχ₂1, hev0]; ring
      rw [hα_eq, hφ_eq, hr_eq]
    have hinvV : ‖torusThickInvV (Φ₀ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))‖ = r_end (q.1.2.1 1) := by
      have hEq2 : Φ₀ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          torusThickMap (rotAngle2D (τ_star + s_α * (1 + d) * ε_t1 * Real.sin ((1 / 8 : ℝ) * σ * q.1.2.1 1)) torusAntiE0)
            (rotAngle2D (φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0) torusBaseE0)
            (r_end (q.1.2.1 1) • rotAngle2D s_star (s2bPinch2D q.1.1.1)) := by
        dsimp only [Φ₀]
        rw [hp3, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm32, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
          hlam1, s31cCircleIso_one, s31cMerTubeChart4D_apply]
        change torusThickMap (rotAngle2D (α_up (3 / 2) (q.1.2.1 1)) torusAntiE0)
            (rotAngle2D (φ_star + ((1 / 8 : ℝ) * σ) * q.1.2.1 0) torusBaseE0)
            (r_up (3 / 2) (q.1.2.1 1) • rotAngle2D s_star (s2bPinch2D q.1.1.1)) = _
        have hα_eq : α_up (3 / 2) (q.1.2.1 1) = τ_star + s_α * (1 + d) * ε_t1 * Real.sin ((1 / 8 : ℝ) * σ * q.1.2.1 1) := by
          dsimp only [α_up, angBlend]; rw [hχ₁1]; ring
        have hr_eq : r_up (3 / 2) (q.1.2.1 1) = r_end (q.1.2.1 1) := by
          dsimp only [r_up]; rw [hχ₂1]; ring
        rw [hα_eq, hr_eq]
      have hvn : ‖r_end (q.1.2.1 1) • rotAngle2D s_star (s2bPinch2D q.1.1.1)‖ = r_end (q.1.2.1 1) := by
        rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_mid] at hrend_gt; linarith), norm_rotAngle2D,
          norm_s2bPinch2D, hu1, mul_one]
      have hvlt (i : Fin 2) : |(r_end (q.1.2.1 1) • rotAngle2D s_star (s2bPinch2D q.1.1.1)) i| < 2 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (r_end (q.1.2.1 1) • rotAngle2D s_star (s2bPinch2D q.1.1.1)) i).trans_lt
          (hvn.symm ▸ (her_lt_top (q.1.2.1 1) (h2a.trans (by norm_num))).trans (by linarith [hp.hεs_le, hp.hεt0_pos]))
      rw [hEq2, (torusThickInv_leftInverse_open (θ := rotAngle2D _ torusAntiE0) (φ := rotAngle2D _ torusBaseE0)
        (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hvlt 0) (hvlt 1)).2.2.1, hvn]
    dsimp only [Φ, Function.comp, cdxUltra25_widePinchedA, Tw]
    rw [cdxUltra25_radialTaperTwist_eq_wide _ (by dsimp [r_lo]; linarith) (by dsimp [r_lo, r_mid]; linarith)
      (by rw [hinvV]; exact hrend_gt.le), hΦ₀_eq]
  · -- Interior descent-band containment + strict ellipse separation:
    intro z hz
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hw_sq : ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
    have hm := hG_bds (toP3 z) hz.1 hz.2.1 hw_sq
    let v : Euc 2 := (G (toP3 z)) 2 • s31cCircleIso false s_star (lam ‖(euc4ToEuc2Prod z).1‖)
      (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
    have hv_n : ‖v‖ = (G (toP3 z)) 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_lo] at hm; linarith [hm.2.2.1]), s31cCircleIso_norm,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne', mul_one]
    have hv_lt (i : Fin 2) : |v i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv_n.symm ▸ hm.2.2.2.1.trans (by linarith [hp.hεs_le, hp.hεt0_pos]))
    have hΦ₀_form : Φ₀ z = torusThickMap (rotAngle2D ((G (toP3 z)) 0) torusAntiE0)
        (rotAngle2D ((G (toP3 z)) 1) torusBaseE0) v := by
      dsimp only [Φ₀, v]; rw [s31cMerTubeChart4D_apply]; rfl
    have hInv := torusThickInv_leftInverse_open
      (θ := rotAngle2D ((G (toP3 z)) 0) torusAntiE0)
      (φ := rotAngle2D ((G (toP3 z)) 1) torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_lt 0) (hv_lt 1)
    have hinvV : ‖torusThickInvV (Φ₀ z)‖ = (G (toP3 z)) 2 := by rw [hΦ₀_form, hInv.2.2.1, hv_n]
    have hinvTh : torusThickInvTheta (Φ₀ z) = rotAngle2D ((G (toP3 z)) 0) torusAntiE0 := by
      rw [hΦ₀_form, hInv.1]
    refine ⟨Φ₀ z, ⟨(G (toP3 z)) 0, (G (toP3 z)) 1, v, hm.1, hm.2.1, hv_n.symm ▸ hm.2.2.1,
      hv_n.symm ▸ hm.2.2.2.1.le, hΦ₀_form⟩, rfl, hinvV.symm ▸ hm.2.2.2.1,
      fun hgt => hinvV.symm ▸ hm.2.2.2.2.1 hgt,
      fun hlt => ⟨(G (toP3 z)) 0, hm.1, hinvTh, hinvV.symm ▸ hm.2.2.2.2.2 hlt⟩⟩

/-- **Wide Meridian Exit Ellipse Bound (`cdx25p1_wideExit_ellipse_bound`)**:
Every point `y` of `(cdxUltra25_widePinchedA ... ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus`
is `cdxUltra25_radialTaperTwist (π/2 + 1/8) (1 + μ/4) (1 + μ/2) y_pre` with `1 + μ/2 < ‖torusThickInvV y_pre‖ < 5/4`
and ellipse value `((β - τ_star)/ε_t1)² + ((1 + ε_s - ‖torusThickInvV y_pre‖)/ε_t0)² ≤ (1 + d)²`. -/
theorem cdx25p1_wideExit_ellipse_bound
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 μ d : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1)
    (hμ : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0)
    (hd : 0 < d) (hd_le : d ≤ 1 / 16) (sgn : Bool)
    {z : Euc4} (hz : z ∈ cdx25B_annulus) :
    let y := cdxUltra25_widePinchedA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
      (cdxUltra25_meridianExitAnnulusModel d z)
    ∃ y_pre : Euc4,
      y_pre ∈ torusThickOpenDom ∧
      y = cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) y_pre ∧
      1 + μ / 2 < ‖torusThickInvV y_pre‖ ∧
      ‖torusThickInvV y_pre‖ < 5 / 4 ∧
      ∃ β : ℝ, |β - τ_star| ≤ (1 + d) * ε_t1 ∧
        torusThickInvTheta y_pre = rotAngle2D β torusAntiE0 ∧
        ((β - τ_star) / ε_t1) ^ 2 + ((1 + ε_s - ‖torusThickInvV y_pre‖) / ε_t0) ^ 2 ≤ (1 + d) ^ 2 := by
  intro y
  let w_sc : Euc4 := euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hwsc_norm : ‖(euc4ToEuc2Prod w_sc).1‖ = (2 / 3 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
    dsimp only [w_sc]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hwsc_pos : 0 < ‖(euc4ToEuc2Prod w_sc).1‖ := by rw [hwsc_norm]; linarith
  have hcoef_pos : 0 < 1 - (3 * d) * (1 - ‖(euc4ToEuc2Prod w_sc).1‖) := by
    rw [hwsc_norm]; nlinarith [hz.1, hz.2.1]
  let v_col : Euc4 := collarLinMap (3 * d) w_sc
  have hvcol_norm : ‖(euc4ToEuc2Prod v_col).1‖ = 1 + d * (2 * ‖(euc4ToEuc2Prod z).1‖ - 3) := by
    have h1 := collarLinMap_norm_fst hwsc_pos hcoef_pos
    change ‖(euc4ToEuc2Prod v_col).1‖ = _ at h1
    rw [h1, hwsc_norm]; ring
  have hvcol_pos : 0 < ‖(euc4ToEuc2Prod v_col).1‖ := by rw [hvcol_norm]; nlinarith [hz.1, hz.2.1]
  have hvcol_snd : (euc4ToEuc2Prod v_col).2 = (euc4ToEuc2Prod z).2 := by
    dsimp only [v_col, w_sc]; rw [collarLinMap_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
  let u_dir : Euc 2 := ‖(euc4ToEuc2Prod v_col).1‖⁻¹ • (euc4ToEuc2Prod v_col).1
  have hudir_n : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvcol_pos.le), inv_mul_cancel₀ hvcol_pos.ne']
  let r_v : ℝ := 2 - ‖(euc4ToEuc2Prod v_col).1‖
  have hrv_lo : 1 ≤ r_v := by dsimp only [r_v]; rw [hvcol_norm]; nlinarith [hz.2.1]
  have hrv_hi : r_v ≤ 1 + d := by dsimp only [r_v]; rw [hvcol_norm]; nlinarith [hz.1]
  let w2 : Euc 2 := (euc4ToEuc2Prod z).2
  let v_in : Euc 2 := r_v • rotAngle2D (w2 1 / 8) torusAntiE0
  have hvin_n : ‖v_in‖ = r_v := by
    dsimp only [v_in]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hvin_lt (i : Fin 2) : |v_in i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in i).trans_lt (hvin_n.symm ▸ by linarith)
  have hmod_eq : cdxUltra25_meridianExitAnnulusModel d z =
      torusThickMap (rotAngle2D (w2 0 / 8) torusAntiE0) u_dir v_in := by
    change extBasisModel4D true (collarLinMap (3 * d) (euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2))) = _
    change extBasisModel4D true v_col = _
    unfold extBasisModel4D
    simp only [↓reduceIte, hvcol_snd]
    rfl
  let y_pre : Euc4 := s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
    (cdxUltra25_meridianExitAnnulusModel d z)
  let t_ref : Euc 2 := tgReflY2D (!sgn) v_in
  have htref_n : ‖t_ref‖ = r_v := by
    dsimp only [t_ref]; rw [tgReflY2D_norm, hvin_n]
  have htref_sq : (t_ref 0) ^ 2 + (t_ref 1) ^ 2 = r_v ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq t_ref
    rw [Fin.sum_univ_two, htref_n] at hsq
    simpa [Real.norm_eq_abs] using hsq.symm
  have htref_bd (i : Fin 2) : |t_ref i| ≤ 1 + d :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le t_ref i).trans (htref_n.symm ▸ hrv_hi)
  have hypre_eq : y_pre = torusThickMap (rotAngle2D (τ_star + ε_t1 * t_ref 1) torusAntiE0)
      (rotAngle2D (φ_star + w2 0 / 8) torusBaseE0)
      ((1 + ε_s + ε_t0 * t_ref 0) • rotAngle2D s_star (s2bPinch2D u_dir)) := by
    dsimp only [y_pre]
    rw [hmod_eq]
    have hThetaFlip (x : ℝ) : -rotAngle2D x torusAntiE0 = rotAngle2D x torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick (hvin_lt 1)]
    change s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D (w2 0 / 8) torusAntiE0) (s2bPinch2D u_dir) v_in) = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_s2bPinch2D, hudir_n]) (hvin_lt 0) (hvin_lt 1), hThetaFlip, ← rotAngle2D_add]
  let r_E : ℝ := 1 + ε_s + ε_t0 * t_ref 0
  have heBound := hp.hεt0_le.trans hp.hεt1_le
  have hrE_gt : 1 + μ / 2 < r_E := by
    have h0 := (abs_le.mp (htref_bd 0)).1
    dsimp only [r_E]
    nlinarith only [hμ_le, hp.hεt0_pos, hp.hεs0, heBound, hd_le, h0]
  have hrE_lt : r_E < 5 / 4 := by
    have h0 := (abs_le.mp (htref_bd 0)).2
    dsimp only [r_E]
    nlinarith only [hp.hεs_le, hp.hεt0_pos, heBound, hd_le, h0]
  have hvE_n : ‖r_E • rotAngle2D s_star (s2bPinch2D u_dir)‖ = r_E := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_s2bPinch2D, hudir_n, mul_one]
  have hvE_lt (i : Fin 2) : |(r_E • rotAngle2D s_star (s2bPinch2D u_dir)) i| < 2 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (r_E • rotAngle2D s_star (s2bPinch2D u_dir)) i).trans_lt (hvE_n.symm ▸ by linarith)
  have hInv := torusThickInv_leftInverse_open
    (θ := rotAngle2D (τ_star + ε_t1 * t_ref 1) torusAntiE0)
    (φ := rotAngle2D (φ_star + w2 0 / 8) torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hvE_lt 0) (hvE_lt 1)
  have hinvV : ‖torusThickInvV y_pre‖ = r_E := by rw [hypre_eq, hInv.2.2.1, hvE_n]
  have hinvTh : torusThickInvTheta y_pre = rotAngle2D (τ_star + ε_t1 * t_ref 1) torusAntiE0 := by
    rw [hypre_eq, hInv.1]
  refine ⟨y_pre, hypre_eq.symm ▸ hInv.2.2.2, ?_, hinvV.symm ▸ hrE_gt, hinvV.symm ▸ hrE_lt,
    τ_star + ε_t1 * t_ref 1, ?_, hinvTh, ?_⟩
  · change cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8) y_pre = _
    exact (cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) (by rw [hinvV]; exact hrE_gt.le)).symm
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos hp.hεt1_pos]
    nlinarith [htref_bd 1, hp.hεt1_pos]
  · rw [hinvV]
    have h1 : (τ_star + ε_t1 * t_ref 1 - τ_star) / ε_t1 = t_ref 1 := by field_simp [hp.hεt1_pos.ne']; ring
    have h2 : (1 + ε_s - r_E) / ε_t0 = -t_ref 0 := by dsimp only [r_E]; field_simp [hp.hεt0_pos.ne']; ring
    rw [h1, h2, neg_sq]
    nlinarith [htref_sq, hrv_hi, hrv_lo]

/-- **Open Ascent Disjoint from Closed Wide Exit (`cdx25p1_ascent_disjoint_wideExit`)**:
Any pre-twist point `z_pre` with `|α - τ_star| ≤ δ_band` (`|τ_star| + δ_band < 1/4`) and
strict ellipse value `> (1 + d)²` maps under `cdxUltra25_radialTaperTwist (π/2 + 1/8) (1 + μ/4) (1 + μ/2)`
outside `(cdxUltra25_widePinchedA ... ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus`! -/
theorem cdx25p1_ascent_disjoint_wideExit
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 μ d δ_band : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1)
    (hμ : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0)
    (hd : 0 < d) (hd_le : d ≤ 1 / 16) (sgn : Bool)
    (hτ_q : |τ_star| + δ_band ≤ 1 / 4)
    {z_pre : Euc4} {α : ℝ} (hα_bd : |α - τ_star| ≤ δ_band)
    (hα_th : torusThickInvTheta z_pre = rotAngle2D α torusAntiE0)
    (hell : ((α - τ_star) / ε_t1) ^ 2 + ((1 + ε_s - ‖torusThickInvV z_pre‖) / ε_t0) ^ 2 > (1 + d) ^ 2)
    {z' : Euc4} (hz' : z' ∈ cdx25B_annulus) :
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_pre ≠
      cdxUltra25_widePinchedA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
        (cdxUltra25_meridianExitAnnulusModel d z') := by
  intro hEq
  obtain ⟨y_pre, _, hy_eq, _, _, β, hβ_bd, hβ_th, hβ_ell⟩ :=
    cdx25p1_wideExit_ellipse_bound hp hμ hμ_le hd hd_le sgn hz'
  have hz_eq : z_pre = y_pre :=
    (cdxUltra25_radialTaperTwist_leftInverse (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)).injective
      (hEq.trans hy_eq)
  rw [hz_eq] at hα_th hell
  have hrot : rotAngle2D α torusAntiE0 = rotAngle2D β torusAntiE0 := hα_th.symm.trans hβ_th
  have hα_abs : |α| ≤ 1 / 4 := by
    have := abs_add_le (α - τ_star) τ_star; rw [sub_add_cancel] at this; linarith
  have hβ_abs : |β| ≤ 1 / 4 := by
    have := abs_add_le (β - τ_star) τ_star; rw [sub_add_cancel] at this
    have h1d : (1 + d) * ε_t1 ≤ (17 / 16 : ℝ) * ε_t1 := by nlinarith [hd_le, hp.hεt1_pos]
    linarith [hp.hτ_abs, hp.hεt1_le, hp.hεs_le, h1d]
  have hsin : Real.sin α = Real.sin β := by
    simpa [rotAngle2D_torusAntiE0] using congrArg (fun u : Euc 2 => -u 1) hrot
  have hαI : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_le.mp hα_abs; constructor <;> linarith [Real.two_le_pi]
  have hβI : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_le.mp hβ_abs; constructor <;> linarith [Real.two_le_pi]
  have hαβ : α = β := by
    rw [← Real.arcsin_sin hαI.1 hαI.2, ← Real.arcsin_sin hβI.1 hβI.2, hsin]
  rw [hαβ] at hell
  linarith

end TorusMeridianModels

#print axioms cdx25p1_seamLend
#print axioms cdx25p1_torusTurn1_model
#print axioms cdx25p1_torusGlideMid_model
#print axioms cdx25p1_torusTurn4_model
#print axioms cdx25p1_torusAscent_model
#print axioms cdx25p1_wideExit_ellipse_bound
#print axioms cdx25p1_ascent_disjoint_wideExit

end Poincare4DModern.Core
