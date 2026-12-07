import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_03_RepairedGuideRoute4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting

/-!
# Frontier #3 Stage-4 Sub2 (`S2B`) — Module 02: 4D Framed Curve Transport & 2-Chart Tube Gluing
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_02_FramedArcAndGlue4D`)

Pure 4D Euclidean and manifold differential-topology engine for gluing a cap-framing strip chart
`E₁` (`t ∈ [0, 1]`) onto an explicit smooth curve `γ` (`t ∈ [1, 2]`) inside a `SmoothChart4D`:
1. **Explicit `SO(4)` Minimal-Angle Rotation (`s2bRotVec`, `s2bRotCLM`)**: double-reflection
   isometry mapping unit `u₀ ↦ u₁` whenever `1 + ⟪u₀, u₁⟫ ≠ 0`, `C^∞` in `u₁`, equal to `id` at
   `u₁ = u₀`.
2. **Smooth Moving Frame Along Any Immersed Curve (`s2b_exists_smooth_frame_along_curve`)**:
   transports any initial smooth basis `(v₁₀, v₂₀, γ', v₃₀)` along `γ` on `[a, b]` via finitely
   many `s2bRotVec` transitions smoothed by `Real.smoothTransition`.
3. **Endpoint Normal-Frame Twist (`s2b_twist_frame_end_transverse`)**: applies a 2D rotation in
   `span {v₁, v₂, v₃}` near `t = b` so `span {γ'(b), v₃(b)}` is transverse to `span {e₁, e₃}`
   (the exact tangent plane of `swarmParTorusMap` at `torusChordMap 0`).
4. **1-Jet-Matching 2-Chart Gluing & Tube Shrinking (`s2b_glue_strip_and_curve_chart`)**: blends
   `e₁` and `e₂` on `[1, 1 + δ_g]` (vanishing `χ'(t)` derivative term!) and shrinks `(R₀, ε₀)`
   via `generalized_tube_lemma` + `tube4d_bijective_fderiv_eventually` into a regular, globally
   injective 4D guide chart ready for `F3S2CenterlineGuideChart`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section SO4MinimalRotation

/-- Reflection across `w⊥` in `Euc4`. -/
def s2bRefl (w x : Euc4) : Euc4 :=
  x - ((2 * ⟪w, x⟫) / ‖w‖ ^ 2) • w

lemma s2bRefl_norm_sq {w : Euc4} (hw : w ≠ 0) (x : Euc4) :
    ‖s2bRefl w x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  unfold s2bRefl
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
    mul_pow, sq_abs, real_inner_comm x w]
  field_simp [hwn]
  ring

/-- Explicit double-reflection minimal-angle `SO(4)` rotation sending unit `u₀ ↦ u₁`
whenever `1 + ⟪u₀, u₁⟫ ≠ 0`. -/
def s2bRotVec (u₀ u₁ x : Euc4) : Euc4 :=
  x - (⟪u₀ + u₁, x⟫ / (1 + ⟪u₀, u₁⟫)) • (u₀ + u₁) + (2 * ⟪u₀, x⟫) • u₁

lemma s2bRotVec_eq_comp {u₀ u₁ : Euc4} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
    (hd : 1 + ⟪u₀, u₁⟫ ≠ 0) (x : Euc4) :
    s2bRotVec u₀ u₁ x = s2bRefl u₁ (s2bRefl (u₀ + u₁) x) := by
  have hsum : ‖u₀ + u₁‖ ^ 2 = 2 * (1 + ⟪u₀, u₁⟫) := by
    rw [norm_add_sq_real, h0, h1]; ring
  have h1sq : ‖u₁‖ ^ 2 = 1 := by rw [h1]; norm_num
  have h2ne : 2 * (1 + ⟪u₀, u₁⟫) ≠ 0 := mul_ne_zero (by norm_num) hd
  have hcoef : 2 * ⟪u₀ + u₁, x⟫ / ‖u₀ + u₁‖ ^ 2 = ⟪u₀ + u₁, x⟫ / (1 + ⟪u₀, u₁⟫) := by
    rw [hsum]; field_simp [hd]
  have hiu1 : ⟪u₁, u₀ + u₁⟫ = 1 + ⟪u₀, u₁⟫ := by
    rw [inner_add_right, real_inner_comm u₁ u₀, real_inner_self_eq_norm_sq, h1]; ring
  have hiu1_y : ⟪u₁, s2bRefl (u₀ + u₁) x⟫ = -⟪u₀, x⟫ := by
    unfold s2bRefl
    rw [hcoef, inner_sub_right, inner_smul_right, hiu1]
    have hdiv : ⟪u₀ + u₁, x⟫ / (1 + ⟪u₀, u₁⟫) * (1 + ⟪u₀, u₁⟫) = ⟪u₀ + u₁, x⟫ :=
      div_mul_cancel₀ _ hd
    rw [hdiv, inner_add_left]; ring
  unfold s2bRefl at hiu1_y ⊢
  rw [hcoef] at hiu1_y ⊢
  rw [hiu1_y, h1sq]
  unfold s2bRotVec
  simp only [div_one, mul_neg, neg_smul, sub_neg_eq_add]

lemma s2bRotVec_norm {u₀ u₁ : Euc4} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
    (hd : 1 + ⟪u₀, u₁⟫ ≠ 0) (x : Euc4) :
    ‖s2bRotVec u₀ u₁ x‖ = ‖x‖ := by
  have hw1 : u₁ ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
  have hw01 : u₀ + u₁ ≠ 0 := fun h => by
    have hsq : ‖u₀ + u₁‖ ^ 2 = 2 * (1 + ⟪u₀, u₁⟫) := by rw [norm_add_sq_real, h0, h1]; ring
    rw [h, norm_zero] at hsq; apply hd; linarith
  have hsq : ‖s2bRotVec u₀ u₁ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [s2bRotVec_eq_comp h0 h1 hd x, s2bRefl_norm_sq hw1, s2bRefl_norm_sq hw01]
  nlinarith [norm_nonneg (s2bRotVec u₀ u₁ x), norm_nonneg x]

lemma s2bRotVec_self {u₀ : Euc4} (h0 : ‖u₀‖ = 1) (x : Euc4) :
    s2bRotVec u₀ u₀ x = x := by
  have h1 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have h2 : ⟪u₀ + u₀, x⟫ = 2 * ⟪u₀, x⟫ := by rw [inner_add_left]; ring
  unfold s2bRotVec
  rw [h1, h2]
  have hdiv : 2 * ⟪u₀, x⟫ / (1 + 1 : ℝ) = ⟪u₀, x⟫ := by ring
  rw [hdiv, smul_add]
  have htwo : (2 * ⟪u₀, x⟫) • u₀ = ⟪u₀, x⟫ • u₀ + ⟪u₀, x⟫ • u₀ := by rw [two_mul, add_smul]
  rw [htwo]; abel

lemma s2bRotVec_apply_u0 {u₀ u₁ : Euc4} (h0 : ‖u₀‖ = 1) (_h1 : ‖u₁‖ = 1)
    (hd : 1 + ⟪u₀, u₁⟫ ≠ 0) :
    s2bRotVec u₀ u₁ u₀ = u₁ := by
  have hi0 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have hisum : ⟪u₀ + u₁, u₀⟫ = 1 + ⟪u₀, u₁⟫ := by
    rw [inner_add_left, hi0, real_inner_comm u₁ u₀]
  unfold s2bRotVec
  rw [hi0, hisum, div_self hd, one_smul, mul_one]
  have htwo : (2 : ℝ) • u₁ = u₁ + u₁ := by rw [two_smul]
  rw [htwo]; abel

/-- Linear map packaging of `s2bRotVec u₀ u₁`. -/
def s2bRotLM (u₀ u₁ : Euc4) : Euc4 →ₗ[ℝ] Euc4 where
  toFun := s2bRotVec u₀ u₁
  map_add' x y := by
    unfold s2bRotVec
    rw [inner_add_right, inner_add_right, add_div, add_smul, mul_add, add_smul]
    abel
  map_smul' c x := by
    unfold s2bRotVec
    simp only [RingHom.id_apply, inner_smul_right, mul_div_assoc, smul_sub, smul_add, smul_smul]
    ring_nf

lemma s2bRotLM_bijective {u₀ u₁ : Euc4} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
    (hd : 1 + ⟪u₀, u₁⟫ ≠ 0) :
    Function.Bijective (s2bRotLM u₀ u₁) := by
  have hinj : Function.Injective (s2bRotLM u₀ u₁) := by
    intro x y hxy
    have h0' : s2bRotVec u₀ u₁ (x - y) = 0 := by
      change s2bRotLM u₀ u₁ (x - y) = 0; rw [map_sub, hxy, sub_self]
    have hnorm := s2bRotVec_norm h0 h1 hd (x - y)
    rw [h0', norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end SO4MinimalRotation

section FrameTransport

/-- 4-column linear map `z ↦ z 0 • v₁ + z 1 • v₂ + z 2 • v₃ + z 3 • v₄` on `Euc4`. -/
def s2bFrameCLM (v₁ v₂ v₃ v₄ : Euc4) : Euc4 →L[ℝ] Euc4 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight v₁) +
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight v₂) +
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight v₃) +
  ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight v₄)

lemma s2bFrameCLM_apply (v₁ v₂ v₃ v₄ z : Euc4) :
    s2bFrameCLM v₁ v₂ v₃ v₄ z = z 0 • v₁ + z 1 • v₂ + z 2 • v₃ + z 3 • v₄ := by
  simp [s2bFrameCLM]

/-- 4×4 matrix of columns `(v₁, v₂, v₃, v₄)`. -/
def s2bFrameMat (v₁ v₂ v₃ v₄ : Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => match j with
    | 0 => v₁ i | 1 => v₂ i | 2 => v₃ i | 3 => v₄ i

lemma s2bFrameCLM_bijective_iff_det_ne_zero (v₁ v₂ v₃ v₄ : Euc4) :
    Function.Bijective (s2bFrameCLM v₁ v₂ v₃ v₄) ↔ (s2bFrameMat v₁ v₂ v₃ v₄).det ≠ 0 := by
  let e := EuclideanSpace.equiv (Fin 4) ℝ
  have hmul : ∀ z : Euc4, e (s2bFrameCLM v₁ v₂ v₃ v₄ z) =
      (s2bFrameMat v₁ v₂ v₃ v₄).mulVec (e z) := fun z => by
    ext i
    simp only [s2bFrameCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, s2bFrameMat]
    change z 0 * v₁ i + z 1 * v₂ i + z 2 * v₃ i + z 3 * v₄ i =
      v₁ i * z 0 + v₂ i * z 1 + v₃ i * z 2 + v₄ i * z 3
    ring
  have hbij_iff : Function.Bijective (s2bFrameCLM v₁ v₂ v₃ v₄) ↔
      Function.Bijective (Matrix.toLin' (s2bFrameMat v₁ v₂ v₃ v₄)) := by
    have hcomp : (Matrix.toLin' (s2bFrameMat v₁ v₂ v₃ v₄) : (Fin 4 → ℝ) → (Fin 4 → ℝ)) =
        e ∘ (s2bFrameCLM v₁ v₂ v₃ v₄) ∘ e.symm := by
      funext w; exact (hmul (e.symm w)).symm.trans (by simp)
    rw [hcomp]
    constructor
    · intro h; exact e.bijective.comp (h.comp e.symm.bijective)
    · intro h
      have h1 := e.symm.bijective.comp (h.comp e.bijective)
      convert h1 using 1
      funext z; simp
  rw [hbij_iff]
  constructor
  · intro hbij hdet
    obtain ⟨w, hw0, hwv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h0 : Matrix.toLin' (s2bFrameMat v₁ v₂ v₃ v₄) w = Matrix.toLin' (s2bFrameMat v₁ v₂ v₃ v₄) 0 := by
      simpa [Matrix.toLin'_apply] using hwv
    exact hw0 (hbij.1 h0)
  · intro hdet
    have hinj : Function.Injective (Matrix.toLin' (s2bFrameMat v₁ v₂ v₃ v₄)) := by
      intro x y hxy
      by_contra hne
      have h0 : (s2bFrameMat v₁ v₂ v₃ v₄).mulVec (x - y) = 0 := by
        have := congrArg (fun a => a - Matrix.toLin' (s2bFrameMat v₁ v₂ v₃ v₄) y) hxy
        simpa [Matrix.toLin'_apply, Matrix.mulVec_sub] using this
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, sub_ne_zero.mpr hne, h0⟩)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma s2bFrameMat_det_continuous :
    Continuous (fun p : Euc4 × Euc4 × Euc4 × Euc4 =>
      (s2bFrameMat p.1 p.2.1 p.2.2.1 p.2.2.2).det) := by
  have hEq : (fun p : Euc4 × Euc4 × Euc4 × Euc4 =>
      (s2bFrameMat p.1 p.2.1 p.2.2.1 p.2.2.2).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, s2bFrameMat p.1 p.2.1 p.2.2.1 p.2.2.2 (σ i) i :=
    funext fun p => by rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (σ 0)).continuous.comp continuous_fst
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (σ 1)).continuous.comp (continuous_fst.comp continuous_snd)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (σ 2)).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (σ 3)).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- Smooth 1D bump equal to `1` on `[a, b]` and `0` outside `(a - δ, b + δ)`. -/
def s2bIntervalBump (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - δ)) / δ) * (1 - Real.smoothTransition ((t - b) / δ))

lemma contDiff_s2bIntervalBump (a b δ : ℝ) : ContDiff ℝ ∞ (s2bIntervalBump a b δ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

lemma s2bIntervalBump_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ht1 : a ≤ t) (ht2 : t ≤ b) :
    s2bIntervalBump a b δ t = 1 := by
  unfold s2bIntervalBump
  have h1 : (1 : ℝ) ≤ (t - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : (t - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring

lemma s2bIntervalBump_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) :
    s2bIntervalBump a b δ t = 0 := by
  unfold s2bIntervalBump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]

lemma s2bIntervalBump_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) :
    s2bIntervalBump a b δ t = 0 := by
  unfold s2bIntervalBump
  have h2 : Real.smoothTransition ((t - b) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
  rw [h2, sub_self, mul_zero]

/-- Smooth cutoff extension of a function smooth on `Ioo lo hi` to all of `ℝ`, preserving values
verbatim on `[lo + δ, hi - δ]`. -/
private lemma s2b_extend_smooth_of_open
    {lo hi δ : ℝ} (hδ : 0 < δ) (_hgap : lo + 3 * δ < hi)
    {g : ℝ → Euc4} (hg : ContDiffOn ℝ ∞ g (Ioo lo hi)) :
    ∃ G : ℝ → Euc4, ContDiff ℝ ∞ G ∧ ∀ t ∈ Icc (lo + 2 * δ) (hi - 2 * δ), G t = g t := by
  let ψ : ℝ → ℝ := s2bIntervalBump (lo + 2 * δ) (hi - 2 * δ) δ
  let G : ℝ → Euc4 := fun t => if t ∈ Ioo lo hi then ψ t • g t else 0
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun t => ?_, fun t ht => ?_⟩
  · by_cases hm : t ∈ Ioo (lo + δ / 2) (hi - δ / 2)
    · have hsub : Ioo (lo + δ / 2) (hi - δ / 2) ⊆ Ioo lo hi := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hev : G =ᶠ[𝓝 t] fun s => ψ s • g s := by
        filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
        simp only [G, hsub hs, ↓reduceIte]
      exact ((contDiff_s2bIntervalBump _ _ _).contDiffAt.smul
        (hg.contDiffAt (isOpen_Ioo.mem_nhds (hsub hm)))).congr_of_eventuallyEq hev
    · have hout : t ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ t := by
        by_contra h; push Not at h; exact hm ⟨h.1, h.2⟩
      have hev : G =ᶠ[𝓝 t] fun _ => (0 : Euc4) := by
        rcases hout with hlo | hhi
        · filter_upwards [isOpen_Iio.mem_nhds (show t < lo + δ by linarith)] with s hs
          by_cases hI : s ∈ Ioo lo hi
          · simp only [G, hI, ↓reduceIte, ψ]
            rw [s2bIntervalBump_eq_zero_of_le hδ (by linarith [show s < lo + δ from hs]), zero_smul]
          · simp only [G, hI, ↓reduceIte]
        · filter_upwards [isOpen_Ioi.mem_nhds (show hi - δ < t by linarith)] with s hs
          by_cases hI : s ∈ Ioo lo hi
          · simp only [G, hI, ↓reduceIte, ψ]
            rw [s2bIntervalBump_eq_zero_of_ge hδ (by linarith [show hi - δ < s from hs]), zero_smul]
          · simp only [G, hI, ↓reduceIte]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hI : t ∈ Ioo lo hi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [G, hI, ↓reduceIte, ψ]
    rw [s2bIntervalBump_eq_one hδ ht.1 ht.2, one_smul]

/-- Rotated frame `(R v₁, R v₂, w₁, R v₃)` is bijective whenever `(v₁, v₂, w₀, v₃)` is bijective
and `R = s2bRotLM (w₀/‖w₀‖) (w₁/‖w₁‖)` is defined. -/
private lemma s2b_rotFrame_bijective {v₁ v₂ v₃ w₀ w₁ : Euc4}
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    (hdot : 1 + ⟪‖w₀‖⁻¹ • w₀, ‖w₁‖⁻¹ • w₁⟫ ≠ 0)
    (hbase : Function.Bijective (s2bFrameCLM v₁ v₂ w₀ v₃)) :
    Function.Bijective (s2bFrameCLM
      (s2bRotVec (‖w₀‖⁻¹ • w₀) (‖w₁‖⁻¹ • w₁) v₁)
      (s2bRotVec (‖w₀‖⁻¹ • w₀) (‖w₁‖⁻¹ • w₁) v₂)
      w₁
      (s2bRotVec (‖w₀‖⁻¹ • w₀) (‖w₁‖⁻¹ • w₁) v₃)) := by
  let u₀ : Euc4 := ‖w₀‖⁻¹ • w₀
  let u₁ : Euc4 := ‖w₁‖⁻¹ • w₁
  have h0_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have h1_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp only [u₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0_pos.ne']
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1_pos.ne']
  have hrot_bij := s2bRotLM_bijective hu₀ hu₁ hdot
  let sc : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 (fun i : Fin 4 => if i = 2 then z 2 * (‖w₁‖ / ‖w₀‖) else z i)
  let scInv : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 (fun i : Fin 4 => if i = 2 then z 2 * (‖w₀‖ / ‖w₁‖) else z i)
  have hsc_bij : Function.Bijective sc :=
    Function.bijective_iff_has_inverse.mpr ⟨scInv,
      fun z => by
        ext i; change (if i = 2 then (if (2 : Fin 4) = 2 then z 2 * (‖w₁‖ / ‖w₀‖) else z 2) * (‖w₀‖ / ‖w₁‖)
          else if i = 2 then z 2 * (‖w₁‖ / ‖w₀‖) else z i) = z i
        by_cases h : i = 2
        · subst h; simp only [↓reduceIte]
          rw [mul_assoc, div_mul_div_cancel₀ h0_pos.ne', div_self h1_pos.ne', mul_one]
        · simp only [h, ↓reduceIte],
      fun z => by
        ext i; change (if i = 2 then (if (2 : Fin 4) = 2 then z 2 * (‖w₀‖ / ‖w₁‖) else z 2) * (‖w₁‖ / ‖w₀‖)
          else if i = 2 then z 2 * (‖w₀‖ / ‖w₁‖) else z i) = z i
        by_cases h : i = 2
        · subst h; simp only [↓reduceIte]
          rw [mul_assoc, div_mul_div_cancel₀ h1_pos.ne', div_self h0_pos.ne', mul_one]
        · simp only [h, ↓reduceIte]⟩
  have hcomp : (s2bFrameCLM (s2bRotVec u₀ u₁ v₁) (s2bRotVec u₀ u₁ v₂) w₁ (s2bRotVec u₀ u₁ v₃) : Euc4 → Euc4) =
      (s2bRotLM u₀ u₁) ∘ (s2bFrameCLM v₁ v₂ w₀ v₃) ∘ sc := by
    funext z
    have hsc0 : sc z 0 = z 0 := by simp [sc]
    have hsc1 : sc z 1 = z 1 := by simp [sc]
    have hsc2 : sc z 2 = z 2 * (‖w₁‖ / ‖w₀‖) := by simp [sc]
    have hsc3 : sc z 3 = z 3 := by simp [sc]
    change z 0 • s2bRotLM u₀ u₁ v₁ + z 1 • s2bRotLM u₀ u₁ v₂ + z 2 • w₁ + z 3 • s2bRotLM u₀ u₁ v₃ =
      s2bRotLM u₀ u₁ (sc z 0 • v₁ + sc z 1 • v₂ + sc z 2 • w₀ + sc z 3 • v₃)
    rw [hsc0, hsc1, hsc2, hsc3, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    have hrot_w : s2bRotLM u₀ u₁ w₀ = ‖w₀‖ • u₁ := by
      have h1 : w₀ = ‖w₀‖ • u₀ := by dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ h0_pos.ne', one_smul]
      calc s2bRotLM u₀ u₁ w₀ = s2bRotLM u₀ u₁ (‖w₀‖ • u₀) := congrArg (s2bRotLM u₀ u₁) h1
        _ = ‖w₀‖ • s2bRotVec u₀ u₁ u₀ := map_smul _ _ _
        _ = ‖w₀‖ • u₁ := congrArg (‖w₀‖ • ·) (s2bRotVec_apply_u0 hu₀ hu₁ hdot)
    rw [hrot_w, smul_smul]
    have hfac : (z 2 * (‖w₁‖ / ‖w₀‖) * ‖w₀‖) • u₁ = z 2 • w₁ := by
      dsimp only [u₁]; rw [smul_smul]
      congr 1; rw [mul_assoc (z 2), div_mul_cancel₀ _ h0_pos.ne', mul_assoc, mul_inv_cancel₀ h1_pos.ne', mul_one]
    rw [hfac]
  rw [hcomp]; exact hrot_bij.comp (hbase.comp hsc_bij)

/-- Single-step smooth extension of a moving frame `(v₁, v₂, deriv γ, v₃)` across an interval
`[c, d]` where `1 + ⟪u(c), u(t)⟫ > 0`! -/
private lemma s2b_extend_frame_step
    {γ : ℝ → Euc4} (hγ : ContDiff ℝ ∞ γ) {a c d η₀ : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hη₀ : 0 < η₀)
    (hγ_ne : ∀ t ∈ Ioo (c - η₀) (d + η₀), deriv γ t ≠ 0)
    (hdot_pos : ∀ t ∈ Ioo (c - η₀) (d + η₀), 0 < 1 + ⟪(‖deriv γ c‖⁻¹ • deriv γ c), (‖deriv γ t‖⁻¹ • deriv γ t)⟫)
    {v₁ v₂ v₃ : ℝ → Euc4} (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂) (hv₃ : ContDiff ℝ ∞ v₃)
    (hFrame_c : ∀ t ∈ Icc a (c + η₀),
      Function.Bijective (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t))) :
    ∃ (v₁' v₂' v₃' : ℝ → Euc4) (η₁ : ℝ),
      0 < η₁ ∧ ContDiff ℝ ∞ v₁' ∧ ContDiff ℝ ∞ v₂' ∧ ContDiff ℝ ∞ v₃' ∧
      (∀ t ≤ c, v₁' t = v₁ t ∧ v₂' t = v₂ t ∧ v₃' t = v₃ t) ∧
      (∀ t ∈ Icc a (d + η₁),
        Function.Bijective (s2bFrameCLM (v₁' t) (v₂' t) (deriv γ t) (v₃' t))) := by
  let u : ℝ → Euc4 := fun t => ‖deriv γ t‖⁻¹ • deriv γ t
  have hγ'_cd : ContDiff ℝ ∞ (deriv γ) :=
    contDiffOn_univ.mp (hγ.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hu_cd : ContDiffOn ℝ ∞ u (Ioo (c - η₀) (d + η₀)) := by
    have hnorm : ContDiffOn ℝ ∞ (fun t => ‖deriv γ t‖) (Ioo (c - η₀) (d + η₀)) :=
      hγ'_cd.contDiffOn.norm ℝ (fun t ht => hγ_ne t ht)
    have hinv : ContDiffOn ℝ ∞ (fun t => ‖deriv γ t‖⁻¹) (Ioo (c - η₀) (d + η₀)) :=
      hnorm.inv (fun t ht => norm_ne_zero_iff.mpr (hγ_ne t ht))
    exact hinv.smul hγ'_cd.contDiffOn
  let w_rot (x : Euc4) (t : ℝ) : Euc4 := s2bRotVec (u c) (u t) x
  have hw_cd : ∀ x : Euc4, ContDiffOn ℝ ∞ (w_rot x) (Ioo (c - η₀) (d + η₀)) := fun x => by
    unfold w_rot s2bRotVec
    have hsum : ContDiffOn ℝ ∞ (fun t => u c + u t) (Ioo (c - η₀) (d + η₀)) := contDiffOn_const.add hu_cd
    have hnum : ContDiffOn ℝ ∞ (fun t => ⟪u c + u t, x⟫) (Ioo (c - η₀) (d + η₀)) :=
      hsum.inner ℝ contDiffOn_const
    have hden : ContDiffOn ℝ ∞ (fun t => 1 + ⟪u c, u t⟫) (Ioo (c - η₀) (d + η₀)) :=
      contDiffOn_const.add (contDiffOn_const.inner ℝ hu_cd)
    have hq : ContDiffOn ℝ ∞ (fun t => ⟪u c + u t, x⟫ / (1 + ⟪u c, u t⟫)) (Ioo (c - η₀) (d + η₀)) :=
      hnum.div hden fun t ht => (hdot_pos t ht).ne'
    exact (contDiffOn_const.sub (hq.smul hsum)).add ((contDiffOn_const (c := 2 * ⟪u c, x⟫)).smul hu_cd)
  let δ_ext : ℝ := η₀ / 4
  have hδe0 : 0 < δ_ext := by positivity
  have hgap : (c - η₀) + 3 * δ_ext < d + η₀ := by dsimp only [δ_ext]; linarith
  obtain ⟨g₁, hg₁_cd, hg₁_eq⟩ := s2b_extend_smooth_of_open hδe0 hgap (hw_cd (v₁ c))
  obtain ⟨g₂, hg₂_cd, hg₂_eq⟩ := s2b_extend_smooth_of_open hδe0 hgap (hw_cd (v₂ c))
  obtain ⟨g₃, hg₃_cd, hg₃_eq⟩ := s2b_extend_smooth_of_open hδe0 hgap (hw_cd (v₃ c))
  have huc_norm : ‖u c‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ_ne c ⟨by linarith, by linarith⟩))]
  have hc_in : c ∈ Icc (c - η₀ + 2 * δ_ext) (d + η₀ - 2 * δ_ext) := by
    dsimp only [δ_ext]; constructor <;> linarith
  have hg_at_c : g₁ c = v₁ c ∧ g₂ c = v₂ c ∧ g₃ c = v₃ c := by
    refine ⟨(hg₁_eq c hc_in).trans (s2bRotVec_self huc_norm _),
      (hg₂_eq c hc_in).trans (s2bRotVec_self huc_norm _),
      (hg₃_eq c hc_in).trans (s2bRotVec_self huc_norm _)⟩
  -- Choose blending width `δ_b ∈ (0, min (η₀/4) (d - c))` so `(1 - λ) v + λ g` stays bijective on `[c, c + δ_b]`!
  let F_det : ℝ × ℝ → ℝ := fun p =>
    (s2bFrameMat
      ((1 - p.2) • v₁ p.1 + p.2 • g₁ p.1)
      ((1 - p.2) • v₂ p.1 + p.2 • g₂ p.1)
      (deriv γ p.1)
      ((1 - p.2) • v₃ p.1 + p.2 • g₃ p.1)).det
  have hFdet_cont : Continuous F_det := by
    have h1 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • v₁ p.1 + p.2 • g₁ p.1) :=
      ((continuous_const.sub continuous_snd).smul (hv₁.continuous.comp continuous_fst)).add
        (continuous_snd.smul (hg₁_cd.continuous.comp continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • v₂ p.1 + p.2 • g₂ p.1) :=
      ((continuous_const.sub continuous_snd).smul (hv₂.continuous.comp continuous_fst)).add
        (continuous_snd.smul (hg₂_cd.continuous.comp continuous_fst))
    have h3 : Continuous (fun p : ℝ × ℝ => deriv γ p.1) := hγ'_cd.continuous.comp continuous_fst
    have h4 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • v₃ p.1 + p.2 • g₃ p.1) :=
      ((continuous_const.sub continuous_snd).smul (hv₃.continuous.comp continuous_fst)).add
        (continuous_snd.smul (hg₃_cd.continuous.comp continuous_fst))
    exact s2bFrameMat_det_continuous.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))
  have hFdet_c : ∀ l ∈ Icc (0 : ℝ) 1, F_det (c, l) ≠ 0 := fun l _ => by
    have hsimp : (1 - l) • v₁ c + l • g₁ c = v₁ c ∧
        (1 - l) • v₂ c + l • g₂ c = v₂ c ∧
        (1 - l) • v₃ c + l • g₃ c = v₃ c := by
      rw [hg_at_c.1, hg_at_c.2.1, hg_at_c.2.2]
      refine ⟨by rw [← add_smul]; simp, by rw [← add_smul]; simp, by rw [← add_smul]; simp⟩
    dsimp only [F_det]; rw [hsimp.1, hsimp.2.1, hsimp.2.2]
    exact (s2bFrameCLM_bijective_iff_det_ne_zero _ _ _ _).mp (hFrame_c c ⟨hac, by linarith⟩)
  have hU_open : IsOpen {p : ℝ × ℝ | F_det p ≠ 0} := (isClosed_eq hFdet_cont continuous_const).isOpen_compl
  have hTube : ({c} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ {p : ℝ × ℝ | F_det p ≠ 0} := by
    rintro ⟨t, l⟩ ⟨ht, hl⟩; change t = c at ht; subst ht; exact hFdet_c l hl
  obtain ⟨U_t, V_l, hUt_open, _, hcUt, hIccV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU_open hTube
  obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hUt_open c (hcUt rfl)
  let δ_b : ℝ := min (r_b / 2) (min (η₀ / 4) ((d - c) / 2))
  have hδb0 : 0 < δ_b := lt_min (half_pos hrb0) (lt_min (by positivity) (by linarith))
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - c) / δ_b)
  have hχ_cd : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ_b)
  let v₁' : ℝ → Euc4 := fun t => (1 - χ t) • v₁ t + χ t • g₁ t
  let v₂' : ℝ → Euc4 := fun t => (1 - χ t) • v₂ t + χ t • g₂ t
  let v₃' : ℝ → Euc4 := fun t => (1 - χ t) • v₃ t + χ t • g₃ t
  refine ⟨v₁', v₂', v₃', η₀ / 4, by positivity,
    ((contDiff_const.sub hχ_cd).smul hv₁).add (hχ_cd.smul hg₁_cd),
    ((contDiff_const.sub hχ_cd).smul hv₂).add (hχ_cd.smul hg₂_cd),
    ((contDiff_const.sub hχ_cd).smul hv₃).add (hχ_cd.smul hg₃_cd), ?_, ?_⟩
  · intro t ht
    have hχ0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδb0.le)
    simp [v₁', v₂', v₃', hχ0]
  · intro t ht
    by_cases ht1 : t ≤ c
    · have hχ0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδb0.le)
      simp only [v₁', v₂', v₃', hχ0, sub_zero, one_smul, zero_smul, add_zero]
      exact hFrame_c t ⟨ht.1, by linarith⟩
    · by_cases ht2 : t ≤ c + δ_b
      · have htU : t ∈ U_t := hrb_sub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          have h1 : δ_b ≤ r_b / 2 := min_le_left _ _
          linarith)
        have hχI : χ t ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have hdet_ne : F_det (t, χ t) ≠ 0 := hUV ⟨htU, hIccV hχI⟩
        exact (s2bFrameCLM_bijective_iff_det_ne_zero (v₁' t) (v₂' t) (deriv γ t) (v₃' t)).mpr hdet_ne
      · have hχ1 : χ t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδb0).mpr (by linarith))
        simp only [v₁', v₂', v₃', hχ1, sub_self, zero_smul, zero_add, one_smul]
        have ht_in : t ∈ Icc (c - η₀ + 2 * δ_ext) (d + η₀ - 2 * δ_ext) := by
          dsimp only [δ_ext]; constructor <;> linarith [ht.2]
        have ht_oo : t ∈ Ioo (c - η₀) (d + η₀) := ⟨by linarith, by linarith [ht.2]⟩
        rw [hg₁_eq t ht_in, hg₂_eq t ht_in, hg₃_eq t ht_in]
        exact s2b_rotFrame_bijective (hγ_ne c ⟨by linarith, by linarith⟩) (hγ_ne t ht_oo)
          (hdot_pos t ht_oo).ne' (hFrame_c c ⟨hac, by linarith⟩)

/-- **Global Smooth Moving Frame Along Any Immersed Curve (`s2b_exists_smooth_frame_along_curve`)**:
Extends any initial smooth basis `(v₁₀, v₂₀, deriv γ, v₃₀)` on `[a, a + δ_init]` across all of
`[a, b]`, fixing `(-∞, a + δ_init / 2]` identically! -/
theorem s2b_exists_smooth_frame_along_curve
    {γ : ℝ → Euc4} (hγ : ContDiff ℝ ∞ γ) {a b δ_init : ℝ}
    (hδ0 : 0 < δ_init) (hab : a + δ_init < b)
    (hγ_ne : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    {v₁₀ v₂₀ v₃₀ : ℝ → Euc4}
    (hv₁₀ : ContDiff ℝ ∞ v₁₀) (hv₂₀ : ContDiff ℝ ∞ v₂₀) (hv₃₀ : ContDiff ℝ ∞ v₃₀)
    (hInit : ∀ t ∈ Icc a (a + δ_init),
      Function.Bijective (s2bFrameCLM (v₁₀ t) (v₂₀ t) (deriv γ t) (v₃₀ t))) :
    ∃ v₁ v₂ v₃ : ℝ → Euc4,
      ContDiff ℝ ∞ v₁ ∧ ContDiff ℝ ∞ v₂ ∧ ContDiff ℝ ∞ v₃ ∧
      (∀ t ≤ a + δ_init / 2, v₁ t = v₁₀ t ∧ v₂ t = v₂₀ t ∧ v₃ t = v₃₀ t) ∧
      (∀ t ∈ Icc a b, Function.Bijective (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t))) := by
  have hγ'_cd : ContDiff ℝ ∞ (deriv γ) :=
    contDiffOn_univ.mp (hγ.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  -- Enlarge `[a, b]` slightly so `deriv γ ≠ 0` on an open interval `(a - ε_0, b + ε_0)`
  have hne_open : IsOpen {t : ℝ | deriv γ t ≠ 0} := (isClosed_eq hγ'_cd.continuous continuous_const).isOpen_compl
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := isCompact_Icc.exists_thickening_subset_open hne_open hγ_ne
  let u : ℝ → Euc4 := fun t => ‖deriv γ t‖⁻¹ • deriv γ t
  have hu_cont : ContinuousOn u (Icc (a - ε₀ / 2) (b + ε₀ / 2)) := by
    have hinv : ContinuousOn (fun t => ‖deriv γ t‖⁻¹) (Icc (a - ε₀ / 2) (b + ε₀ / 2)) := by
      refine ContinuousOn.inv₀ hγ'_cd.continuous.norm.continuousOn fun t ht => norm_ne_zero_iff.mpr ?_
      exact hε₀_sub (Metric.mem_thickening_iff.mpr ⟨min (max t a) b,
        ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩, by
        rw [Real.dist_eq]; rcases le_total t a with hta | hat
        · rw [max_eq_right hta, min_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith [ht.1]
        · rw [max_eq_left hat]; rcases le_total t b with htb | hbt
          · rw [min_eq_left htb, sub_self, abs_zero]; exact hε₀_pos
          · rw [min_eq_right hbt, abs_of_nonneg (by linarith)]; linarith [ht.2]⟩)
    exact hinv.smul hγ'_cd.continuous.continuousOn
  have hu_unif := isCompact_Icc.uniformContinuousOn_of_continuous hu_cont
  rw [Metric.uniformContinuousOn_iff] at hu_unif
  obtain ⟨δ_u, hδu0, hδu_spec⟩ := hu_unif (1 / 2) (by norm_num)
  let a₀ : ℝ := a + δ_init / 2
  have ha₀_lt : a₀ < b := by dsimp only [a₀]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a₀) / min (δ_u / 2) (ε₀ / 4))
  let M_step : ℕ := max N 1
  have hM_pos : (0 : ℝ) < (M_step : ℝ) := by positivity
  let h : ℝ := (b - a₀) / (M_step : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM_pos
  have hh_lt_du : h < δ_u / 2 := by
    have hM_ge : (N : ℝ) ≤ (M_step : ℝ) := by exact_mod_cast le_max_left N 1
    have hmin_pos : 0 < min (δ_u / 2) (ε₀ / 4) := lt_min (half_pos hδu0) (by positivity)
    have hlt1 : (b - a₀) / (M_step : ℝ) < min (δ_u / 2) (ε₀ / 4) := by
      rw [div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hmin_pos).mp hN
      nlinarith
    exact hlt1.trans_le (min_le_left _ _)
  have hh_lt_eps : h < ε₀ / 4 := by
    have hM_ge : (N : ℝ) ≤ (M_step : ℝ) := by exact_mod_cast le_max_left N 1
    have hmin_pos : 0 < min (δ_u / 2) (ε₀ / 4) := lt_min (half_pos hδu0) (by positivity)
    have hlt1 : (b - a₀) / (M_step : ℝ) < min (δ_u / 2) (ε₀ / 4) := by
      rw [div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hmin_pos).mp hN
      nlinarith
    exact hlt1.trans_le (min_le_right _ _)
  -- Induct on `k ≤ M_step` extending from `a₀` to `a₀ + k * h`
  have hind : ∀ k : ℕ, k ≤ M_step →
      ∃ (v₁ v₂ v₃ : ℝ → Euc4) (η_k : ℝ),
        0 < η_k ∧ ContDiff ℝ ∞ v₁ ∧ ContDiff ℝ ∞ v₂ ∧ ContDiff ℝ ∞ v₃ ∧
        (∀ t ≤ a₀, v₁ t = v₁₀ t ∧ v₂ t = v₂₀ t ∧ v₃ t = v₃₀ t) ∧
        (∀ t ∈ Icc a (a₀ + (k : ℝ) * h + η_k),
          Function.Bijective (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨v₁₀, v₂₀, v₃₀, δ_init / 2, half_pos hδ0, hv₁₀, hv₂₀, hv₃₀,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun t ht => hInit t ⟨ht.1, by dsimp only [a₀] at ht; linarith [ht.2]⟩⟩
    | succ k ih =>
      obtain ⟨v₁, v₂, v₃, η_k, hηk0, hv₁, hv₂, hv₃, hfix, hFr⟩ := ih (Nat.le_of_succ_le hk)
      let c : ℝ := a₀ + (k : ℝ) * h
      let d : ℝ := a₀ + ((k + 1 : ℕ) : ℝ) * h
      have hcd : c < d := by dsimp only [c, d]; push_cast; linarith
      have hd_le_b : d ≤ b := by
        dsimp only [d, h]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ (M_step : ℝ) := by exact_mod_cast hk
        have : ((k + 1 : ℕ) : ℝ) * ((b - a₀) / (M_step : ℝ)) ≤ b - a₀ := by
          rw [mul_div_assoc']; exact (div_le_iff₀ hM_pos).mpr (by nlinarith [ha₀_lt])
        linarith
      let η_step : ℝ := min η_k (min (δ_u / 4) (ε₀ / 4))
      have hηs0 : 0 < η_step := lt_min hηk0 (lt_min (by positivity) (by positivity))
      have hsub_ext : ∀ t ∈ Ioo (c - η_step) (d + η_step), t ∈ Icc (a - ε₀ / 2) (b + ε₀ / 2) := fun t ht => by
        have hηe : η_step ≤ ε₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have hc_ge : a ≤ c := by dsimp only [c, a₀]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hne_step : ∀ t ∈ Ioo (c - η_step) (d + η_step), deriv γ t ≠ 0 := fun t ht => by
        have hI := hsub_ext t ht
        exact hε₀_sub (Metric.mem_thickening_iff.mpr ⟨min (max t a) b,
          ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩, by
          rw [Real.dist_eq]; rcases le_total t a with hta | hat
          · rw [max_eq_right hta, min_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith [hI.1]
          · rw [max_eq_left hat]; rcases le_total t b with htb | hbt
            · rw [min_eq_left htb, sub_self, abs_zero]; exact hε₀_pos
            · rw [min_eq_right hbt, abs_of_nonneg (by linarith)]; linarith [hI.2]⟩)
      have hdot_step : ∀ t ∈ Ioo (c - η_step) (d + η_step),
          0 < 1 + ⟪u c, u t⟫ := fun t ht => by
        have hηu : η_step ≤ δ_u / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hdist : dist t c < δ_u := by
          rw [Real.dist_eq, abs_lt]
          have hd_eq : d - c = h := by dsimp only [c, d]; push_cast; ring
          constructor <;> linarith [ht.1, ht.2]
        have hc_in : c ∈ Icc (a - ε₀ / 2) (b + ε₀ / 2) := hsub_ext c ⟨by linarith, by linarith⟩
        have hdu := hδu_spec t (hsub_ext t ht) c hc_in hdist
        rw [dist_eq_norm] at hdu
        have huc1 : ‖u c‖ = 1 := by
          dsimp only [u]; rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne_step c ⟨by linarith, by linarith⟩))]
        have hut1 : ‖u t‖ = 1 := by
          dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne_step t ht))]
        have hsq : ‖u t - u c‖ ^ 2 = 2 - 2 * ⟪u c, u t⟫ := by
          rw [norm_sub_sq_real, hut1, huc1, real_inner_comm]; ring
        have hlt_sq : ‖u t - u c‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (u t - u c)]
        linarith
      obtain ⟨v₁', v₂', v₃', η₁, hη₁0, hv₁', hv₂', hv₃', hfix', hFr'⟩ :=
        s2b_extend_frame_step hγ (show a ≤ c by dsimp only [c, a₀]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
          hcd hηs0 hne_step hdot_step hv₁ hv₂ hv₃
          (fun t ht => hFr t ⟨ht.1, by linarith [ht.2, min_le_left η_k (min (δ_u / 4) (ε₀ / 4))]⟩)
      refine ⟨v₁', v₂', v₃', η₁, hη₁0, hv₁', hv₂', hv₃', fun t ht => ?_, hFr'⟩
      have htc : t ≤ c := ht.trans (by dsimp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have h1 := hfix' t htc; have h2 := hfix t ht
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  obtain ⟨v₁, v₂, v₃, η_f, hηf0, hv₁, hv₂, hv₃, hfix, hFr⟩ := hind M_step le_rfl
  have hend : a₀ + (M_step : ℝ) * h = b := by
    dsimp only [h]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  exact ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hfix, fun t ht => hFr t ⟨ht.1, by linarith [ht.2, hend]⟩⟩

/-- **Endpoint Normal-Frame Twist (`s2b_twist_frame_end_transverse`)**:
Applies a smooth 2D rotation inside `span {v₁, v₂, v₃}` supported on `[b - δ_tw, ∞)` so that
at `t = b`, `(deriv γ b) 0 * (v₃' b) 2 - (deriv γ b) 2 * (v₃' b) 0 ≠ 0` (making
`span {deriv γ b, v₃' b}` transverse to `span {e₁, e₃}`!). -/
theorem s2b_twist_frame_end_transverse
    {γ v₁ v₂ v₃ : ℝ → Euc4} {a b δ_tw : ℝ}
    (hδ0 : 0 < δ_tw) (hab : a + δ_tw < b)
    (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂) (hv₃ : ContDiff ℝ ∞ v₃)
    (hFr : ∀ t ∈ Icc a b, Function.Bijective (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t)))
    (hγb_02 : (deriv γ b) 0 ≠ 0 ∨ (deriv γ b) 2 ≠ 0) :
    ∃ v₁' v₂' v₃' : ℝ → Euc4,
      ContDiff ℝ ∞ v₁' ∧ ContDiff ℝ ∞ v₂' ∧ ContDiff ℝ ∞ v₃' ∧
      (∀ t ≤ b - δ_tw, v₁' t = v₁ t ∧ v₂' t = v₂ t ∧ v₃' t = v₃ t) ∧
      (∀ t ∈ Icc a b, Function.Bijective (s2bFrameCLM (v₁' t) (v₂' t) (deriv γ t) (v₃' t))) ∧
      ((deriv γ b) 0 * (v₃' b) 2 - (deriv γ b) 2 * (v₃' b) 0 ≠ 0) := by
  let L : Euc4 → ℝ := fun w => (deriv γ b) 0 * w 2 - (deriv γ b) 2 * w 0
  have hSome : L (v₃ b) ≠ 0 ∨ L (v₁ b) ≠ 0 ∨ L (v₂ b) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨h3, h1, h2⟩ := hall
    let w₀ : Euc4 := WithLp.toLp 2 ![-((deriv γ b) 2), 0, (deriv γ b) 0, 0]
    obtain ⟨z, hz⟩ := (hFr b ⟨by linarith, le_rfl⟩).2 w₀
    have hLlin : ∀ a b c d : Euc4, ∀ x0 x1 x2 x3 : ℝ,
        L (x0 • a + x1 • b + x2 • c + x3 • d) =
          x0 * L a + x1 * L b + x2 * L c + x3 * L d := fun a b c d x0 x1 x2 x3 => by
      dsimp only [L]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hLw : L w₀ = (deriv γ b) 0 ^ 2 + (deriv γ b) 2 ^ 2 := by
      dsimp only [L, w₀]; simp only [Matrix.cons_val_zero, Matrix.cons_val]; ring
    have hLγ : L (deriv γ b) = 0 := by dsimp only [L]; ring
    have hLz : L w₀ = 0 := by
      rw [← hz, s2bFrameCLM_apply, hLlin, h1, h2, hLγ, h3]; ring
    rw [hLw] at hLz
    rcases hγb_02 with h0 | h2'
    · exact h0 (by nlinarith [sq_nonneg ((deriv γ b) 0), sq_nonneg ((deriv γ b) 2)])
    · exact h2' (by nlinarith [sq_nonneg ((deriv γ b) 0), sq_nonneg ((deriv γ b) 2)])
  let θ : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - (b - δ_tw)) / δ_tw)
  have hθ_cd : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ_tw))
  have hθ_zero : ∀ t ≤ b - δ_tw, θ t = 0 := fun t ht => by
    dsimp only [θ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le), mul_zero]
  have hθ_end : θ b = Real.pi / 2 := by
    dsimp only [θ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith)), mul_one]
  rcases hSome with h3 | h1 | h2
  · exact ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, fun _ _ => ⟨rfl, rfl, rfl⟩, hFr, h3⟩
  · -- Rotate `(v₁, v₃)` by `θ(t)`
    let v₁' : ℝ → Euc4 := fun t => Real.cos (θ t) • v₁ t - Real.sin (θ t) • v₃ t
    let v₃' : ℝ → Euc4 := fun t => Real.sin (θ t) • v₁ t + Real.cos (θ t) • v₃ t
    refine ⟨v₁', v₂, v₃',
      ((Real.contDiff_cos.comp hθ_cd).smul hv₁).sub ((Real.contDiff_sin.comp hθ_cd).smul hv₃),
      hv₂,
      ((Real.contDiff_sin.comp hθ_cd).smul hv₁).add ((Real.contDiff_cos.comp hθ_cd).smul hv₃),
      fun t ht => by simp [v₁', v₃', hθ_zero t ht], fun t ht => ?_, ?_⟩
    · let R : Euc4 → Euc4 := fun z =>
        WithLp.toLp 2 ![z 0 * Real.cos (θ t) + z 3 * Real.sin (θ t), z 1, z 2,
          -z 0 * Real.sin (θ t) + z 3 * Real.cos (θ t)]
      let Rinv : Euc4 → Euc4 := fun z =>
        WithLp.toLp 2 ![z 0 * Real.cos (θ t) - z 3 * Real.sin (θ t), z 1, z 2,
          z 0 * Real.sin (θ t) + z 3 * Real.cos (θ t)]
      have hR_bij : Function.Bijective R :=
        Function.bijective_iff_has_inverse.mpr ⟨Rinv,
          fun z => by
            ext i; fin_cases i
            · simp [R, Rinv]; linear_combination z 0 * Real.sin_sq_add_cos_sq (θ t)
            · simp [R, Rinv]
            · simp [R, Rinv]
            · simp [R, Rinv]; linear_combination z 3 * Real.sin_sq_add_cos_sq (θ t),
          fun z => by
            ext i; fin_cases i
            · simp [R, Rinv]; linear_combination z 0 * Real.sin_sq_add_cos_sq (θ t)
            · simp [R, Rinv]
            · simp [R, Rinv]
            · simp [R, Rinv]; linear_combination z 3 * Real.sin_sq_add_cos_sq (θ t)⟩
      have hcomp : (s2bFrameCLM (v₁' t) (v₂ t) (deriv γ t) (v₃' t) : Euc4 → Euc4) =
          (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t)) ∘ R := by
        funext z; simp only [Function.comp_apply, s2bFrameCLM_apply, R, v₁', v₃']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        module
      rw [hcomp]; exact (hFr t ht).comp hR_bij
    · simpa [v₃', hθ_end, Real.sin_pi_div_two, Real.cos_pi_div_two] using h1
  · -- Rotate `(v₂, v₃)` by `θ(t)`
    let v₂' : ℝ → Euc4 := fun t => Real.cos (θ t) • v₂ t - Real.sin (θ t) • v₃ t
    let v₃' : ℝ → Euc4 := fun t => Real.sin (θ t) • v₂ t + Real.cos (θ t) • v₃ t
    refine ⟨v₁, v₂', v₃',
      hv₁,
      ((Real.contDiff_cos.comp hθ_cd).smul hv₂).sub ((Real.contDiff_sin.comp hθ_cd).smul hv₃),
      ((Real.contDiff_sin.comp hθ_cd).smul hv₂).add ((Real.contDiff_cos.comp hθ_cd).smul hv₃),
      fun t ht => by simp [v₂', v₃', hθ_zero t ht], fun t ht => ?_, ?_⟩
    · let R : Euc4 → Euc4 := fun z =>
        WithLp.toLp 2 ![z 0, z 1 * Real.cos (θ t) + z 3 * Real.sin (θ t), z 2,
          -z 1 * Real.sin (θ t) + z 3 * Real.cos (θ t)]
      let Rinv : Euc4 → Euc4 := fun z =>
        WithLp.toLp 2 ![z 0, z 1 * Real.cos (θ t) - z 3 * Real.sin (θ t), z 2,
          z 1 * Real.sin (θ t) + z 3 * Real.cos (θ t)]
      have hR_bij : Function.Bijective R :=
        Function.bijective_iff_has_inverse.mpr ⟨Rinv,
          fun z => by
            ext i; fin_cases i
            · simp [R, Rinv]
            · simp [R, Rinv]; linear_combination z 1 * Real.sin_sq_add_cos_sq (θ t)
            · simp [R, Rinv]
            · simp [R, Rinv]; linear_combination z 3 * Real.sin_sq_add_cos_sq (θ t),
          fun z => by
            ext i; fin_cases i
            · simp [R, Rinv]
            · simp [R, Rinv]; linear_combination z 1 * Real.sin_sq_add_cos_sq (θ t)
            · simp [R, Rinv]
            · simp [R, Rinv]; linear_combination z 3 * Real.sin_sq_add_cos_sq (θ t)⟩
      have hcomp : (s2bFrameCLM (v₁ t) (v₂' t) (deriv γ t) (v₃' t) : Euc4 → Euc4) =
          (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t)) ∘ R := by
        funext z; simp only [Function.comp_apply, s2bFrameCLM_apply, R, v₂', v₃']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        module
      rw [hcomp]; exact (hFr t ht).comp hR_bij
    · simpa [v₃', hθ_end, Real.sin_pi_div_two, Real.cos_pi_div_two] using h2

end FrameTransport

section TwoChartGluing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **1D Centerline Regularity + Injectivity → Open Regular Injective Tube (`s2b_tube_of_centerline_immersion`)**:
If `E : Euc4 → M` is `C^∞` on an open `U₀` containing the 1D segment `{0} × ([0, L] × {0})`,
has bijective `fderiv` at every centerline point, and is injective on the 1D centerline, then
there exist `R₀, ε₀ > 0` and open `U_E ⊇ close3GuideBox L R₀ ε₀` on which `E` is smooth,
everywhere regular, and globally injective! -/
theorem s2b_tube_of_centerline_immersion
    {L : ℝ} (hL : 0 < L) {U₀ : Set Euc4} {E : Euc4 → M}
    (hU₀_open : IsOpen U₀)
    (hSeg_sub : ∀ t ∈ Icc (0 : ℝ) L, euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) ∈ U₀)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U₀)
    (hE_bij : ∀ t ∈ Icc (0 : ℝ) L,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]))) ∘ E)
        (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]))))
    (hSeg_inj : Set.InjOn (fun t : ℝ => E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]))) (Icc 0 L)) :
    ∃ (U_E : Set Euc4) (R₀ ε₀ : ℝ),
      0 < R₀ ∧ 0 < ε₀ ∧
      IsOpen U_E ∧ U_E ⊆ U₀ ∧
      SwarmV5.close3GuideBox L R₀ ε₀ ⊆ U_E ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E ∧
      (∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)) ∧
      Set.InjOn E U_E := by
  let seg : Set Euc4 := (fun t : ℝ => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) '' Icc 0 L
  have hseg_cont : Continuous (fun t : ℝ => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)))
  have hseg_cpt : IsCompact seg := isCompact_Icc.image hseg_cont
  -- Step 1: Open regular & locally-injective neighborhood around each centerline point
  have hpt : ∀ p ∈ seg, ∃ W : Set Euc4, IsOpen W ∧ p ∈ W ∧ W ⊆ U₀ ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) ∧
      Set.InjOn E W := by
    rintro _ ⟨t, ht, rfl⟩
    let p := euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
    have hpU : p ∈ U₀ := hSeg_sub t ht
    let e0 := chartAt Euc4 (E p)
    have hcont : ContDiffAt ℝ ∞ (e0 ∘ E) p :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp p (hE_cd.contMDiffAt (hU₀_open.mem_nhds hpU)))
    have hbij_ev := tube4d_bijective_fderiv_eventually hcont (hE_bij t ht)
    have hsrc : E ⁻¹' e0.source ∈ 𝓝 p :=
      (hE_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hpU)).preimage_mem_nhds
        (e0.open_source.mem_nhds (mem_chart_source Euc4 _))
    -- Local injectivity via inverse function theorem on `e0 ∘ E`
    have hfd_bij := hE_bij t ht
    let L_eq : Euc4 ≃L[ℝ] Euc4 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (e0 ∘ E) p)
        (LinearMap.ker_eq_bot.mpr hfd_bij.1) (LinearMap.range_eq_top.mpr hfd_bij.2)
    have hStrict : HasStrictFDerivAt (e0 ∘ E) (L_eq : Euc4 →L[ℝ] Euc4) p :=
      hcont.hasStrictFDerivAt (by simp)
    let locInv := hStrict.toOpenPartialHomeomorph (e0 ∘ E)
    have hp_dom : p ∈ locInv.source := hStrict.mem_toOpenPartialHomeomorph_source
    have hloc_inj : Set.InjOn (e0 ∘ E) locInv.source := fun x hx y hy hxy => locInv.injOn hx hy hxy
    have hW_mem : U₀ ∩ (E ⁻¹' e0.source) ∩ {z | Function.Bijective (fderiv ℝ (e0 ∘ E) z)} ∩ locInv.source ∈ 𝓝 p :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hU₀_open.mem_nhds hpU) hsrc) hbij_ev)
        (locInv.open_source.mem_nhds hp_dom)
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp hW_mem
    refine ⟨W, hW_open, hpW, fun z hz => (hW_sub hz).1.1.1, fun z hz => ?_, fun x hx y hy hxy =>
      hloc_inj (hW_sub hx).2 (hW_sub hy).2 (congrArg e0 hxy)⟩
    let e1 := chartAt Euc4 (E z)
    have hz_src : E z ∈ e0.source := (hW_sub hz).1.1.2
    obtain ⟨htr_cd, htr_bij⟩ := tube4d_chart_transition_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      hz_src (mem_chart_source Euc4 _)
    have hev_eq : (e1 ∘ E) =ᶠ[𝓝 z] (e1 ∘ e0.symm) ∘ (e0 ∘ E) := by
      filter_upwards [(hE_cd.continuousOn.continuousAt (hU₀_open.mem_nhds (hW_sub hz).1.1.1)).preimage_mem_nhds
        (e0.open_source.mem_nhds hz_src)] with w hw
      simp only [Function.comp_apply, e0.left_inv hw]
    have hd0 : DifferentiableAt ℝ (e0 ∘ E) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e0.open_source.mem_nhds hz_src)).comp z
            (hE_cd.contMDiffAt (hU₀_open.mem_nhds (hW_sub hz).1.1.1)))).differentiableAt (by simp)
    rw [hev_eq.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) hd0]
    exact htr_bij.comp (hW_sub hz).1.2
  -- Cover `seg` by finitely many locally-injective regular open sets `W_k`, union = `W_all`
  choose W hW_open hpW hW_U0 hW_bij hW_inj using fun p : seg => hpt p.1 p.2
  let W_all : Set Euc4 := ⋃ p : seg, W p
  have hWall_open : IsOpen W_all := isOpen_iUnion hW_open
  have hseg_Wall : seg ⊆ W_all := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
  have hWall_U0 : W_all ⊆ U₀ := iUnion_subset hW_U0
  have hWall_bij : ∀ z ∈ W_all, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    intro z hz; rcases mem_iUnion.mp hz with ⟨p, hpz⟩; exact hW_bij p z hpz
  -- Step 2: Shrink via `generalized_tube_lemma` on `W_all × W_all` to obtain GLOBAL injectivity
  let Bad : Set (Euc4 × Euc4) := {pq | pq.1 ∈ W_all ∧ pq.2 ∈ W_all ∧ pq.1 ≠ pq.2 ∧ E pq.1 = E pq.2}
  have hGood_open : IsOpen ((W_all ×ˢ W_all) \ Bad) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ ⟨⟨hxW, hyW⟩, hnotB⟩
    by_cases hxy : x = y
    · subst hxy
      rcases mem_iUnion.mp hxW with ⟨p, hxp⟩
      refine Filter.mem_of_superset ((hW_open p).prod (hW_open p) |>.mem_nhds ⟨hxp, hxp⟩) ?_
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine ⟨⟨mem_iUnion.mpr ⟨p, ha⟩, mem_iUnion.mpr ⟨p, hb⟩⟩, fun ⟨_, _, hne, hEq⟩ => hne (hW_inj p ha hb hEq)⟩
    · have hEne : E x ≠ E y := fun hEq => hnotB ⟨hxW, hyW, hxy, hEq⟩
      obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hdisj⟩ := t2_separation hEne
      have hEx := (hE_cd.continuousOn.continuousAt (hU₀_open.mem_nhds (hWall_U0 hxW))).preimage_mem_nhds (hU₁.mem_nhds hxU₁)
      have hEy := (hE_cd.continuousOn.continuousAt (hU₀_open.mem_nhds (hWall_U0 hyW))).preimage_mem_nhds (hU₂.mem_nhds hyU₂)
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod (Filter.inter_mem (hWall_open.mem_nhds hxW) hEx)
          (Filter.inter_mem (hWall_open.mem_nhds hyW) hEy)) ?_
      rintro ⟨a, b⟩ ⟨⟨haW, haU⟩, ⟨hbW, hbU⟩⟩
      exact ⟨⟨haW, hbW⟩, fun ⟨_, _, _, hEq⟩ => Set.disjoint_left.mp hdisj haU (hEq ▸ hbU)⟩
  have hSeg_good : seg ×ˢ seg ⊆ (W_all ×ˢ W_all) \ Bad := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨⟨hseg_Wall hx, hseg_Wall hy⟩, fun ⟨_, _, hne, hEq⟩ => ?_⟩
    rcases hx with ⟨t₁, ht₁, rfl⟩; rcases hy with ⟨t₂, ht₂, rfl⟩
    have ht_eq : t₁ = t₂ := hSeg_inj ht₁ ht₂ hEq
    exact hne (by rw [ht_eq])
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hsegU₁, hsegU₂, hU12⟩ :=
    generalized_tube_lemma hseg_cpt hseg_cpt hGood_open hSeg_good
  let U_E : Set Euc4 := U₁ ∩ U₂ ∩ W_all
  have hUE_open : IsOpen U_E := (hU₁_open.inter hU₂_open).inter hWall_open
  have hseg_UE : seg ⊆ U_E := subset_inter (subset_inter hsegU₁ hsegU₂) hseg_Wall
  have hUE_inj : Set.InjOn E U_E := fun x hx y hy hEq => by
    by_contra hne
    exact (hU12 ⟨hx.1.1, hy.1.2⟩).2 (show (x, y) ∈ Bad from ⟨hx.2, hy.2, hne, hEq⟩)
  -- Step 3: Fit `close3GuideBox L R₀ ε₀ ⊆ U_E` using compactness of `seg`
  obtain ⟨r_box, hrbox0, hrbox_sub⟩ := hseg_cpt.exists_thickening_subset_open hUE_open hseg_UE
  let R₀ : ℝ := r_box / 4
  let ε₀ : ℝ := r_box / 4
  have hBox_sub : SwarmV5.close3GuideBox L R₀ ε₀ ⊆ U_E := by
    intro z hz
    apply hrbox_sub
    rw [Metric.mem_thickening_iff]
    let t₀ : ℝ := min (max ((euc4ToEuc2Prod z).2 0) 0) L
    have ht₀ : t₀ ∈ Icc (0 : ℝ) L := ⟨le_min (le_max_right _ _) hL.le, min_le_right _ _⟩
    refine ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![t₀, 0]), ⟨t₀, ht₀, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - euc2ProdToEuc4 (0, WithLp.toLp 2 ![t₀, 0]) =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0 - t₀, (euc4ToEuc2Prod z).2 1]) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
    rw [hdiff]
    have hdt : |(euc4ToEuc2Prod z).2 0 - t₀| ≤ ε₀ := by
      have hz0 := hz.2.1
      rw [abs_le]; dsimp only [t₀]
      rcases le_total ((euc4ToEuc2Prod z).2 0) 0 with hle0 | hge0
      · rw [max_eq_right hle0, min_eq_left hL.le]; constructor <;> linarith [hz0.1]
      · rw [max_eq_left hge0]; rcases le_total ((euc4ToEuc2Prod z).2 0) L with hleL | hgeL
        · rw [min_eq_left hleL, sub_self]; dsimp only [ε₀]; constructor <;> linarith
        · rw [min_eq_right hgeL]; constructor <;> linarith [hz0.2]
    have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0 - t₀, (euc4ToEuc2Prod z).2 1])‖ ^ 2 =
        ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ((euc4ToEuc2Prod z).2 0 - t₀) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have h1 : ‖(euc4ToEuc2Prod z).1‖ ^ 2 ≤ R₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz.1 2
    have h2 : ((euc4ToEuc2Prod z).2 0 - t₀) ^ 2 ≤ ε₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdt 2
    have h3 : ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ ε₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2.2 2
    have hsum_lt : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0 - t₀, (euc4ToEuc2Prod z).2 1])‖ ^ 2 < r_box ^ 2 := by
      rw [hsq]; dsimp only [R₀, ε₀] at h1 h2 h3 ⊢; nlinarith
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0 - t₀, (euc4ToEuc2Prod z).2 1]))]
  exact ⟨U_E, R₀, ε₀, by positivity, by positivity, hUE_open, fun z hz => hWall_U0 hz.2,
    hBox_sub, hE_cd.mono (fun z hz => hWall_U0 hz.2), fun z hz => hWall_bij z hz.2, hUE_inj⟩

omit [SecondCountableTopology M] in
/-- **1-Jet Gluing of Cap-Framing Chart `E₁` and Model Curve `γ` Inside `ch : SmoothChart4D M`**:
Glues `E₁` (`t ≤ 1`, matching `ch.scaledEmbed ∘ e₁` on `t ∈ [1 - δ_g, 1 + 2 δ_g]`) to an explicit
framed curve tube `e₂(w, (t, s)) = γ t + w 0 • v₁ t + w 1 • v₂ t + s • v₃ t` (`t ∈ [1, 2]`),
returning a globally regular injective guide chart `U_E, E` agreeing with `E₁` on `{t ≤ 1}` and
matching `e₂` near `t = 2` with endpoint transverse determinant `(γ' 2) 0 * (v₃ 2) 2 - (γ' 2) 2 * (v₃ 2) 0 ≠ 0`! -/
theorem s2b_glue_strip_and_curve_chart
    {K_ch : Set M} (ch : SmoothChart4D M K_ch) (hScale4 : 4 * ch.scale < ch.radius)
    {U₁ : Set Euc4} {E₁ : Euc4 → M} {e₁ : Euc4 → Euc4} {γ : ℝ → Euc4}
    {R₁ ε₁ δ_g : ℝ} (hR₁ : 0 < R₁) (hε₁ : 0 < ε₁) (hδg0 : 0 < δ_g) (hδg_lt : δ_g < 1 / 8)
    (hU₁_open : IsOpen U₁)
    (hBox1_sub : SwarmV5.close3GuideBox (1 + 2 * δ_g) R₁ ε₁ ⊆ U₁)
    (hE₁_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₁ U₁)
    (hE₁_bij : ∀ t ∈ Icc (0 : ℝ) (1 + δ_g),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]))) ∘ E₁)
        (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]))))
    (he₁_cd : ContDiff ℝ ∞ e₁)
    (he₁_match : ∀ z ∈ SwarmV5.close3GuideBox (1 + 2 * δ_g) R₁ ε₁,
      1 - δ_g ≤ (euc4ToEuc2Prod z).2 0 → E₁ z = ch.scaledEmbed (e₁ z))
    (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_overlap : ∀ t ∈ Icc (1 : ℝ) (1 + δ_g),
      γ t = e₁ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])))
    (hγ_ball : ∀ t ∈ Icc (1 : ℝ) 2, γ t ∈ Metric.ball (0 : Euc4) 2)
    (hγ_ne : ∀ t ∈ Icc (1 : ℝ) 2, deriv γ t ≠ 0)
    (hγ_end02 : (deriv γ 2) 0 ≠ 0 ∨ (deriv γ 2) 2 ≠ 0)
    (hSeg_inj : Set.InjOn (fun t : ℝ =>
      if t ≤ 1 then E₁ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) else ch.scaledEmbed (γ t)) (Icc 0 2)) :
    ∃ (U_E : Set Euc4) (E : Euc4 → M) (R₀ ε₀ : ℝ) (v₁ v₂ v₃ : ℝ → Euc4),
      0 < R₀ ∧ 0 < ε₀ ∧
      IsOpen U_E ∧
      SwarmV5.close3GuideBox 2 R₀ ε₀ ⊆ U_E ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E ∧
      (∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)) ∧
      Set.InjOn E U_E ∧
      (∀ p ∈ U_E, (euc4ToEuc2Prod p).2 0 ≤ 1 → E p = E₁ p) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) =
        if t ≤ 1 then E₁ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) else ch.scaledEmbed (γ t)) ∧
      ContDiff ℝ ∞ v₁ ∧ ContDiff ℝ ∞ v₂ ∧ ContDiff ℝ ∞ v₃ ∧
      (∀ p ∈ U_E, 3 / 2 ≤ (euc4ToEuc2Prod p).2 0 →
        E p = ch.scaledEmbed (γ ((euc4ToEuc2Prod p).2 0) +
          (euc4ToEuc2Prod p).1 0 • v₁ ((euc4ToEuc2Prod p).2 0) +
          (euc4ToEuc2Prod p).1 1 • v₂ ((euc4ToEuc2Prod p).2 0) +
          (euc4ToEuc2Prod p).2 1 • v₃ ((euc4ToEuc2Prod p).2 0))) ∧
      ((deriv γ 2) 0 * (v₃ 2) 2 - (deriv γ 2) 2 * (v₃ 2) 0 ≠ 0) := by
  -- Initial frame on `[1, 1 + δ_g]` from `fderiv ℝ e₁` along `(0, (t, 0))`!
  let segMap : ℝ → Euc4 := fun t => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
  have hseg_cd : ContDiff ℝ ∞ segMap :=
    euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const)))
  have hseg_deriv : ∀ t : ℝ, HasDerivAt segMap (EuclideanSpace.single 2 1) t := fun t => by
    have hlin : segMap = fun s => s • EuclideanSpace.single 2 1 := funext fun s => by
      ext i; fin_cases i <;> simp [segMap, euc2ProdToEuc4, EuclideanSpace.single]
    rw [hlin]
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
  let v₁₀ : ℝ → Euc4 := fun t => fderiv ℝ e₁ (segMap t) (EuclideanSpace.single 0 1)
  let v₂₀ : ℝ → Euc4 := fun t => fderiv ℝ e₁ (segMap t) (EuclideanSpace.single 1 1)
  let v₃₀ : ℝ → Euc4 := fun t => fderiv ℝ e₁ (segMap t) (EuclideanSpace.single 3 1)
  have hfd_e1_cd : ContDiff ℝ ∞ (fun t => fderiv ℝ e₁ (segMap t)) :=
    (he₁_cd.fderiv_right (by simp)).comp hseg_cd
  have hv₁₀_cd : ContDiff ℝ ∞ v₁₀ := hfd_e1_cd.clm_apply contDiff_const
  have hv₂₀_cd : ContDiff ℝ ∞ v₂₀ := hfd_e1_cd.clm_apply contDiff_const
  have hv₃₀_cd : ContDiff ℝ ∞ v₃₀ := hfd_e1_cd.clm_apply contDiff_const
  have he₁_bij : ∀ t ∈ Icc (1 : ℝ) (1 + δ_g), Function.Bijective (fderiv ℝ e₁ (segMap t)) := by
    intro t ht
    have ht_box : segMap t ∈ SwarmV5.close3GuideBox (1 + 2 * δ_g) R₁ ε₁ :=
      ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hR₁.le],
       ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [ht.1, hε₁],
        by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [ht.2, hδg0, hε₁]⟩,
       by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hε₁.le]⟩
    have hball : e₁ (segMap t) ∈ Metric.ball (0 : Euc4) 2 := by
      rw [← hγ_overlap t ht]; exact hγ_ball t ⟨ht.1, by linarith [ht.2, hδg_lt]⟩
    have hev_match : E₁ =ᶠ[𝓝 (segMap t)] ch.scaledEmbed ∘ e₁ := by
      let B_open : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < R₁ ∧
        (euc4ToEuc2Prod z).2 0 ∈ Ioo (1 - δ_g) (1 + 2 * δ_g) ∧ |(euc4ToEuc2Prod z).2 1| < ε₁}
      have hBo_open : IsOpen B_open :=
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
           (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const))
      have hp_Bo : segMap t ∈ B_open :=
        ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hR₁],
         ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [ht.1, hδg0],
          by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [ht.2, hδg0]⟩,
         by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hε₁]⟩
      filter_upwards [hBo_open.mem_nhds hp_Bo] with z hz
      exact he₁_match z ⟨hz.1.le, ⟨by linarith [hz.2.1.1, hδg_lt, hε₁], by linarith [hz.2.1.2, hε₁]⟩, hz.2.2.le⟩
        hz.2.1.1.le
    have hE1_b := hE₁_bij t ⟨by linarith [ht.1], ht.2⟩
    have hch_src : ch.scaledEmbed (e₁ (segMap t)) ∈ ch.e.source :=
      ch.e.map_target (ch.closedBall_subset_target (by
        rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hball, hScale4, ch.scale_pos]))
    have hsc_left : ∀ w ∈ Metric.ball (0 : Euc4) 2, ch.e (ch.scaledEmbed w) = ch.scaledAffine w := fun w hw =>
      ch.e.right_inv (ch.closedBall_subset_target (by
        rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hw, hScale4, ch.scale_pos]))
    have hev_ch : (ch.e ∘ E₁) =ᶠ[𝓝 (segMap t)] ch.scaledAffine ∘ e₁ := by
      filter_upwards [hev_match, he₁_cd.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hball)] with z hzm hzb
      simp only [Function.comp_apply, hzm, hsc_left _ hzb]
    have htr := tube4d_chart_transition_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) ch.e_mem_atlas
      (mem_chart_source Euc4 _)
      (show E₁ (segMap t) ∈ ch.e.source by
        rw [he₁_match _ ht_box (by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [ht.1, hδg0])]
        exact hch_src)
    have hev_tr : (ch.e ∘ E₁) =ᶠ[𝓝 (segMap t)]
        (ch.e ∘ (chartAt Euc4 (E₁ (segMap t))).symm) ∘ (chartAt Euc4 (E₁ (segMap t)) ∘ E₁) := by
      filter_upwards [(hE₁_cd.continuousOn.continuousAt (hU₁_open.mem_nhds (hBox1_sub ht_box))).preimage_mem_nhds
        ((chartAt Euc4 (E₁ (segMap t))).open_source.mem_nhds (mem_chart_source Euc4 _))] with z hz
      simp only [Function.comp_apply, (chartAt Euc4 (E₁ (segMap t))).left_inv hz]
    have hd_E1 : DifferentiableAt ℝ (chartAt Euc4 (E₁ (segMap t)) ∘ E₁) (segMap t) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ (hE₁_cd.contMDiffAt (hU₁_open.mem_nhds (hBox1_sub ht_box))))).differentiableAt (by simp)
    have hfd_chE1 : Function.Bijective (fderiv ℝ (ch.e ∘ E₁) (segMap t)) := by
      rw [hev_tr.fderiv_eq, fderiv_comp (segMap t) (htr.1.differentiableAt (by simp)) hd_E1]
      exact htr.2.comp hE1_b
    have hfd_sc : HasFDerivAt ch.scaledAffine (ch.scale • ContinuousLinearMap.id ℝ Euc4) (e₁ (segMap t)) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (e₁ (segMap t))).const_smul ch.scale).const_add ch.center
    rw [hev_ch.fderiv_eq, fderiv_comp _ hfd_sc.differentiableAt (he₁_cd.differentiable (by simp) _),
      hfd_sc.fderiv] at hfd_chE1
    have hinj : Function.Injective (fderiv ℝ e₁ (segMap t)) := fun x y hxy =>
      hfd_chE1.1 (by simp [hxy])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hγ'_overlap : ∀ t ∈ Ioo (1 : ℝ) (1 + δ_g),
      deriv γ t = fderiv ℝ e₁ (segMap t) (EuclideanSpace.single 2 1) := by
    intro t ht
    have hev : γ =ᶠ[𝓝 t] e₁ ∘ segMap := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hγ_overlap s ⟨hs.1.le, hs.2.le⟩
    rw [hev.deriv_eq]
    exact ((he₁_cd.differentiable (by simp) (segMap t)).hasFDerivAt.comp_hasDerivAt t (hseg_deriv t)).deriv
  have hγ'_Icc : ∀ t ∈ Icc (1 : ℝ) (1 + δ_g),
      deriv γ t = fderiv ℝ e₁ (segMap t) (EuclideanSpace.single 2 1) := by
    intro t ht
    have hγ'_cd : ContDiff ℝ ∞ (deriv γ) :=
      contDiffOn_univ.mp (hγ_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
    have hcont1 : Continuous (deriv γ) := hγ'_cd.continuous
    have hcont2 : Continuous (fun s => fderiv ℝ e₁ (segMap s) (EuclideanSpace.single 2 1)) :=
      (hfd_e1_cd.clm_apply contDiff_const).continuous
    have hmem : t ∈ closure (Ioo (1 : ℝ) (1 + δ_g)) := by
      rw [closure_Ioo (by linarith)]; exact ht
    exact isClosed_eq hcont1 hcont2 |>.closure_subset_iff.mpr (fun s hs => hγ'_overlap s hs) hmem
  have hInit_fr : ∀ t ∈ Icc (1 : ℝ) (1 + δ_g),
      Function.Bijective (s2bFrameCLM (v₁₀ t) (v₂₀ t) (deriv γ t) (v₃₀ t)) := by
    intro t ht
    have hEq : s2bFrameCLM (v₁₀ t) (v₂₀ t) (deriv γ t) (v₃₀ t) = fderiv ℝ e₁ (segMap t) := by
      apply ContinuousLinearMap.ext; intro z
      rw [s2bFrameCLM_apply, hγ'_Icc t ht]
      dsimp only [v₁₀, v₂₀, v₃₀]
      rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add]
      apply congrArg (fderiv ℝ e₁ (segMap t))
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hEq]; exact he₁_bij t ht
  -- Extend frame smoothly across `[1, 2]` and twist near `t = 2`!
  obtain ⟨v₁a, v₂a, v₃a, hv₁a, hv₂a, hv₃a, hfix_a, hFr_a⟩ :=
    s2b_exists_smooth_frame_along_curve hγ_cd hδg0 (by linarith) hγ_ne hv₁₀_cd hv₂₀_cd hv₃₀_cd hInit_fr
  obtain ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hfix_tw, hFr_tw, hEnd_det⟩ :=
    s2b_twist_frame_end_transverse (δ_tw := 1 / 4) (by norm_num) (by norm_num)
      hv₁a hv₂a hv₃a hFr_a hγ_end02
  have hfix_init : ∀ t ≤ 1 + δ_g / 2, v₁ t = v₁₀ t ∧ v₂ t = v₂₀ t ∧ v₃ t = v₃₀ t := fun t ht => by
    have h1 := hfix_tw t (by linarith); have h2 := hfix_a t ht
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  -- Build blended Euclidean map `e_glue` on `t ≥ 1 - δ_g / 2` and manifold map `E_raw`!
  let e₂ : Euc4 → Euc4 := fun p =>
    let w := (euc4ToEuc2Prod p).1
    let s := (euc4ToEuc2Prod p).2
    γ (s 0) + w 0 • v₁ (s 0) + w 1 • v₂ (s 0) + s 1 • v₃ (s 0)
  have he₂_cd : ContDiff ℝ ∞ e₂ := by
    have ht_cd : ContDiff ℝ ∞ (fun p : Euc4 => (euc4ToEuc2Prod p).2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
    have hs1_cd : ContDiff ℝ ∞ (fun p : Euc4 => (euc4ToEuc2Prod p).2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
    have hw0_cd : ContDiff ℝ ∞ (fun p : Euc4 => (euc4ToEuc2Prod p).1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
    have hw1_cd : ContDiff ℝ ∞ (fun p : Euc4 => (euc4ToEuc2Prod p).1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
    exact (((hγ_cd.comp ht_cd).add (hw0_cd.smul (hv₁.comp ht_cd))).add
      (hw1_cd.smul (hv₂.comp ht_cd))).add (hs1_cd.smul (hv₃.comp ht_cd))
  have hfd_e₂ : ∀ t : ℝ, fderiv ℝ e₂ (segMap t) = s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t) := by
    intro t
    have hlin : HasFDerivAt e₂ (s2bFrameCLM (v₁ t) (v₂ t) (deriv γ t) (v₃ t)) (segMap t) := by
      have ht_f : HasFDerivAt (fun p : Euc4 => (euc4ToEuc2Prod p).2 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) (segMap t) := by
        have : (fun p : Euc4 => (euc4ToEuc2Prod p).2 0) = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) := rfl
        rw [this]; exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
      have hs1_f : HasFDerivAt (fun p : Euc4 => (euc4ToEuc2Prod p).2 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) (segMap t) := by
        have : (fun p : Euc4 => (euc4ToEuc2Prod p).2 1) = EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) := rfl
        rw [this]; exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
      have hw0_f : HasFDerivAt (fun p : Euc4 => (euc4ToEuc2Prod p).1 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (segMap t) := by
        have : (fun p : Euc4 => (euc4ToEuc2Prod p).1 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) := rfl
        rw [this]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
      have hw1_f : HasFDerivAt (fun p : Euc4 => (euc4ToEuc2Prod p).1 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) (segMap t) := by
        have : (fun p : Euc4 => (euc4ToEuc2Prod p).1 1) = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) := rfl
        rw [this]; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
      have ht0 : (euc4ToEuc2Prod (segMap t)).2 0 = t := by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hw00 : (euc4ToEuc2Prod (segMap t)).1 0 = 0 := by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hw10 : (euc4ToEuc2Prod (segMap t)).1 1 = 0 := by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs10 : (euc4ToEuc2Prod (segMap t)).2 1 = 0 := by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hγ_f : HasFDerivAt (fun p : Euc4 => γ ((euc4ToEuc2Prod p).2 0))
          (fderiv ℝ γ t ∘L EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) (segMap t) := by
        have h0 := (hγ_cd.differentiable (by simp) ((euc4ToEuc2Prod (segMap t)).2 0)).hasFDerivAt.comp (segMap t) ht_f
        rwa [ht0] at h0
      have hv1_f := hw0_f.smul ((hv₁.differentiable (by simp) ((euc4ToEuc2Prod (segMap t)).2 0)).hasFDerivAt.comp (segMap t) ht_f)
      have hv2_f := hw1_f.smul ((hv₂.differentiable (by simp) ((euc4ToEuc2Prod (segMap t)).2 0)).hasFDerivAt.comp (segMap t) ht_f)
      have hv3_f := hs1_f.smul ((hv₃.differentiable (by simp) ((euc4ToEuc2Prod (segMap t)).2 0)).hasFDerivAt.comp (segMap t) ht_f)
      refine (((hγ_f.add hv1_f).add hv2_f).add hv3_f).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro z
      have hfdγ : fderiv ℝ γ t (z 2) = z 2 • deriv γ t := by
        rw [(hγ_cd.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv]; simp
      simp [s2bFrameCLM, ht0, hw00, hw10, hs10, hfdγ]; module
    exact hlin.fderiv
  let χ_g : Euc4 → ℝ := fun p => Real.smoothTransition (((euc4ToEuc2Prod p).2 0 - 1) / (δ_g / 2))
  have hχg_cd : ContDiff ℝ ∞ χ_g :=
    Real.smoothTransition.contDiff.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).sub contDiff_const).div_const _)
  let e_glue : Euc4 → Euc4 := fun p => (1 - χ_g p) • e₁ p + χ_g p • e₂ p
  have heglue_cd : ContDiff ℝ ∞ e_glue :=
    ((contDiff_const.sub hχg_cd).smul he₁_cd).add (hχg_cd.smul he₂_cd)
  let E_raw : Euc4 → M := fun p =>
    if (euc4ToEuc2Prod p).2 0 ≤ 1 then E₁ p else ch.scaledEmbed (e_glue p)
  -- Open domain `U₀` around `{0} × ([0, 2] × {0})`
  let U_left : Set Euc4 := U₁ ∩ {p | (euc4ToEuc2Prod p).2 0 < 1 + δ_g}
  let U_right : Set Euc4 := {p | 1 - δ_g < (euc4ToEuc2Prod p).2 0} ∩ e_glue ⁻¹' Metric.ball (0 : Euc4) 2
  let U₀ : Set Euc4 := U_left ∪ U_right
  have hUleft_open : IsOpen U_left := hU₁_open.inter
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous) continuous_const)
  have hUright_open : IsOpen U_right :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
      (isOpen_ball.preimage heglue_cd.continuous)
  have hU₀_open : IsOpen U₀ := hUleft_open.union hUright_open
  have heglue_seg : ∀ t ∈ Icc (1 : ℝ) 2, e_glue (segMap t) = γ t := fun t ht => by
    dsimp only [e_glue]
    by_cases hle : t ≤ 1 + δ_g / 2
    · have he1 : e₁ (segMap t) = γ t := (hγ_overlap t ⟨ht.1, by linarith⟩).symm
      have he2 : e₂ (segMap t) = γ t := by simp [e₂, segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [he1, he2, ← add_smul]; simp
    · have hχ1 : χ_g (segMap t) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδg0)).mpr (by
          simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith))
      simp [hχ1, e₂, segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEraw_eq_left : ∀ p ∈ U_left, p ∈ SwarmV5.close3GuideBox (1 + 2 * δ_g) R₁ ε₁ ∨
      (euc4ToEuc2Prod p).2 0 ≤ 1 → (euc4ToEuc2Prod p).2 0 ≤ 1 → E_raw p = E₁ p := fun p _ _ hle => by
    simp [E_raw, hle]
  have hEraw_eq_right : ∀ p ∈ SwarmV5.close3GuideBox (1 + 2 * δ_g) R₁ ε₁,
      1 - δ_g ≤ (euc4ToEuc2Prod p).2 0 → E_raw p = ch.scaledEmbed (e_glue p) := fun p hp hge => by
    dsimp only [E_raw]; split_ifs with hle
    · have hχ0 : χ_g p = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδg0).le)
      rw [he₁_match p hp hge]; simp [e_glue, hχ0]
    · rfl
  -- Restrict `U₀` slightly so overlap lies inside `close3GuideBox (1 + 2 * δ_g) R₁ ε₁`!
  let B_ov : Set Euc4 := {p | ‖(euc4ToEuc2Prod p).1‖ < R₁ ∧
    (euc4ToEuc2Prod p).2 0 ∈ Ioo (1 - δ_g) (1 + δ_g) ∧ |(euc4ToEuc2Prod p).2 1| < ε₁}
  have hBov_open : IsOpen B_ov :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
       (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const))
  let U₀' : Set Euc4 := (U₁ ∩ {p | (euc4ToEuc2Prod p).2 0 < 1}) ∪ (B_ov ∩ U_right) ∪
    ({p | 1 < (euc4ToEuc2Prod p).2 0} ∩ U_right)
  have hU₀'_open : IsOpen U₀' :=
    ((hU₁_open.inter (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)
      continuous_const)).union (hBov_open.inter hUright_open)).union
      ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
        hUright_open)
  have hsc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch.scaledEmbed (Metric.ball (0 : Euc4) 2) := by
    have haff : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch.scaledAffine (Metric.ball (0 : Euc4) 2) :=
      (show ContDiff ℝ ∞ (fun z : Euc4 => ch.center + ch.scale • z) from
        contDiff_const.add (contDiff_id.const_smul ch.scale)).contMDiff.contMDiffOn
    refine (contMDiffOn_symm_of_mem_maximalAtlas ch.e_mem_atlas).comp haff fun z hz => ?_
    exact ch.closedBall_subset_target (by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
      nlinarith [hScale4, ch.scale_pos])
  have hEraw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_raw U₀' := by
    intro p hp
    rcases hp with (⟨hpU1, hlt1⟩ | ⟨hpB, hpR⟩) | ⟨hgt1, hpR⟩
    · have hev : E_raw =ᶠ[𝓝 p] E₁ := by
        filter_upwards [(isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)
          continuous_const).mem_nhds hlt1] with z hz
        simp [E_raw, (show (euc4ToEuc2Prod z).2 0 < 1 from hz).le]
      exact ((hE₁_cd.contMDiffAt (hU₁_open.mem_nhds hpU1)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : E_raw =ᶠ[𝓝 p] ch.scaledEmbed ∘ e_glue := by
        filter_upwards [hBov_open.mem_nhds hpB] with z hz
        exact hEraw_eq_right z
          ⟨hz.1.le, ⟨by linarith [hz.2.1.1, hδg_lt, hε₁], by linarith [hz.2.1.2, hδg0, hε₁]⟩, hz.2.2.le⟩
          hz.2.1.1.le
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ch.scaledEmbed ∘ e_glue) p :=
        (hsc_cd.contMDiffAt (isOpen_ball.mem_nhds hpR.2)).comp p heglue_cd.contDiffAt.contMDiffAt
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : E_raw =ᶠ[𝓝 p] ch.scaledEmbed ∘ e_glue := by
        filter_upwards [(isOpen_lt continuous_const
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).mem_nhds hgt1] with z hz
        have hnot : ¬ (euc4ToEuc2Prod z).2 0 ≤ 1 := not_le.mpr hz
        simp only [E_raw, hnot, ↓reduceIte, Function.comp_apply]
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ch.scaledEmbed ∘ e_glue) p :=
        (hsc_cd.contMDiffAt (isOpen_ball.mem_nhds hpR.2)).comp p heglue_cd.contDiffAt.contMDiffAt
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hSeg_sub' : ∀ t ∈ Icc (0 : ℝ) 2, segMap t ∈ U₀' := fun t ht => by
    by_cases hlt : t < 1
    · left; left
      refine ⟨hBox1_sub ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hR₁.le],
        ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [ht.1, hε₁],
         by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hδg0, hε₁]⟩,
        by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hε₁.le]⟩,
        by simpa [segMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt⟩
    · by_cases hgt : 1 < t
      · right
        exact ⟨by simpa [segMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hgt,
          by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hδg0],
          by show e_glue (segMap t) ∈ Metric.ball (0 : Euc4) 2
             rw [heglue_seg t ⟨by linarith, ht.2⟩]; exact hγ_ball t ⟨by linarith, ht.2⟩⟩
      · have ht1 : t = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst ht1
        left; right
        refine ⟨⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hR₁],
          ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hδg0],
           by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hδg0]⟩,
          by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hε₁]⟩,
          by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hδg0],
          by show e_glue (segMap 1) ∈ Metric.ball (0 : Euc4) 2
             rw [heglue_seg 1 ⟨le_rfl, by norm_num⟩]; exact hγ_ball 1 ⟨le_rfl, by norm_num⟩⟩
  -- Centerline regularity of `E_raw` on `[0, 2]` (vanishing `χ'` term on `[1, 1 + δ_g / 2]`!)
  have hEraw_bij : ∀ t ∈ Icc (0 : ℝ) 2,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw (segMap t)) ∘ E_raw) (segMap t)) := by
    intro t ht
    by_cases hlt : t < 1
    · have hev : E_raw =ᶠ[𝓝 (segMap t)] E₁ := by
        filter_upwards [(isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)
          continuous_const).mem_nhds (show (euc4ToEuc2Prod (segMap t)).2 0 < 1 by
            simpa [segMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)] with z hz
        simp [E_raw, (show (euc4ToEuc2Prod z).2 0 < 1 from hz).le]
      have hEq0 : E_raw (segMap t) = E₁ (segMap t) := hev.eq_of_nhds
      rw [hEq0, (hev.fun_comp (chartAt Euc4 (E₁ (segMap t)))).fderiv_eq]
      exact hE₁_bij t ⟨ht.1, by linarith⟩
    · have hge1 : 1 ≤ t := not_lt.mp hlt
      have hev_sc : E_raw =ᶠ[𝓝 (segMap t)] ch.scaledEmbed ∘ e_glue := by
        by_cases hgt : 1 < t
        · filter_upwards [(isOpen_lt continuous_const
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).mem_nhds
              (show 1 < (euc4ToEuc2Prod (segMap t)).2 0 by simpa [segMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hgt)] with z hz
          have hnot : ¬ (euc4ToEuc2Prod z).2 0 ≤ 1 := not_le.mpr hz
          simp only [E_raw, hnot, ↓reduceIte, Function.comp_apply]
        · have ht1 : t = 1 := le_antisymm (not_lt.mp hgt) hge1
          subst ht1
          filter_upwards [hBov_open.mem_nhds
            ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hR₁],
             ⟨by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hδg0],
              by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hδg0]⟩,
             by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4, hε₁]⟩] with z hz
          exact hEraw_eq_right z
            ⟨hz.1.le, ⟨by linarith [hz.2.1.1, hδg_lt, hε₁], by linarith [hz.2.1.2, hδg0, hε₁]⟩, hz.2.2.le⟩
            hz.2.1.1.le
      have hfd_eg : Function.Bijective (fderiv ℝ e_glue (segMap t)) := by
        by_cases hle : t ≤ 1 + δ_g / 2
        · -- Exact 1-jet match: `e₁ = e₂` and `fderiv e₁ = fderiv e₂` at `segMap t`!
          have he12 : e₁ (segMap t) = e₂ (segMap t) := by
            rw [← hγ_overlap t ⟨hge1, by linarith⟩]; simp [e₂, segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hfd_eq : fderiv ℝ e₂ (segMap t) = fderiv ℝ e₁ (segMap t) := by
            rw [hfd_e₂ t]
            have hfx := hfix_init t hle
            rw [hfx.1, hfx.2.1, hfx.2.2, hγ'_Icc t ⟨hge1, by linarith⟩]
            apply ContinuousLinearMap.ext; intro z
            rw [s2bFrameCLM_apply]; dsimp only [v₁₀, v₂₀, v₃₀]
            rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add]
            apply congrArg (fderiv ℝ e₁ (segMap t))
            ext i; fin_cases i <;> simp [EuclideanSpace.single]
          have hfd_gl : HasFDerivAt e_glue (fderiv ℝ e₁ (segMap t)) (segMap t) := by
            have h1 := ((hasFDerivAt_const (1 : ℝ) (segMap t)).sub
              (hχg_cd.differentiable (by simp) (segMap t)).hasFDerivAt).smul
              (he₁_cd.differentiable (by simp) (segMap t)).hasFDerivAt
            have h2 := (hχg_cd.differentiable (by simp) (segMap t)).hasFDerivAt.smul
              (he₂_cd.differentiable (by simp) (segMap t)).hasFDerivAt
            refine (h1.add h2).congr_fderiv ?_
            apply ContinuousLinearMap.ext; intro z; simp [he12, hfd_eq]; module
          rw [hfd_gl.fderiv]; exact he₁_bij t ⟨hge1, by linarith⟩
        · have hev_e2 : e_glue =ᶠ[𝓝 (segMap t)] e₂ := by
            filter_upwards [(isOpen_lt continuous_const
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).mem_nhds
                (show 1 + δ_g / 2 < (euc4ToEuc2Prod (segMap t)).2 0 by
                  simpa [segMap, euc4ToEuc2Prod_euc2ProdToEuc4] using lt_of_not_ge hle)] with z hz
            have hχ1 : χ_g z = 1 :=
              Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδg0)).mpr (by linarith [show 1 + δ_g / 2 < (euc4ToEuc2Prod z).2 0 from hz]))
            simp [e_glue, hχ1]
          rw [hev_e2.fderiv_eq, hfd_e₂ t]; exact hFr_tw t ⟨hge1, ht.2⟩
      have hball : e_glue (segMap t) ∈ Metric.ball (0 : Euc4) 2 := by
        rw [heglue_seg t ⟨hge1, ht.2⟩]; exact hγ_ball t ⟨hge1, ht.2⟩
      have hch_src : ch.scaledEmbed (e_glue (segMap t)) ∈ ch.e.source :=
        ch.e.map_target (ch.closedBall_subset_target (by
          rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
          nlinarith [mem_ball_zero_iff.mp hball, hScale4, ch.scale_pos]))
      have hsc_left : ∀ w ∈ Metric.ball (0 : Euc4) 2, ch.e (ch.scaledEmbed w) = ch.scaledAffine w := fun w hw =>
        ch.e.right_inv (ch.closedBall_subset_target (by
          rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
          nlinarith [mem_ball_zero_iff.mp hw, hScale4, ch.scale_pos]))
      have hEq0 : E_raw (segMap t) = ch.scaledEmbed (e_glue (segMap t)) := hev_sc.eq_of_nhds
      have htr := tube4d_chart_transition_bij ch.e_mem_atlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        hch_src (show ch.scaledEmbed (e_glue (segMap t)) ∈ (chartAt Euc4 (E_raw (segMap t))).source from
          hEq0 ▸ mem_chart_source Euc4 (E_raw (segMap t)))
      have hev_full : (chartAt Euc4 (E_raw (segMap t)) ∘ E_raw) =ᶠ[𝓝 (segMap t)]
          ((chartAt Euc4 (E_raw (segMap t)) ∘ ch.e.symm) ∘ ch.scaledAffine) ∘ e_glue := by
        filter_upwards [hev_sc] with z hzs
        simp only [Function.comp_apply, hzs]; rfl
      have hfd_sc : HasFDerivAt ch.scaledAffine (ch.scale • ContinuousLinearMap.id ℝ Euc4) (e_glue (segMap t)) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (e_glue (segMap t))).const_smul ch.scale).const_add ch.center
      have hsc_bij : Function.Bijective (ch.scale • ContinuousLinearMap.id ℝ Euc4) :=
        ⟨fun x y hxy => smul_right_injective Euc4 ch.scale_pos.ne' hxy,
         fun y => ⟨ch.scale⁻¹ • y, by simp [smul_smul, inv_mul_cancel₀ ch.scale_pos.ne']⟩⟩
      have htr_at : DifferentiableAt ℝ (chartAt Euc4 (E_raw (segMap t)) ∘ ch.e.symm)
          (ch.scaledAffine (e_glue (segMap t))) := by
        have := htr.1.differentiableAt (by simp)
        rwa [hsc_left _ hball] at this
      have htr_b : Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw (segMap t)) ∘ ch.e.symm)
          (ch.scaledAffine (e_glue (segMap t)))) := by
        have := htr.2; rwa [hsc_left _ hball] at this
      rw [hev_full.fderiv_eq,
        fderiv_comp _ (htr_at.comp _ hfd_sc.differentiableAt) (heglue_cd.differentiable (by simp) _),
        fderiv_comp _ htr_at hfd_sc.differentiableAt, hfd_sc.fderiv]
      exact htr_b.comp (hsc_bij.comp hfd_eg)
  have hEraw_seg : ∀ t ∈ Icc (0 : ℝ) 2, E_raw (segMap t) =
      if t ≤ 1 then E₁ (segMap t) else ch.scaledEmbed (γ t) := fun t ht => by
    dsimp only [E_raw]
    have ht0 : (euc4ToEuc2Prod (segMap t)).2 0 = t := by simp [segMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [ht0]; split_ifs with hle
    · rfl
    · rw [heglue_seg t ⟨le_of_not_ge hle, ht.2⟩]
  have hSeg_inj' : Set.InjOn (fun t : ℝ => E_raw (segMap t)) (Icc 0 2) := fun t₁ ht₁ t₂ ht₂ hEq => by
    dsimp only at hEq
    rw [hEraw_seg t₁ ht₁, hEraw_seg t₂ ht₂] at hEq; exact hSeg_inj ht₁ ht₂ hEq
  obtain ⟨U_E, R₀, ε₀, hR₀, hε₀, hUE_open, _, hBox_sub, hUE_cd, hUE_bij, hUE_inj⟩ :=
    s2b_tube_of_centerline_immersion (by norm_num : (0 : ℝ) < 2) hU₀'_open hSeg_sub'
      hEraw_cd hEraw_bij hSeg_inj'
  refine ⟨U_E, E_raw, R₀, ε₀, v₁, v₂, v₃, hR₀, hε₀, hUE_open, hBox_sub, hUE_cd, hUE_bij, hUE_inj,
    fun p _ hle => by simp [E_raw, hle], hEraw_seg, hv₁, hv₂, hv₃, ?_, hEnd_det⟩
  intro p _ hge
  have hgt1 : ¬ (euc4ToEuc2Prod p).2 0 ≤ 1 := by linarith
  have hχ1 : χ_g p = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδg0)).mpr (by linarith))
  simp [E_raw, hgt1, e_glue, hχ1, e₂]

end TwoChartGluing

#print axioms s2b_exists_smooth_frame_along_curve
#print axioms s2b_twist_frame_end_transverse
#print axioms s2b_glue_strip_and_curve_chart

end Poincare4DModern.Core
