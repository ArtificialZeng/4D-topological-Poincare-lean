import Poincare4DModern.Outer.BKKPR20_Step3_GuideNormalForm5D
import Poincare4DModern.Outer.BKKPR20_Step3_EndpointDeterminants5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckDataFromGuides5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckEndpointPatches5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckExtendedBand5D
import Poincare4DModern.Outer.BKKPR20_Step3_IntrinsicFrameSign5D
import Poincare4DModern.Outer.BKKPR20_Step3_CanonicalPrepared5D

/-!
# Close7 Module 3A: Sign-Compatible Endpoint Normal Form, Pole-Aligned Adaptation, and Double-Tube Core Helpers

Reusable building blocks for `BKKPR20_Step3_Close7_NeckFamilyAssembly5D`:
1. **Section 1**: `exists_neckBlendData_from_guide_c7` — pulls back two regular transverse cap frame
   charts along a connected guide tube, checks `det P₀ * det P₁ > 0` and `det Q₀ * det Q₁ > 0`
   directly from intrinsic frame-sign and transverse-sign compatibility, normalizes via
   `exists_step3GuideEndpointNormalForm`, and packages `NeckBlendData_A6`.
2. **Section 2**: `adapt_poleAligned_L_c7` — stretches and narrows a fixed pole-aligned canonical
   Clifford sphere family `L₀` while preserving every field of `Step3PreparedNeckInput5D`.
3. **Section 3**: Exact five-zone core evaluation lemmas for `SmoothDoubleTubeNeckData.toAnnularCInfFramedSphere`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Section 1 — Connected Guide Tube, Determinant Sign Matching, and `NeckBlendData_A6` Builder -/

section GuideNormalForm

lemma convex_step3GuideAxis_c7 : Convex ℝ step3GuideAxis := by
  rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩ a b ha hb hab
  refine ⟨a * s + b * t, ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.2, ht.2]⟩, ?_⟩
  ext i; fin_cases i <;> simp [step3GuideAxisParam]

lemma isPreconnected_thickening_step3GuideAxis_c7 {ρ : ℝ} :
    IsPreconnected (Metric.thickening ρ step3GuideAxis) := by
  have hconv : Convex ℝ (Metric.thickening ρ step3GuideAxis) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨px, hpx, hdx⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨py, hpy, hdy⟩ := Metric.mem_thickening_iff.mp hy
    refine Metric.mem_thickening_iff.mpr ⟨a • px + b • py, convex_step3GuideAxis_c7 hpx hpy ha hb hab, ?_⟩
    have hsub : (a • x + b • y) - (a • px + b • py) = a • (x - px) + b • (y - py) := by
      rw [smul_sub, smul_sub]; abel
    rw [dist_eq_norm, hsub]
    calc ‖a • (x - px) + b • (y - py)‖
        ≤ ‖a • (x - px)‖ + ‖b • (y - py)‖ := norm_add_le _ _
      _ = a * dist x px + b * dist y py := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm, dist_eq_norm]
      _ < a * ρ + b * ρ := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            subst ha0 hb1; simpa using hdy
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * dist x px < a * ρ := mul_lt_mul_of_pos_left hdx ha_pos
            have h2 : b * dist y py ≤ b * ρ := mul_le_mul_of_nonneg_left hdy.le hb
            linarith
      _ = ρ := by rw [← add_mul, hab, one_mul]
  exact hconv.isPreconnected

private lemma int_sign_of_real_mul_c7 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((if 0 < a * b then (1 : ℤ) else if a * b < 0 then -1 else 0)) =
    (if 0 < a then (1 : ℤ) else if a < 0 then -1 else 0) *
    (if 0 < b then (1 : ℤ) else if b < 0 then -1 else 0) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hpos : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    simp [hpos, ha', hb', not_lt_of_ge ha'.le, not_lt_of_ge hb'.le]
  · have hneg : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
    simp [hneg, not_lt_of_ge hneg.le, ha', hb', not_lt_of_ge ha'.le]
  · have hneg : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
    simp [hneg, not_lt_of_ge hneg.le, ha', hb', not_lt_of_ge hb'.le]
  · have hpos : 0 < a * b := mul_pos ha' hb'
    simp [hpos, ha', hb']

private lemma real_mul_pos_of_sign_eq_c7 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (if 0 < a then (1 : ℤ) else if a < 0 then -1 else 0) =
         (if 0 < b then (1 : ℤ) else if b < 0 then -1 else 0)) :
    0 < a * b := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · exact mul_pos_of_neg_of_neg ha' hb'
  · simp [ha', hb', not_lt_of_ge ha'.le] at h
  · simp [ha', hb', not_lt_of_ge hb'.le] at h
  · exact mul_pos ha' hb'

private lemma step3_pullback_frame_and_horiz_signs_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (E : Euc4 → M) (hE : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    (x : Euc4) (hEbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E x) ∘ E) x))
    (F : Euc4 → M) (_hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F) (hF0 : F 0 = E x)
    {r : ℝ} (hr : 0 < r) (H : Euc4 → Euc4)
    (hHcd : ContDiffOn ℝ ∞ H (Metric.ball 0 r)) (hH0 : H 0 = x)
    (hHE : ∀ p ∈ Metric.ball (0 : Euc4) r, E (H p) = F p)
    (hHbij : Function.Bijective (fderiv ℝ H 0))
    (hPbij : Function.Bijective (euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6))) :
    let dH := LinearMap.det (fderiv ℝ H 0).toLinearMap
    let dP := LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6)).toLinearMap
    step3MapFrameSign orient F 0 =
      step3MapFrameSign orient E x * (if 0 < dH then 1 else if dH < 0 then -1 else 0) ∧
    manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) (fun v : Euc 2 => E (x + euc4IncR_A6 v)) 0 0 =
      step3MapFrameSign orient E x * (if 0 < dP then 1 else if dP < 0 then -1 else 0) := by
  intro dH dP
  let e := chartAt Euc4 (E x)
  have heAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (E x) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := E x)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hEc : ContDiffAt ℝ ∞ (e ∘ E) x :=
    contMDiffAt_iff_contDiffAt.mp (heAt.comp x hE.contMDiffAt)
  have hHa : ContDiffAt ℝ ∞ H 0 :=
    hHcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  let JE := fderiv ℝ (e ∘ E) x
  let JH := fderiv ℝ H 0
  have hdE_ne : LinearMap.det JE.toLinearMap ≠ 0 := (det_ne_zero_iff_injective JE).mpr hEbij.1
  have hdH_ne : dH ≠ 0 := (det_ne_zero_iff_injective JH).mpr hHbij.1
  have hdP_ne : dP ≠ 0 := (det_ne_zero_iff_injective _).mpr hPbij.1
  have hEF_ev : e ∘ F =ᶠ[𝓝 (0 : Euc4)] (e ∘ E) ∘ H := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr : (0 : Euc4) ∈ Metric.ball 0 r)] with p hp
    exact congrArg e (hHE p hp).symm
  have hJF : fderiv ℝ (e ∘ F) 0 = JE.comp JH := by
    rw [hEF_ev.fderiv_eq]
    exact ((show DifferentiableAt ℝ (e ∘ E) (H 0) by rw [hH0]; exact hEc.differentiableAt (by simp)).hasFDerivAt.comp
      0 (hHa.differentiableAt (by simp)).hasFDerivAt).fderiv.trans (by rw [hH0])
  constructor
  · unfold step3MapFrameSign
    dsimp only
    rw [hF0]
    change orient.chartSign e (E x) * _ = orient.chartSign e (E x) * _ * _
    rw [hJF]
    have hdet : LinearMap.det (JE.comp JH).toLinearMap = LinearMap.det JE.toLinearMap * dH :=
      LinearMap.det_comp JE.toLinearMap JH.toLinearMap
    rw [hdet, int_sign_of_real_mul_c7 hdE_ne hdH_ne, mul_assoc]
  · let α : Euc 2 → M := F ∘ euc4IncL_A6
    let β : Euc 2 → M := fun v : Euc 2 => E (x + euc4IncR_A6 v)
    have hα0 : α 0 = E x := by simp [α, hF0]
    have hα_ev : e ∘ α =ᶠ[𝓝 (0 : Euc 2)] (e ∘ F) ∘ euc4IncL_A6 := Filter.EventuallyEq.rfl
    have hα_fd : fderiv ℝ (e ∘ α) 0 = (JE.comp JH).comp euc4IncL_A6 := by
      have hFc : DifferentiableAt ℝ (e ∘ F) (euc4IncL_A6 0) := by
        simp only [map_zero]
        exact (hEF_ev.differentiableAt_iff.mpr ((show DifferentiableAt ℝ (e ∘ E) (H 0) by
          rw [hH0]; exact hEc.differentiableAt (by simp)).comp 0 (hHa.differentiableAt (by simp))))
      have hd := (hFc.hasFDerivAt.comp 0 euc4IncL_A6.hasFDerivAt).fderiv
      simp only [map_zero] at hd
      rw [hα_ev.fderiv_eq, hd, hJF]
    have hβ_fd : fderiv ℝ (e ∘ β) 0 = JE.comp euc4IncR_A6 := by
      have h1 : HasFDerivAt (e ∘ E) JE (x + euc4IncR_A6 0) := by
        simp only [map_zero, add_zero]; exact (hEc.differentiableAt (by simp)).hasFDerivAt
      exact (h1.comp 0 (step3_guideVertical_deriv x)).fderiv
    let P := euc4PrjL_A6.comp (JH.comp euc4IncL_A6)
    let A := euc4PrjR_A6.comp (JH.comp euc4IncL_A6)
    let Jprod : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
      (P.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).prod
        (A.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) +
          ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))
    let T_H : Euc4 →L[ℝ] Euc4 :=
      euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
        (Jprod.comp euc4ToEuc2ProdCLE_A6.toContinuousLinearMap)
    have hTD : transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ β) 0 0 = JE.comp T_H := by
      unfold transverseDiffMap
      rw [hα_fd, hβ_fd]
      apply ContinuousLinearMap.ext
      intro z
      change JE (JH (euc4IncL_A6 (projLeft (rfl : 2 + 2 = 4) z))) +
          JE (euc4IncR_A6 (projRight (rfl : 2 + 2 = 4) z)) = JE (T_H z)
      rw [← map_add]
      congr 1
      have hprL : projLeft (rfl : 2 + 2 = 4) z = (euc4ToEuc2Prod z).1 := by ext i; fin_cases i <;> rfl
      have hprR : projRight (rfl : 2 + 2 = 4) z = (euc4ToEuc2Prod z).2 := by ext i; fin_cases i <;> rfl
      rw [hprL, hprR]
      apply euc4ToEuc2ProdCLE_A6.injective
      change euc4ToEuc2ProdCLE_A6 (JH (euc4IncL_A6 (euc4ToEuc2Prod z).1) + euc4IncR_A6 (euc4ToEuc2Prod z).2) =
        euc4ToEuc2ProdCLE_A6 (euc4ToEuc2ProdCLE_A6.symm (Jprod (euc4ToEuc2ProdCLE_A6 z)))
      rw [euc4ToEuc2ProdCLE_A6.apply_symm_apply]
      apply Prod.ext
      · change euc4PrjL_A6 (JH (euc4IncL_A6 (euc4ToEuc2Prod z).1) + euc4IncR_A6 (euc4ToEuc2Prod z).2) = _
        rw [map_add]
        have h0 : euc4PrjL_A6 (euc4IncR_A6 (euc4ToEuc2Prod z).2) = 0 := by ext i; fin_cases i <;> rfl
        rw [h0, add_zero]; rfl
      · change euc4PrjR_A6 (JH (euc4IncL_A6 (euc4ToEuc2Prod z).1) + euc4IncR_A6 (euc4ToEuc2Prod z).2) = _
        rw [map_add]
        have h1 : euc4PrjR_A6 (euc4IncR_A6 (euc4ToEuc2Prod z).2) = (euc4ToEuc2Prod z).2 := by
          ext i; fin_cases i <;> rfl
        rw [h1]; rfl
    have hdetT : LinearMap.det T_H.toLinearMap = dP := by
      let eL := euc4ToEuc2ProdCLE_A6.toLinearEquiv
      have hconj : T_H.toLinearMap =
          (eL.symm : (Euc 2 × Euc 2) →ₗ[ℝ] Euc4) ∘ₗ
          Jprod.toLinearMap ∘ₗ (eL : Euc4 →ₗ[ℝ] Euc 2 × Euc 2) := rfl
      rw [hconj]
      have h1 : LinearMap.det ((eL.symm : (Euc 2 × Euc 2) →ₗ[ℝ] Euc4) ∘ₗ
          Jprod.toLinearMap ∘ₗ (eL : Euc4 →ₗ[ℝ] Euc 2 × Euc 2)) =
          LinearMap.det Jprod.toLinearMap := LinearMap.det_conj Jprod.toLinearMap eL.symm
      have hJp := step3_horizontal_transverse_det P A (ContinuousLinearMap.id ℝ (Euc 2)) Jprod
        (fun w v => rfl)
      rw [h1, hJp, show (ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = LinearMap.id from rfl,
        LinearMap.det_id, mul_one]
    have hdetJT : LinearMap.det (JE.comp T_H).toLinearMap = LinearMap.det JE.toLinearMap * dP :=
      (LinearMap.det_comp JE.toLinearMap T_H.toLinearMap).trans (by rw [hdetT])
    unfold manifoldTransverseSign4D transverseSign step3MapFrameSign
    dsimp only
    change orient.chartSign (chartAt Euc4 (α 0)) (α 0) *
        (if 0 < LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (chartAt Euc4 (α 0) ∘ α) (chartAt Euc4 (α 0) ∘ β) 0 0).toLinearMap then 1
         else if LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (chartAt Euc4 (α 0) ∘ α) (chartAt Euc4 (α 0) ∘ β) 0 0).toLinearMap < 0 then -1 else 0) = _
    rw [hα0]
    change orient.chartSign e (E x) *
        (if 0 < LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ β) 0 0).toLinearMap then 1
         else if LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ β) 0 0).toLinearMap < 0 then -1 else 0) =
      orient.chartSign e (E x) * _ * _
    rw [hTD, hdetJT, int_sign_of_real_mul_c7 hdE_ne hdP_ne, mul_assoc]

/-- **Section 1 Main Theorem**: Given a connected regular guide tube `(E, inv)` and two regular
transverse endpoint cap frame charts `(F₀, F₁)` with matching intrinsic frame signs and matching
guide-sheet transverse signs, produces a normalized guide chart `E'`, a positive box radius
`ρ_box`, and a concrete `NeckBlendData_A6` whose `H₀, H₁` pull back `F₀, F₁` injectively. -/
theorem exists_neckBlendData_from_guide_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ρ : ℝ} (hρ : 0 < ρ)
    (E : Euc4 → M) (inv : M → Euc4)
    (hE : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    (hEinj : Set.InjOn E (Metric.thickening ρ step3GuideAxis))
    (hEbij : ∀ z ∈ Metric.thickening ρ step3GuideAxis,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hVopen : IsOpen (E '' Metric.thickening ρ step3GuideAxis))
    (hInv : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis))
    (hEi : ∀ z ∈ Metric.thickening ρ step3GuideAxis, inv (E z) = z)
    (hiE : ∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, E (inv y) = y)
    (hiU : ∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, inv y ∈ Metric.thickening ρ step3GuideAxis)
    (F₀ F₁ : Euc4 → M)
    (hF₀ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀)
    (hF₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₁)
    (hF₀0 : F₀ 0 = E (step3GuideAxisParam (-1)))
    (hF₁0 : F₁ 0 = E (step3GuideAxisParam 1))
    (hF₀bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ 0) ∘ F₀) 0))
    (hF₁bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F₁ 0) ∘ F₁) 0))
    (htr₀ : IsManifoldTransverseAt 4
      (F₀ ∘ euc4IncL_A6) (fun v : Euc 2 => E (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0)
    (htr₁ : IsManifoldTransverseAt 4
      (F₁ ∘ euc4IncL_A6) (fun v : Euc 2 => E (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0)
    (hFrameCompat : step3MapFrameSign orient F₀ 0 = step3MapFrameSign orient F₁ 0)
    (hTransCompat :
      manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
      manifoldTransverseSign4D orient (F₁ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0)
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1) :
    ∃ (D_nf : Euc4 ≃ₜ Euc4) (ρ_box : ℝ) (B : NeckBlendData_A6),
      0 < ρ_box ∧ ContDiff ℝ ∞ D_nf ∧ ContDiff ℝ ∞ D_nf.symm ∧
      D_nf (step3GuideAxisParam (-1)) = step3GuideAxisParam (-1) ∧
      D_nf (step3GuideAxisParam 1) = step3GuideAxisParam 1 ∧
      (∀ z, ((D_nf z) 0 = 0 ∧ (D_nf z) 1 = 0) ↔ (z 0 = 0 ∧ z 1 = 0)) ∧
      D_nf '' step3GuideClosedBox ρ_box ⊆ Metric.thickening ρ step3GuideAxis ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E ∘ D_nf) ∧
      Set.InjOn (E ∘ D_nf) (step3GuideClosedBox ρ_box) ∧
      (∀ z ∈ step3GuideClosedBox ρ_box,
        Function.Bijective (fderiv ℝ (chartAt Euc4 ((E ∘ D_nf) z) ∘ (E ∘ D_nf)) z)) ∧
      Set.InjOn B.H₀ (Metric.ball 0 B.r_H) ∧
      Set.InjOn B.H₁ (Metric.ball 0 B.r_H) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, D_nf (B.H₀ z) ∈ Metric.thickening ρ step3GuideAxis) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, D_nf (B.H₁ z) ∈ Metric.thickening ρ step3GuideAxis) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, (E ∘ D_nf) (B.H₀ z) = F₀ z) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, (E ∘ D_nf) (B.H₁ z) = F₁ z) ∧
      (∀ δ u, B.cap₀ δ u = δ • blendCapMap lam₀ u) ∧
      (∀ δ u, B.cap₁ δ u = δ • blendCapMap lam₁ u) := by
  let U := Metric.thickening ρ step3GuideAxis
  have hUopen : IsOpen U := Metric.isOpen_thickening
  have hx₀ : step3GuideAxisParam (-1) ∈ U :=
    Metric.self_subset_thickening hρ _ ⟨-1, by norm_num, rfl⟩
  have hx₁ : step3GuideAxisParam 1 ∈ U :=
    Metric.self_subset_thickening hρ _ ⟨1, by norm_num, rfl⟩
  obtain ⟨r₀, hr₀, hH₀cd, hH₀0, hH₀inj, hH₀E, hH₀bij, hP₀bij⟩ :=
    exists_step3_endpointChart_pullback hUopen E inv hE hVopen hInv hEi hiE hiU
      (step3GuideAxisParam (-1)) hx₀ (hEbij _ hx₀) F₀ hF₀ hF₀0 hF₀bij htr₀
  obtain ⟨r₁, hr₁, hH₁cd, hH₁0, hH₁inj, hH₁E, hH₁bij, hP₁bij⟩ :=
    exists_step3_endpointChart_pullback hUopen E inv hE hVopen hInv hEi hiE hiU
      (step3GuideAxisParam 1) hx₁ (hEbij _ hx₁) F₁ hF₁ hF₁0 hF₁bij htr₁
  let H₀ := inv ∘ F₀
  let H₁ := inv ∘ F₁
  let eSplit := euc4ToEuc2ProdCLE_A6
  let J₀ : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    eSplit.toContinuousLinearMap.comp ((fderiv ℝ H₀ 0).comp eSplit.symm.toContinuousLinearMap)
  let J₁ : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    eSplit.toContinuousLinearMap.comp ((fderiv ℝ H₁ 0).comp eSplit.symm.toContinuousLinearMap)
  let P₀ := euc4PrjL_A6.comp ((fderiv ℝ H₀ 0).comp euc4IncL_A6)
  let P₁ := euc4PrjL_A6.comp ((fderiv ℝ H₁ 0).comp euc4IncL_A6)
  have hJ₀bij : Function.Bijective J₀ := (eSplit.bijective.comp (hH₀bij.comp eSplit.symm.bijective))
  have hJ₁bij : Function.Bijective J₁ := (eSplit.bijective.comp (hH₁bij.comp eSplit.symm.bijective))
  obtain ⟨B₀, K₀, Q₀, hQ₀bij, hJ₀split⟩ := step3_endpointSchur J₀ hJ₀bij P₀ hP₀bij (fun _ => rfl)
  obtain ⟨B₁, K₁, Q₁, hQ₁bij, hJ₁split⟩ := step3_endpointSchur J₁ hJ₁bij P₁ hP₁bij (fun _ => rfl)
  -- Determinant sign compatibility from connected guide tube `E`
  have hEsign_eq : step3MapFrameSign orient E (step3GuideAxisParam (-1)) =
      step3MapFrameSign orient E (step3GuideAxisParam 1) :=
    step3MapFrameSign_const orient hE isPreconnected_thickening_step3GuideAxis_c7 hEbij hx₀ hx₁
  have hEsign_ne : step3MapFrameSign orient E (step3GuideAxisParam (-1)) ≠ 0 :=
    (step3MapFrameSign_ne_zero_iff orient E _).mpr (hEbij _ hx₀)
  obtain ⟨hFs₀, hTs₀⟩ := step3_pullback_frame_and_horiz_signs_c7 orient E hE
    (step3GuideAxisParam (-1)) (hEbij _ hx₀) F₀ hF₀ hF₀0 hr₀ H₀ hH₀cd hH₀0
    (fun p hp => (hH₀E p hp).2) hH₀bij hP₀bij
  obtain ⟨hFs₁, hTs₁⟩ := step3_pullback_frame_and_horiz_signs_c7 orient E hE
    (step3GuideAxisParam 1) (hEbij _ hx₁) F₁ hF₁ hF₁0 hr₁ H₁ hH₁cd hH₁0
    (fun p hp => (hH₁E p hp).2) hH₁bij hP₁bij
  rw [← hEsign_eq] at hFs₁ hTs₁
  have hH_sgn_eq := mul_left_cancel₀ hEsign_ne (hFs₀.symm.trans (hFrameCompat.trans hFs₁))
  have hP_sgn_eq := mul_left_cancel₀ hEsign_ne (hTs₀.symm.trans (hTransCompat.trans hTs₁))
  have hdH₀_ne : LinearMap.det (fderiv ℝ H₀ 0).toLinearMap ≠ 0 := (det_ne_zero_iff_injective _).mpr hH₀bij.1
  have hdH₁_ne : LinearMap.det (fderiv ℝ H₁ 0).toLinearMap ≠ 0 := (det_ne_zero_iff_injective _).mpr hH₁bij.1
  have hdP₀_ne : LinearMap.det P₀.toLinearMap ≠ 0 := (det_ne_zero_iff_injective _).mpr hP₀bij.1
  have hdP₁_ne : LinearMap.det P₁.toLinearMap ≠ 0 := (det_ne_zero_iff_injective _).mpr hP₁bij.1
  have hH_mul_pos : 0 < LinearMap.det (fderiv ℝ H₀ 0).toLinearMap * LinearMap.det (fderiv ℝ H₁ 0).toLinearMap :=
    real_mul_pos_of_sign_eq_c7 hdH₀_ne hdH₁_ne hH_sgn_eq
  have hP_mul_pos : 0 < LinearMap.det P₀.toLinearMap * LinearMap.det P₁.toLinearMap :=
    real_mul_pos_of_sign_eq_c7 hdP₀_ne hdP₁_ne hP_sgn_eq
  have hdetJ₀ : LinearMap.det J₀.toLinearMap = LinearMap.det (fderiv ℝ H₀ 0).toLinearMap :=
    LinearMap.det_conj (fderiv ℝ H₀ 0).toLinearMap eSplit.toLinearEquiv
  have hdetJ₁ : LinearMap.det J₁.toLinearMap = LinearMap.det (fderiv ℝ H₁ 0).toLinearMap :=
    LinearMap.det_conj (fderiv ℝ H₁ 0).toLinearMap eSplit.toLinearEquiv
  have hQ_mul_pos : 0 < LinearMap.det Q₀.toLinearMap * LinearMap.det Q₁.toLinearMap := by
    have h0 := step3_endpointSchur_det J₀ P₀ B₀ K₀ Q₀ hJ₀split
    have h1 := step3_endpointSchur_det J₁ P₁ B₁ K₁ Q₁ hJ₁split
    rw [hdetJ₀] at h0; rw [hdetJ₁] at h1
    have hprod : LinearMap.det (fderiv ℝ H₀ 0).toLinearMap * LinearMap.det (fderiv ℝ H₁ 0).toLinearMap =
        (LinearMap.det P₀.toLinearMap * LinearMap.det P₁.toLinearMap) *
        (LinearMap.det Q₀.toLinearMap * LinearMap.det Q₁.toLinearMap) := by
      rw [h0, h1]; ring
    nlinarith
  -- Apply `exists_step3GuideEndpointNormalForm`
  obtain ⟨D_nf, ρ', P'₀, P'₁, K'₀, K'₁, Bx₀, Bx₁, Bt₀, Bt₁, a₀, a₁, b₀, b₁, c₀, c₁,
    hρ', hDcd, hDicd, hD0, hD1, hDplane, hDthick, hP'₀det, hP'₁det, ha₀, ha₁, hc₀, hc₁,
    hDf0, hDf1⟩ :=
    exists_step3GuideEndpointNormalForm hρ J₀ J₁ P₀ P₁ B₀ B₁ K₀ K₁ Q₀ Q₁ hJ₀split hJ₁split
      hP_mul_pos hQ_mul_pos
  let r_H := min r₀ r₁
  have hrH : 0 < r_H := lt_min hr₀ hr₁
  let ρ_box := ρ' / 3
  have hρ_box : 0 < ρ_box := by positivity
  have hbox_sub_thick' : step3GuideClosedBox ρ_box ⊆ Metric.thickening ρ' step3GuideAxis :=
    step3GuideClosedBox_subset_thickening hρ_box (by dsimp [ρ_box]; linarith)
  have hDbox_sub : D_nf '' step3GuideClosedBox ρ_box ⊆ U :=
    (Set.image_mono hbox_sub_thick').trans hDthick
  let H'₀ : Euc4 → Euc4 := D_nf.symm ∘ H₀
  let H'₁ : Euc4 → Euc4 := D_nf.symm ∘ H₁
  have hH'₀_cd : ContDiffOn ℝ ∞ H'₀ (Metric.ball 0 r_H) :=
    hDicd.comp_contDiffOn (hH₀cd.mono (Metric.ball_subset_ball (min_le_left _ _)))
  have hH'₁_cd : ContDiffOn ℝ ∞ H'₁ (Metric.ball 0 r_H) :=
    hDicd.comp_contDiffOn (hH₁cd.mono (Metric.ball_subset_ball (min_le_right _ _)))
  have hH'₀_0 : H'₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1] := by
    change D_nf.symm ((inv ∘ F₀) 0) = step3GuideAxisParam (-1)
    rw [hH₀0]; exact D_nf.symm_apply_eq.mpr hD0.symm
  have hH'₁_0 : H'₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
    change D_nf.symm ((inv ∘ F₁) 0) = step3GuideAxisParam 1
    rw [hH₁0]; exact D_nf.symm_apply_eq.mpr hD1.symm
  have hH'₀_fderiv : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P'₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H'₀ 0 z = euc2ProdToEuc4 (X, K'₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]) := by
    intro z
    have hHa : ContDiffAt ℝ ∞ H₀ 0 := hH₀cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    have hc := ((hDicd.differentiable (by simp) (H₀ 0)).hasFDerivAt.comp
      0 (hHa.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((D_nf.symm : Euc4 → Euc4) ∘ H₀) 0 z = _
    rw [hc, ContinuousLinearMap.comp_apply]
    have hH0eq : H₀ 0 = step3GuideAxisParam (-1) := hH₀0
    rw [hH0eq]
    have hJeq : fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (J₀ ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
      change fderiv ℝ H₀ 0 z = eSplit.symm (eSplit (fderiv ℝ H₀ 0 (eSplit.symm (eSplit z))))
      rw [eSplit.symm_apply_apply, eSplit.symm_apply_apply]
    rw [hJeq]
    exact hDf0 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  have hH'₁_fderiv : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P'₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H'₁ 0 z = euc2ProdToEuc4 (X, K'₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]) := by
    intro z
    have hHa : ContDiffAt ℝ ∞ H₁ 0 := hH₁cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
    have hc := ((hDicd.differentiable (by simp) (H₁ 0)).hasFDerivAt.comp
      0 (hHa.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((D_nf.symm : Euc4 → Euc4) ∘ H₁) 0 z = _
    rw [hc, ContinuousLinearMap.comp_apply]
    have hH1eq : H₁ 0 = step3GuideAxisParam 1 := hH₁0
    rw [hH1eq]
    have hJeq : fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (J₁ ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
      change fderiv ℝ H₁ 0 z = eSplit.symm (eSplit (fderiv ℝ H₁ 0 (eSplit.symm (eSplit z))))
      rw [eSplit.symm_apply_apply, eSplit.symm_apply_apply]
    rw [hJeq]
    exact hDf1 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  obtain ⟨B, hBrH, _, hBH₀, hBH₁, hBcap₀, hBcap₁⟩ :=
    exists_exact_neckBlendData hrH hρ_box H'₀ H'₁ hH'₀_cd hH'₁_cd hH'₀_0 hH'₁_0
      P'₀ P'₁ hP'₀det hP'₁det Bx₀ Bx₁ Bt₀ Bt₁ K'₀ K'₁ a₀ a₁ b₀ b₁ c₀ c₁
      ha₀ ha₁ hc₀ hc₁ hH'₀_fderiv hH'₁_fderiv lam₀ lam₁ hlam₀ hlam₁
  refine ⟨D_nf, ρ_box, B, hρ_box, hDcd, hDicd, hD0, hD1, hDplane, hDbox_sub,
    hE.comp hDcd.contMDiff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun δ u => by rw [hBcap₀], fun δ u => by rw [hBcap₁]⟩
  · intro x hx y hy hEq
    exact D_nf.injective (hEinj (hDbox_sub ⟨x, hx, rfl⟩) (hDbox_sub ⟨y, hy, rfl⟩) hEq)
  · intro z hz
    let e := chartAt Euc4 ((E ∘ D_nf) z)
    have heAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (E (D_nf z)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := E (D_nf z))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))
    have hEc : ContDiffAt ℝ ∞ (e ∘ E) (D_nf z) :=
      contMDiffAt_iff_contDiffAt.mp (heAt.comp (D_nf z) hE.contMDiffAt)
    have hfd := (hEc.differentiableAt (by simp)).hasFDerivAt.comp z
      (hDcd.differentiable (by simp) z).hasFDerivAt
    have hDbij : Function.Bijective (fderiv ℝ (D_nf : Euc4 → Euc4) z) := by
      have hcomp1 : (fderiv ℝ (D_nf.symm : Euc4 → Euc4) (D_nf z)).comp (fderiv ℝ (D_nf : Euc4 → Euc4) z) =
          ContinuousLinearMap.id ℝ Euc4 := by
        have hc := ((hDicd.differentiable (by simp) (D_nf z)).hasFDerivAt.comp z
          (hDcd.differentiable (by simp) z).hasFDerivAt).fderiv
        have hid : ((D_nf.symm : Euc4 → Euc4) ∘ D_nf) = id := funext D_nf.symm_apply_apply
        rw [hid, fderiv_id] at hc; exact hc.symm
      have hinj : Function.Injective (fderiv ℝ (D_nf : Euc4 → Euc4) z) := by
        intro u v hEq
        have h := congrArg (fderiv ℝ (D_nf.symm : Euc4 → Euc4) (D_nf z)) hEq
        have h1 : ((fderiv ℝ (D_nf.symm : Euc4 → Euc4) (D_nf z)).comp
            (fderiv ℝ (D_nf : Euc4 → Euc4) z)) u =
            ((fderiv ℝ (D_nf.symm : Euc4 → Euc4) (D_nf z)).comp
            (fderiv ℝ (D_nf : Euc4 → Euc4) z)) v := h
        rw [hcomp1] at h1; exact h1
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    change Function.Bijective (fderiv ℝ ((e ∘ E) ∘ D_nf) z)
    rw [hfd.fderiv]
    exact (hEbij (D_nf z) (hDbox_sub ⟨z, hz, rfl⟩)).comp hDbij
  · rw [hBrH, hBH₀]
    intro x hx y hy hEq
    exact hH₀inj (Metric.ball_subset_ball (min_le_left _ _) hx)
      (Metric.ball_subset_ball (min_le_left _ _) hy) (D_nf.symm.injective hEq)
  · rw [hBrH, hBH₁]
    intro x hx y hy hEq
    exact hH₁inj (Metric.ball_subset_ball (min_le_right _ _) hx)
      (Metric.ball_subset_ball (min_le_right _ _) hy) (D_nf.symm.injective hEq)
  · intro z hz
    rw [hBrH] at hz; rw [hBH₀]
    change D_nf (D_nf.symm (H₀ z)) ∈ U
    rw [D_nf.apply_symm_apply]
    exact (hH₀E z (Metric.ball_subset_ball (min_le_left _ _) hz)).1
  · intro z hz
    rw [hBrH] at hz; rw [hBH₁]
    change D_nf (D_nf.symm (H₁ z)) ∈ U
    rw [D_nf.apply_symm_apply]
    exact (hH₁E z (Metric.ball_subset_ball (min_le_right _ _) hz)).1
  · intro z hz
    rw [hBrH] at hz; rw [hBH₀]
    change E (D_nf (D_nf.symm (H₀ z))) = F₀ z
    rw [D_nf.apply_symm_apply]
    exact (hH₀E z (Metric.ball_subset_ball (min_le_left _ _) hz)).2
  · intro z hz
    rw [hBrH] at hz; rw [hBH₁]
    change E (D_nf (D_nf.symm (H₁ z))) = F₁ z
    rw [D_nf.apply_symm_apply]
    exact (hH₁E z (Metric.ball_subset_ball (min_le_right _ _) hz)).2

end GuideNormalForm

/-! ## Section 2 — Pole-Aligned Canonical `L` Adaptation with Fixed `Φ` -/

section PoleAlignedL

lemma adapt_poleAligned_L_c7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {r : M → HalfLine} {δ_det : ControlRadius}
    {ι₁ ι₂ χ : Type} {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅} {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hKW : ∀ k (w : SphereS2) (v : ClosedD2), (I.L k).framing (w, v) ∈ C.K_W →
      (I.L k).framing (w, v) ∈ Set.range (att (pairY k)).core)
    (hdiag : ∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2), w₀.1 2 = 0 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (I.discCInf k).core u = (I.L k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
        (annularSphereLocalCoreMap4D (I.L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0)
    (a b : SphereS2)
    (harch : ∀ k (w : SphereS2), (I.L k).core w ∈ Set.range (att (pairY k)).core ↔ w = a ∨ w = b)
    (Φ : SmoothS2Diffeo)
    (hΦN : Φ.toHomeomorph northPoleS2 = a) (hΦS : Φ.toHomeomorph southPoleS2 = b)
    (hΦeq : ∀ w : SphereS2, w.1 2 = 0 ↔ (Φ.toHomeomorph w).1 2 = 0)
    (Ψ : χ → SmoothS2Diffeo)
    (hΨN : ∀ k, (Ψ k).toHomeomorph northPoleS2 = northPoleS2)
    (hΨS : ∀ k, (Ψ k).toHomeomorph southPoleS2 = southPoleS2)
    (hΨeq : ∀ k (w : SphereS2), w.1 2 = 0 ↔ ((Ψ k).toHomeomorph w).1 2 = 0) :
    ∃ η : χ → ℝ, (∀ k, 0 < η k) ∧
      ∀ (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k) (_hrη : ∀ k, r₀ k ≤ η k) (hr₁ : ∀ k, r₀ k ≤ 1),
        ∃ I' : Step3PreparedNeckInput5D orient C S_big,
          I'.discCInf = I.discCInf ∧
          ∀ k, I'.L k = (((I.L k).reparamS2 Φ).reparamS2 (Ψ k)).shiftFrame
            0 (r₀ k) (hr₀ k) (by simpa using hr₁ k) := by
  classical
  let L₀ : χ → AnnularCInfFramedSphere M ∅ := fun k => ((I.L k).reparamS2 Φ).reparamS2 (Ψ k)
  let P : χ → SphereS2 ≃ₜ SphereS2 := fun k => (Ψ k).toHomeomorph.trans Φ.toHomeomorph
  have hP_N (k : χ) : P k northPoleS2 = a := by
    change Φ.toHomeomorph ((Ψ k).toHomeomorph northPoleS2) = a; rw [hΨN, hΦN]
  have hP_S (k : χ) : P k southPoleS2 = b := by
    change Φ.toHomeomorph ((Ψ k).toHomeomorph southPoleS2) = b; rw [hΨS, hΦS]
  have hP_eq (k : χ) (w : SphereS2) : w.1 2 = 0 ↔ (P k w).1 2 = 0 :=
    (hΨeq k w).trans (hΦeq ((Ψ k).toHomeomorph w))
  have hL₀core (k : χ) (w : SphereS2) : (L₀ k).core w = (I.L k).core (P k w) := rfl
  have hL₀arch (k : χ) (w : SphereS2) :
      (L₀ k).core w ∈ Set.range (att (pairY k)).core ↔ w = northPoleS2 ∨ w = southPoleS2 := by
    rw [hL₀core, harch, ← hP_N k, ← hP_S k]
    simp only [(P k).injective.eq_iff]
  let B : Set SphereS2 := {w | |w.1 2| ≤ 7 / 8}
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hBc : IsCompact B :=
    (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs)
      continuous_const).isCompact
  have hcore (k : χ) : ∀ w ∈ B, (L₀ k).core w ∉ Set.range (att (pairY k)).core := by
    intro w hw hh
    rcases (hL₀arch k w).mp hh with rfl | rfl
    · norm_num [B, northPoleS2] at hw
    · norm_num [B, southPoleS2] at hw
  have hZ (k : χ) : IsClosed (Set.range (att (pairY k)).core) :=
    (isCompact_range (att (pairY k)).core.continuous).isClosed
  have hηex (k : χ) := exists_annular_thin_width_of_compact_core (L₀ k) hBc (hZ k) (hcore k)
  choose η hη hthin using hηex
  refine ⟨η, hη, fun r₀ hr₀ hrη hr₁ => ?_⟩
  have hb₁ (k : χ) : ‖(0 : Euc 2)‖ + r₀ k ≤ 1 := by simpa using hr₁ k
  let L : χ → AnnularCInfFramedSphere M ∅ := fun k => (L₀ k).shiftFrame 0 (r₀ k) (hr₀ k) (hb₁ k)
  have hLcore (k : χ) : (L k).core = (L₀ k).core := by
    ext w
    change (L₀ k).framing (w, ⟨0 + r₀ k • 0, _⟩) = (L₀ k).framing (w, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hLloc (k : χ) (w : SphereS2) : annularSphereLocalCoreMap4D (L k) w = annularSphereLocalCoreMap4D (L₀ k) w := by
    funext u
    change (L₀ k).extMap (sphereLocalParam4D w u, 0 + r₀ k • 0) = (L₀ k).extMap (sphereLocalParam4D w u, 0)
    simp
  have hLrange (k : χ) : Set.range (L k).framing ⊆ Set.range (I.L k).framing := by
    refine ((L₀ k).shiftFrame_range_subset 0 (r₀ k) (hr₀ k) (hb₁ k)).trans ?_
    rw [show L₀ k = ((I.L k).reparamS2 Φ).reparamS2 (Ψ k) from rfl,
      AnnularCInfFramedSphere.reparamS2_range_framing, AnnularCInfFramedSphere.reparamS2_range_framing]
  have hLcorerange (k : χ) : Set.range (L k).core = Set.range (I.L k).core := by
    rw [hLcore, show L₀ k = ((I.L k).reparamS2 Φ).reparamS2 (Ψ k) from rfl,
      AnnularCInfFramedSphere.reparamS2_range_core, AnnularCInfFramedSphere.reparamS2_range_core]
  have hLmid : ∀ k (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W := by
    intro k w v hw hbad
    obtain ⟨⟨u, n⟩, he⟩ := hLrange k ⟨(w, v), rfl⟩
    have hhit := he ▸ hKW k u n (he.symm ▸ hbad)
    have hclean := hthin k (r₀ k) (hr₀ k) (hrη k) (hr₁ k) w hw v
    have hf_eq : (L k).framing (w, v) = (L₀ k).extMap (w.1, r₀ k • v.1) := by
      let v' : ClosedD2 := ⟨r₀ k • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀ k)]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) (hr₀ k).le).trans
          (by simpa using hr₁ k))⟩
      have he' : (L k).framing (w, v) = (L₀ k).framing (w, v') := by
        change (L₀ k).framing (w, ⟨0 + r₀ k • v.1, _⟩) = (L₀ k).framing (w, v')
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [v']))
      rw [he', ← (L₀ k).extMap_eq w v']
    exact hclean (hf_eq ▸ hhit)
  have hinj₀ (k : χ) : Function.Injective (L₀ k).framing := by
    intro x y hh
    have he : (P k x.1, x.2) = (P k y.1, y.2) := I.L_inj k hh
    injection he with hh₁ hh₂
    exact Prod.ext ((P k).injective hh₁) hh₂
  have hbij₀ (k : χ) := ((I.L k).reparamS2 Φ).reparamS2_bijective_fderiv (Ψ k)
    ((I.L k).reparamS2_bijective_fderiv Φ (I.L_bij k))
  have hHL (k : χ) : ∃ H : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, H ⟨w.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ =
        (L k).core w := by
    obtain ⟨H₁, h₁⟩ := exists_ballExtension_reparamS2 Φ (I.H_L k) (I.HL_bdy k)
    obtain ⟨H₂, h₂⟩ := exists_ballExtension_reparamS2 (Ψ k) H₁ h₁
    refine ⟨H₂, fun w => ?_⟩
    rw [hLcore, hL₀core]; exact h₂ w
  choose H hH using hHL
  have hnewdiag (k : χ) : ∃ (u₀ : ClosedD2) (w₀ : SphereS2), |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (I.discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
        (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0 := by
    obtain ⟨u₀, v₀, hvz, hiff, hsign⟩ := hdiag k
    let w₀ := (P k).symm v₀
    have hmap : P k w₀ = v₀ := (P k).apply_symm_apply v₀
    have hwz : w₀.1 2 = 0 := (hP_eq k w₀).mpr (by rw [hmap]; exact hvz)
    have hhit : discCoreMap4D (I.discCInf k) u₀.1 = (I.L k).core v₀ := by
      calc discCoreMap4D (I.discCInf k) u₀.1 = (I.discCInf k).core u₀ :=
            (I.discCInf k).extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
        _ = (I.L k).core v₀ := (hiff u₀ v₀).mpr ⟨rfl, rfl⟩
    refine ⟨u₀, w₀, by rw [hwz, abs_zero]; norm_num, ?_, ?_⟩
    · intro u w; rw [hLcore, hL₀core, hiff, ← hmap]; simp only [(P k).injective.eq_iff]
    · rw [hLloc k w₀]
      have hh₂ : discCoreMap4D (I.discCInf k) u₀.1 = ((I.L k).reparamS2 Φ).core ((Ψ k).toHomeomorph w₀) := by
        change discCoreMap4D (I.discCInf k) u₀.1 = (I.L k).core (P k w₀); rw [hmap]; exact hhit
      rw [show L₀ k = ((I.L k).reparamS2 Φ).reparamS2 (Ψ k) from rfl,
        manifoldTransverseSign4D_annular_reparamS2_right orient _ ((I.L k).reparamS2 Φ) (Ψ k) _ _ hh₂,
        manifoldTransverseSign4D_annular_reparamS2_right orient _ (I.L k) Φ _ _ hh₂]
      change manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
        (annularSphereLocalCoreMap4D (I.L k) (P k w₀)) u₀.1 (sphereLocalCoord4D (P k w₀)) ≠ 0
      rw [hmap]; exact hsign
  exact ⟨{ I with
    L := L, H_L := H
    L_sub_big := fun k => (hLrange k).trans (I.L_sub_big k)
    L_sub_thick := fun k => (hLrange k).trans (I.L_sub_thick k)
    L_small := fun k => (I.L_small k).mono (hLrange k)
    L_inj := fun k => (L₀ k).shiftFrame_framing_inj (hinj₀ k) _ _ _ _
    L_bij := fun k => (L₀ k).shiftFrame_bijective_fderiv (hbij₀ k) _ _ _ _
    L_mid_KW := hLmid
    L_disj_bdy := fun k l => (I.L_disj_bdy k l).mono_left (hLrange k)
    L_pw := fun k l hne => (I.L_pw hne).mono (hLrange k) (hLrange l)
    L_disc_diag := hnewdiag
    L_disc_off := fun k l hne => by rw [hLcorerange]; exact I.L_disc_off k l hne
    HL_bdy := hH }, rfl, fun _ => rfl⟩

end PoleAlignedL

/-! ## Section 3 — Five-Zone Core Evaluation for `SmoothDoubleTubeNeckData` -/

section CoreEvaluation

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {L G : AnnularCInfFramedSphere M K}
  {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
  (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)

lemma step3_doubleTube_core_north_c7 {w : SphereS2} (hw : 5 / 8 < w.1 2) :
    let w' : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩
    N.toAnnularCInfFramedSphere.core w = (G.shiftFrame v₁ r₀ hr₀ hb₁).core w' ∧
      -1 / 4 < w'.1 2 := by
  intro w'
  refine ⟨?_, ?_⟩
  · change N.extMapRaw (w.1, 0) = _
    unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
    rw [unitVec3_of_mem_sphere w.2, doubleTubeSqV_eq_self (by norm_num), ite_eq_left hw]
    exact (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩
  · change -1 / 4 < doubleCapLatNorth (w.1 2)
    have h58 : doubleCapLatNorth (5 / 8) = -1 / 4 := by
      rw [doubleCapLatNorth_of_le (by norm_num)]; norm_num
    rw [← h58]; exact strictMono_doubleCapLatNorth hw

lemma step3_doubleTube_core_mid_c7 {w : SphereS2} (hw : |w.1 2| < 3 / 8) :
    let w' : SphereS2 := ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (hw.trans (by norm_num))⟩
    N.toAnnularCInfFramedSphere.core w = L.core w' ∧
      |w'.1 2| < 3 / 4 := by
  intro w'
  have hab := abs_lt.mp hw
  refine ⟨?_, ?_⟩
  · change N.extMapRaw (w.1, 0) = _
    unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
    rw [unitVec3_of_mem_sphere w.2, doubleTubeSqV_eq_self (by norm_num),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith [hab.1])]
    exact L.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩
  · change |2 * w.1 2| < 3 / 4
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

lemma step3_doubleTube_core_south_c7 {w : SphereS2} (hw : w.1 2 < -5 / 8) :
    let w' : SphereS2 := ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩
    N.toAnnularCInfFramedSphere.core w = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core w' ∧
      w'.1 2 < 1 / 4 := by
  intro w'
  refine ⟨?_, ?_⟩
  · change N.extMapRaw (w.1, 0) = _
    unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
    rw [unitVec3_of_mem_sphere w.2, doubleTubeSqV_eq_self (by norm_num),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩
  · change -(doubleCapLatNorth (-w.1 2)) < 1 / 4
    have h58 : doubleCapLatNorth (5 / 8) = -1 / 4 := by
      rw [doubleCapLatNorth_of_le (by norm_num)]; norm_num
    have hgt : -1 / 4 < doubleCapLatNorth (-w.1 2) := h58 ▸ strictMono_doubleCapLatNorth (by linarith)
    linarith

lemma step3_doubleTube_core_neck1_c7 {w : SphereS2} (hw : |w.1 2 - 1 / 2| ≤ 1 / 8) :
    N.toAnnularCInfFramedSphere.core w = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, 0)) :=
  N.core_eq_neck1_extended w (hw.trans_lt (by norm_num))

lemma step3_doubleTube_core_neck2_c7 {w : SphereS2} (hw : |w.1 2 + 1 / 2| ≤ 1 / 8) :
    N.toAnnularCInfFramedSphere.core w = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, 0)) :=
  N.core_eq_neck2_extended w (hw.trans_lt (by norm_num))

/-- Exhaustive 5-zone trichotomy for any point `w : SphereS2`. -/
lemma sphereS2_five_zones_c7 (w : SphereS2) :
    5 / 8 < w.1 2 ∨ |w.1 2 - 1 / 2| ≤ 1 / 8 ∨ |w.1 2| < 3 / 8 ∨
      |w.1 2 + 1 / 2| ≤ 1 / 8 ∨ w.1 2 < -5 / 8 := by
  by_cases h1 : 5 / 8 < w.1 2
  · exact Or.inl h1
  · by_cases h2 : 3 / 8 ≤ w.1 2
    · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
    · by_cases h3 : -3 / 8 < w.1 2
      · exact Or.inr (Or.inr (Or.inl (abs_lt.mpr ⟨by linarith, lt_of_not_ge h2⟩)))
      · by_cases h4 : -5 / 8 ≤ w.1 2
        · exact Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (lt_of_not_ge h4))))

end CoreEvaluation

#print axioms exists_neckBlendData_from_guide_c7
#print axioms adapt_poleAligned_L_c7
#print axioms step3_doubleTube_core_north_c7
#print axioms step3_doubleTube_core_mid_c7
#print axioms step3_doubleTube_core_south_c7

end Poincare4DModern.Outer
