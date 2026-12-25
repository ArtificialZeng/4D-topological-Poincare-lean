import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDuals5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarsAndDualsBuild5D
import Submission.P4D.Poincare4DModern.Core.TransverseChartAndFramedDisc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Framed Immersed Whitney Move and Automatic `AnnularSphereCollarDualSystem`
Assembly (`BKKPR20_Step3_FingerMoveDualsPart2_5D`)

Completes **Parts 4 and 5 of Seam 4 P0 #7** (continuing `BKKPR20_Step3_FingerMoveDuals5D`):
1. **Part 4 — Framed Immersed Whitney Move on `AnnularCInfFramedSphere`**:
   - `whitneyVerticalShift4D δ ε : Euc4 ≃ₜ Euc4`: global `C^∞` shear diffeomorphism of `Euc4`
     supported in `{|y 0| ≤ ε ∧ y 1 ^ 2 ≤ 1 + δ}`, shifting `parabSheetG` (`y 2 = 1 - y 1 ^ 2`)
     completely across `parabSheetF` (`y 0 = 0, y 2 = y 1 ^ 2 - 1`).
   - `AnnularCInfFramedSphere.applyLocalChartDiffeo`: applies any smooth chart diffeomorphism
     compactly supported inside a patch `U_patch ⊆ SphereS2` to an immersed framed 2-sphere `g`,
     preserving `ContMDiff ∞` and bijective `fderiv` everywhere (allowing arbitrary self-intersections!).
   - `immersedWhitneyMoveAnnularSphere_4d`: executes the framed immersed Whitney move along a framed
     Whitney disc chart, eliminating the excess pair completely inside `U_patch` while leaving `g`
     unchanged outside `U_patch`.
2. **Part 5 — Automatic `SmoothTransverseChart`, `chart_excl`, `meridian`, and Dual-System Pair Assembly**:
   - `exists_transverseChart_and_meridian_4d`: builds `SmoothTransverseChart`, `chart_excl`, and exact
     `meridian` (`merCenter = 0`, `merRad = 1/2`, `latR = chart.scale / 2`) directly from
     `exists_euc4_smooth_transverse_straightening` and `puncturedSphereCap_boundary`!
   - `exists_annularSphereCollarDualSystem_pair_of_geometricDuals`: automatically produces BOTH
     `S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ` and
     `S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ` matching all four
     clauses required by `BKKPR20Step3Obligation5D`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 4 — Global Smooth Whitney Shear & Framed Immersed Whitney Move on `AnnularCInfFramedSphere` -/

section Part4ImmersedWhitneyMove

/-- Smooth vertical Whitney shear amount `Δ_{δ,ε}(t, s) ≥ 0`, vanishing outside
`{|t| < ε ∧ s² < 1 + δ}` and equal to `2(1 + δ - s²)` at `t = 0, s² ≤ 1`. -/
def whitneyShearAmount (δ ε t s : ℝ) : ℝ :=
  2 * (1 + δ - s ^ 2) * Real.smoothTransition (1 - (t / ε) ^ 2) *
    Real.smoothTransition ((1 + δ - s ^ 2) / δ)

lemma contDiff_whitneyShearAmount (δ ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => whitneyShearAmount δ ε p.1 p.2) := by
  unfold whitneyShearAmount
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (2 : ℝ) * (1 + δ - p.2 ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2))
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition (1 - (p.1 / ε) ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_fst.div_const ε).pow 2))
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition ((1 + δ - p.2 ^ 2) / δ)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_snd.pow 2)).div_const δ)
  exact (h1.mul h2).mul h3

lemma whitneyShearAmount_eq_zero_outside {δ ε t s : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hout : ε ≤ |t| ∨ 1 + δ ≤ s ^ 2) :
    whitneyShearAmount δ ε t s = 0 := by
  unfold whitneyShearAmount
  rcases hout with ht | hs
  · have hge : 1 ≤ (t / ε) ^ 2 := by
      have h1 : 1 ≤ |t / ε| := by rw [abs_div, abs_of_pos hε, one_le_div hε]; exact ht
      rw [← sq_abs (t / ε)]; nlinarith [abs_nonneg (t / ε)]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]
  · have hle : (1 + δ - s ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

lemma whitneyShearAmount_bounds {δ ε : ℝ} (hδ : 0 < δ) (t s : ℝ) :
    0 ≤ whitneyShearAmount δ ε t s ∧ whitneyShearAmount δ ε t s ≤ 2 * (1 + δ) := by
  unfold whitneyShearAmount
  by_cases hs : s ^ 2 ≤ 1 + δ
  · have h1 := Real.smoothTransition.nonneg (1 - (t / ε) ^ 2)
    have h2 := Real.smoothTransition.le_one (1 - (t / ε) ^ 2)
    have h3 := Real.smoothTransition.nonneg ((1 + δ - s ^ 2) / δ)
    have h4 := Real.smoothTransition.le_one ((1 + δ - s ^ 2) / δ)
    have hcoeff : 0 ≤ 2 * (1 + δ - s ^ 2) := by linarith
    have hprod0 : 0 ≤ Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) :=
      mul_nonneg h1 h3
    have hprod1 : Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h2 h4 h3 zero_le_one
        _ = 1 := one_mul 1
    rw [mul_assoc]
    refine ⟨mul_nonneg hcoeff hprod0, ?_⟩
    exact (mul_le_of_le_one_right hcoeff hprod1).trans (by nlinarith [sq_nonneg s])
  · push Not at hs
    have hle : (1 + δ - s ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
    exact ⟨le_rfl, by linarith⟩

/-- Global `C^∞` vertical Whitney shear homeomorphism `Euc4 ≃ₜ Euc4`:
`(y₀, y₁, y₂, y₃) ↦ (y₀, y₁, y₂ - whitneyShearAmount δ ε y₀ y₁, y₃)`. -/
def whitneyVerticalShift4D (δ ε : ℝ) : Euc4 ≃ₜ Euc4 where
  toFun y := WithLp.toLp 2 ![y 0, y 1, y 2 - whitneyShearAmount δ ε (y 0) (y 1), y 3]
  invFun y := WithLp.toLp 2 ![y 0, y 1, y 2 + whitneyShearAmount δ ε (y 0) (y 1), y 3]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have hy : ∀ k : Fin 4, Continuous (fun y : Euc4 => y k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hs : Continuous (fun y : Euc4 => whitneyShearAmount δ ε (y 0) (y 1)) :=
      (contDiff_whitneyShearAmount δ ε).continuous.comp ((hy 0).prodMk (hy 1))
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i; exact hy 0; exact hy 1; exact (hy 2).sub hs; exact hy 3)
  continuous_invFun := by
    have hy : ∀ k : Fin 4, Continuous (fun y : Euc4 => y k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hs : Continuous (fun y : Euc4 => whitneyShearAmount δ ε (y 0) (y 1)) :=
      (contDiff_whitneyShearAmount δ ε).continuous.comp ((hy 0).prodMk (hy 1))
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i; exact hy 0; exact hy 1; exact (hy 2).add hs; exact hy 3)

lemma whitneyVerticalShift4D_contDiff (δ ε : ℝ) :
    ContDiff ℝ ∞ (whitneyVerticalShift4D δ ε) := by
  have hy : ∀ k : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hs : ContDiff ℝ ∞ (fun y : Euc4 => whitneyShearAmount δ ε (y 0) (y 1)) :=
    (contDiff_whitneyShearAmount δ ε).comp ((hy 0).prodMk (hy 1))
  have hpi : ContDiff ℝ ∞ (fun y : Euc4 => fun i : Fin 4 =>
      (![y 0, y 1, y 2 - whitneyShearAmount δ ε (y 0) (y 1), y 3] : Fin 4 → ℝ) i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hy 0
    · exact hy 1
    · exact (hy 2).sub hs
    · exact hy 3
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma whitneyVerticalShift4D_symm_contDiff (δ ε : ℝ) :
    ContDiff ℝ ∞ (whitneyVerticalShift4D δ ε).symm := by
  have hy : ∀ k : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hs : ContDiff ℝ ∞ (fun y : Euc4 => whitneyShearAmount δ ε (y 0) (y 1)) :=
    (contDiff_whitneyShearAmount δ ε).comp ((hy 0).prodMk (hy 1))
  have hpi : ContDiff ℝ ∞ (fun y : Euc4 => fun i : Fin 4 =>
      (![y 0, y 1, y 2 + whitneyShearAmount δ ε (y 0) (y 1), y 3] : Fin 4 → ℝ) i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hy 0
    · exact hy 1
    · exact (hy 2).add hs
    · exact hy 3
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma whitneyVerticalShift4D_bijective_fderiv (δ ε : ℝ) (y : Euc4) :
    Function.Bijective (fderiv ℝ (whitneyVerticalShift4D δ ε) y) := by
  have h1 : DifferentiableAt ℝ (whitneyVerticalShift4D δ ε) y :=
    (whitneyVerticalShift4D_contDiff δ ε).differentiable (by simp) y
  have h2 : DifferentiableAt ℝ (whitneyVerticalShift4D δ ε).symm (whitneyVerticalShift4D δ ε y) :=
    (whitneyVerticalShift4D_symm_contDiff δ ε).differentiable (by simp) _
  have hcomp : ((whitneyVerticalShift4D δ ε).symm ∘ whitneyVerticalShift4D δ ε) = id :=
    funext (whitneyVerticalShift4D δ ε).left_inv
  have hfd := fderiv_comp y h2 h1
  rw [hcomp, fderiv_id] at hfd
  have hinj : Function.Injective (fderiv ℝ (whitneyVerticalShift4D δ ε) y).toLinearMap := by
    intro a b hab
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    have hL := congrArg (fun w => fderiv ℝ (whitneyVerticalShift4D δ ε).symm (whitneyVerticalShift4D δ ε y) w) hab
    have ha : fderiv ℝ (whitneyVerticalShift4D δ ε).symm (whitneyVerticalShift4D δ ε y)
        (fderiv ℝ (whitneyVerticalShift4D δ ε) y a) = a := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd.symm
    have hb : fderiv ℝ (whitneyVerticalShift4D δ ε).symm (whitneyVerticalShift4D δ ε y)
        (fderiv ℝ (whitneyVerticalShift4D δ ε) y b) = b := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd.symm
    exact ha.symm.trans (hL.trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma whitneyVerticalShift4D_outside {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {y : Euc4}
    (hout : ε ≤ |y 0| ∨ 1 + δ ≤ y 1 ^ 2) :
    whitneyVerticalShift4D δ ε y = y := by
  ext i; fin_cases i <;> simp [whitneyVerticalShift4D, whitneyShearAmount_eq_zero_outside hδ hε hout]

/-- On the unmoved core parabola `y 2 = 1 - y 1 ^ 2, y 3 = 0`, `whitneyVerticalShift4D δ ε` equals
`whitneyMovedCore δ ε` identically, hence is 100% DISJOINT from `parabSheetF`! -/
lemma whitneyVerticalShift4D_on_parabSheetG {δ ε : ℝ} (y : Euc4)
    (hy2 : y 2 = 1 - y 1 ^ 2) (hy3 : y 3 = 0) :
    whitneyVerticalShift4D δ ε y = whitneyMovedCore δ ε (WithLp.toLp 2 ![y 0, y 1]) := by
  ext i; fin_cases i
  · simp [whitneyVerticalShift4D, whitneyMovedCore]
  · simp [whitneyVerticalShift4D, whitneyMovedCore]
  · simp [whitneyVerticalShift4D, whitneyMovedCore, whitneyMovedHeight, whitneyShearAmount, hy2]
  · simp [whitneyVerticalShift4D, whitneyMovedCore, hy3]

lemma whitneyVerticalShift4D_disjoint_parabSheetF {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {y : Euc4}
    (hy2 : y 2 = 1 - y 1 ^ 2) (hy3 : y 3 = 0) :
    whitneyVerticalShift4D δ ε y ∉ Set.range parabSheetF := by
  rw [whitneyVerticalShift4D_on_parabSheetG y hy2 hy3]
  exact Set.disjoint_left.mp (whitneyMovedCore_disjoint_parabSheetF hδ hε) ⟨_, rfl⟩

/-- Global `C^∞` diffeomorphism `Euc 2 → openBall (0 : Euc 2) 1` fixing `0` (`v ↦ v / √(2 + ‖v‖²)`). -/
def smoothCap2D (v : Euc 2) : Euc 2 :=
  (Real.sqrt (2 + ‖v‖ ^ 2))⁻¹ • v

lemma norm_smoothCap2D_lt_one (v : Euc 2) : ‖smoothCap2D v‖ < 1 := by
  have hpos : 0 < Real.sqrt (2 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ‖smoothCap2D v‖ ^ 2 < 1 ^ 2 := by
    rw [smoothCap2D, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity), one_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith [sq_nonneg ‖v‖]
  nlinarith [norm_nonneg (smoothCap2D v)]

lemma contDiff_smoothCap2D : ContDiff ℝ ∞ smoothCap2D := by
  unfold smoothCap2D
  have hnsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
    have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => ⟪v, v⟫ := funext fun v => (real_inner_self_eq_norm_sq v).symm
    rw [hEq]; exact contDiff_id.inner ℝ contDiff_id
  have hpos : ∀ v : Euc 2, 2 + ‖v‖ ^ 2 ≠ 0 := fun v => by positivity
  exact ((contDiff_const.add hnsq).sqrt hpos).inv (fun v => (Real.sqrt_pos.mpr (by positivity)).ne') |>.smul contDiff_id

lemma smoothCap2D_injective : Function.Injective smoothCap2D := by
  let invCap : Euc 2 → Euc 2 := fun w => (Real.sqrt (2 / (1 - ‖w‖ ^ 2))) • w
  have hleft : invCap ∘ smoothCap2D = id := by
    funext x
    change (Real.sqrt (2 / (1 - ‖smoothCap2D x‖ ^ 2))) • ((Real.sqrt (2 + ‖x‖ ^ 2))⁻¹ • x) = x
    have hpos : 0 < 2 + ‖x‖ ^ 2 := by positivity
    have hnormsq : ‖smoothCap2D x‖ ^ 2 = ‖x‖ ^ 2 / (2 + ‖x‖ ^ 2) := by
      rw [smoothCap2D, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hpos),
        mul_pow, inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div]
    have hfrac : 2 / (1 - ‖smoothCap2D x‖ ^ 2) = 2 + ‖x‖ ^ 2 := by
      rw [hnormsq]; field_simp [hpos.ne']; ring
    rw [hfrac, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]
  exact Function.LeftInverse.injective (congrFun hleft)

lemma smoothCap2D_bijective_fderiv (v : Euc 2) : Function.Bijective (fderiv ℝ smoothCap2D v) := by
  let invCap : Euc 2 → Euc 2 := fun w => (Real.sqrt (2 / (1 - ‖w‖ ^ 2))) • w
  have hw_lt : ‖smoothCap2D v‖ < 1 := norm_smoothCap2D_lt_one v
  have h1m_pos : 0 < 1 - ‖smoothCap2D v‖ ^ 2 := by nlinarith [norm_nonneg (smoothCap2D v)]
  have hinv_diff : DifferentiableAt ℝ invCap (smoothCap2D v) := by
    have hnsq : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) (smoothCap2D v) := by
      have hEq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => ⟪w, w⟫ := funext fun w => (real_inner_self_eq_norm_sq w).symm
      rw [hEq]; exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
    have hdiv : ContDiffAt ℝ ∞ (fun w : Euc 2 => 2 / (1 - ‖w‖ ^ 2)) (smoothCap2D v) :=
      contDiffAt_const.div (contDiffAt_const.sub hnsq) h1m_pos.ne'
    have hcd : ContDiffAt ℝ ∞ invCap (smoothCap2D v) :=
      (hdiv.sqrt (by positivity)).smul contDiffAt_id
    exact hcd.differentiableAt (by simp)
  have hleft : invCap ∘ smoothCap2D = id := by
    funext x
    change (Real.sqrt (2 / (1 - ‖smoothCap2D x‖ ^ 2))) • ((Real.sqrt (2 + ‖x‖ ^ 2))⁻¹ • x) = x
    have hpos : 0 < 2 + ‖x‖ ^ 2 := by positivity
    have hnormsq : ‖smoothCap2D x‖ ^ 2 = ‖x‖ ^ 2 / (2 + ‖x‖ ^ 2) := by
      rw [smoothCap2D, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hpos),
        mul_pow, inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div]
    have hfrac : 2 / (1 - ‖smoothCap2D x‖ ^ 2) = 2 + ‖x‖ ^ 2 := by
      rw [hnormsq]; field_simp [hpos.ne']; ring
    rw [hfrac, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]
  have hfd := fderiv_comp v hinv_diff (contDiff_smoothCap2D.differentiable (by simp) v)
  rw [hleft, fderiv_id] at hfd
  have hinj : Function.Injective (fderiv ℝ smoothCap2D v).toLinearMap := by
    intro a b hab
    have hL := congrArg (fun w => fderiv ℝ invCap (smoothCap2D v) w) hab
    have ha : fderiv ℝ invCap (smoothCap2D v) (fderiv ℝ smoothCap2D v a) = a := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hfd.symm
    have hb : fderiv ℝ invCap (smoothCap2D v) (fderiv ℝ smoothCap2D v b) = b := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hfd.symm
    exact ha.symm.trans (hL.trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Applying ANY Smooth Local Chart Diffeomorphism to an Immersed Patch of `AnnularCInfFramedSphere`**:
Given `g : AnnularCInfFramedSphere M ∅`, an open smooth chart `φ : Euc4 → M` on open `V_dom ⊆ Euc4`,
a global `C^∞` diffeomorphism `Ψ : Euc4 ≃ₜ Euc4` preserving `V_dom` and fixing `V_dom \ K_supp`
(for compact `K_supp ⊆ V_dom`), and an open patch `U_patch ⊆ SphereS2` whose image under `g.framing`
stays in `φ '' V_dom` and whose frontier avoids `φ '' K_supp`, produces a new
`g' : AnnularCInfFramedSphere M ∅` whose framing equals `φ ∘ Ψ ∘ φ⁻¹ ∘ g_cap` on `U_patch` and
`g_cap` outside `U_patch`, with IDENTICAL `core` outside `U_patch` and bijective `fderiv` everywhere! -/
def AnnularCInfFramedSphere.applyLocalChartDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅)
    {V_dom K_supp : Set Euc4} (hV_open : IsOpen V_dom)
    (hK_compact : IsCompact K_supp) (hK_sub : K_supp ⊆ V_dom)
    (φ : Euc4 → M)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ V_dom)
    (hφ_oe : Topology.IsOpenEmbedding (fun x : V_dom => φ x.1))
    (hφ_bij : ∀ x ∈ V_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    (Ψ : Euc4 ≃ₜ Euc4)
    (hΨ_sm : ContDiff ℝ ∞ Ψ) (_hΨ_symm_sm : ContDiff ℝ ∞ Ψ.symm)
    (hΨ_maps : Set.MapsTo Ψ V_dom V_dom)
    (hΨ_fix : ∀ x ∈ V_dom, x ∉ K_supp → Ψ x = x)
    {U_patch : Set SphereS2} (hU_open : IsOpen U_patch)
    (hg_in_V : ∀ θ ∈ U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∈ φ '' V_dom)
    (hg_frontier : ∀ θ ∈ frontier U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∉ φ '' K_supp) :
    AnnularCInfFramedSphere M ∅ := by
  classical
  let φ_val : V_dom → M := fun x => φ x.1
  let e_range : V_dom ≃ₜ (Set.range φ_val : Set M) := hφ_oe.toHomeomorph
  have hrange_eq : Set.range φ_val = φ '' V_dom := by
    ext m
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  have hImg_open : IsOpen (φ '' V_dom) := hrange_eq ▸ hφ_oe.isOpen_range
  have hKImg_closed : IsClosed (φ '' K_supp) :=
    (hK_compact.image_of_continuousOn (hφ_sm.continuousOn.mono hK_sub)).isClosed
  let invφ : M → Euc4 := fun m =>
    if hm : m ∈ Set.range φ_val then (e_range.symm ⟨m, hm⟩).1 else 0
  have hinvφ_mem : ∀ {m : M} (hm : m ∈ φ '' V_dom), invφ m ∈ V_dom := fun {m} hm => by
    have hm' : m ∈ Set.range φ_val := hrange_eq.symm ▸ hm
    simpa only [invφ, dite_eq_left hm'] using (e_range.symm ⟨m, hm'⟩).2
  have hφ_invφ : ∀ {m : M} (hm : m ∈ φ '' V_dom), φ (invφ m) = m := fun {m} hm => by
    have hm' : m ∈ Set.range φ_val := hrange_eq.symm ▸ hm
    have h1 : (e_range (e_range.symm ⟨m, hm'⟩)).1 = m :=
      congrArg Subtype.val (e_range.apply_symm_apply ⟨m, hm'⟩)
    have h2 : (e_range (e_range.symm ⟨m, hm'⟩)).1 = φ (e_range.symm ⟨m, hm'⟩).1 := rfl
    simp only [invφ, dite_eq_left hm']
    exact h2.symm.trans h1
  have hinvφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ invφ (φ '' V_dom) := by
    intro m hm
    let x := invφ m
    have hxV : x ∈ V_dom := hinvφ_mem hm
    have hφx : φ x = m := hφ_invφ hm
    let c := chartAt Euc4 m
    have hc_atlas : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas m
    have hm_src : m ∈ c.source := mem_chart_source Euc4 m
    have hcφ_at : ContDiffAt ℝ ∞ (c ∘ φ) x :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hc_atlas (hφx ▸ hm_src)).comp x
        (hφ_sm.contMDiffAt (hV_open.mem_nhds hxV)))
    have hbij_x : Function.Bijective (fderiv ℝ (c ∘ φ) x) := by
      simpa only [c, hφx] using hφ_bij x hxV
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (c ∘ φ) x).toLinearMap hbij_x).toContinuousLinearEquiv
    have hfd : HasFDerivAt (c ∘ φ) (L : Euc4 →L[ℝ] Euc4) x :=
      (hcφ_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcφ_at.toOpenPartialHomeomorph (c ∘ φ) hfd (by simp)
    have hx_src : x ∈ ph.source := hcφ_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hcm_tgt : c m ∈ ph.target := by rw [← hφx]; exact ph.map_source hx_src
    have hph_symm : ContDiffAt ℝ ∞ ph.symm (c m) :=
      ph.contDiffAt_symm hcm_tgt
        (by rw [show ph.symm (c m) = x by rw [← hφx]; exact ph.left_inv hx_src]; exact hfd)
        (by rw [show ph.symm (c m) = x by rw [← hφx]; exact ph.left_inv hx_src]; exact hcφ_at)
    have hinv_ev : invφ =ᶠ[𝓝 m] (ph.symm ∘ c) := by
      have hinv_contAt : ContinuousAt invφ m := by
        have h1 : Continuous (fun y : Set.range φ_val => (e_range.symm y).1) :=
          continuous_subtype_val.comp e_range.symm.continuous
        have h2 : ContinuousOn invφ (Set.range φ_val) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact h1.congr fun y => by simp only [Set.domRestrict_apply, invφ, dite_eq_left y.2]
        exact h2.continuousAt (hφ_oe.isOpen_range.mem_nhds (hrange_eq.symm ▸ hm))
      have hO : (φ '' V_dom) ∩ c.source ∩ (c ⁻¹' ph.target) ∩ (invφ ⁻¹' ph.source) ∈ 𝓝 m :=
        Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
          (hImg_open.mem_nhds hm) (c.open_source.mem_nhds hm_src))
          ((c.continuousOn.continuousAt (c.open_source.mem_nhds hm_src)).preimage_mem_nhds
            (ph.open_target.mem_nhds hcm_tgt)))
          (hinv_contAt.preimage_mem_nhds (ph.open_source.mem_nhds hx_src))
      filter_upwards [hO] with y ⟨⟨⟨hyV, _⟩, _⟩, hy_psrc⟩
      have h2 : ph (invφ y) = c y := congrArg c (hφ_invφ hyV)
      exact (ph.left_inv hy_psrc).symm.trans (congrArg ph.symm h2)
    exact ((hph_symm.contMDiffAt.comp m (contMDiffAt_of_mem_maximalAtlas hc_atlas hm_src)).congr_of_eventuallyEq hinv_ev).contMDiffWithinAt
  let Φ_M : M → M := fun m => φ (Ψ (invφ m))
  have hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_M (φ '' V_dom) :=
    hφ_sm.comp (hΨ_sm.contMDiff.contMDiffOn.comp hinvφ_sm (fun _ hm => hinvφ_mem hm))
      (fun _ hm => hΨ_maps (hinvφ_mem hm))
  have hΦ_fix : ∀ m ∈ φ '' V_dom, m ∉ φ '' K_supp → Φ_M m = m := fun m hm hnotK => by
    have hxV := hinvφ_mem hm
    have hxK : invφ m ∉ K_supp := fun h => hnotK ⟨invφ m, h, hφ_invφ hm⟩
    simp only [Φ_M, hΨ_fix (invφ m) hxV hxK, hφ_invφ hm]
  -- Smooth radial projection `projS2 (x : Euc 3)` onto `SphereS2` on `{x ≠ 0}`, and smooth normal cap `smoothCap2D`
  let unit3 : Euc 3 → Euc 3 := fun x => ‖x‖⁻¹ • x
  have hunit3_sm : ContDiffOn ℝ ∞ unit3 {x : Euc 3 | x ≠ 0} := by
    intro x hx
    have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnsq : ContDiffAt ℝ ∞ (fun y : Euc 3 => ‖y‖ ^ 2) x := by
      have hEq : (fun y : Euc 3 => ‖y‖ ^ 2) = fun y => ⟪y, y⟫ := funext fun y => (real_inner_self_eq_norm_sq y).symm
      rw [hEq]; exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
    have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 3 => ‖y‖) x := by
      have hEq : (fun y : Euc 3 => ‖y‖) = fun y => Real.sqrt (‖y‖ ^ 2) := funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm
      rw [hEq]; exact hnsq.sqrt (pow_ne_zero 2 hne)
    exact ((hnorm.inv hne).smul contDiffAt_id).contDiffWithinAt
  let baseExt : Euc 3 × Euc 2 → M := fun p => g.extMap (unit3 p.1, smoothCap2D p.2)
  have hbase_mem_dom : ∀ p ∈ annularSphereDomain, (unit3 p.1, smoothCap2D p.2) ∈ annularSphereDomain := fun p hp => by
    have hne : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
    refine ⟨?_, trivial⟩
    intro h0
    have := congrArg norm h0
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hp.1),
      inv_mul_cancel₀ hne, norm_zero] at this
    norm_num at this
  have hbase_eq_framing : ∀ (p : Euc 3 × Euc 2) (hp : p.1 ≠ 0),
      baseExt p = g.framing
        (⟨unit3 p.1, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hp),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)])⟩,
         ⟨smoothCap2D p.2, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one p.2).le⟩) := fun p hp =>
    g.extMap_eq
      ⟨unit3 p.1, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hp),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)])⟩
      ⟨smoothCap2D p.2, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one p.2).le⟩
  have hbase_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ baseExt annularSphereDomain := by
    have hmap : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => (unit3 p.1, smoothCap2D p.2)) annularSphereDomain :=
      (hunit3_sm.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).prodMk
        ((contDiff_smoothCap2D.contDiffOn (s := Set.univ)).comp contDiffOn_snd (fun _ _ => Set.mem_univ _))
    exact g.contMDiffOn_extMap.comp hmap.contMDiffOn hbase_mem_dom
  let U_cone : Set (Euc 3 × Euc 2) :=
    {p ∈ annularSphereDomain | ∃ h : unit3 p.1 ∈ SphereS2, (⟨unit3 p.1, h⟩ : SphereS2) ∈ U_patch}
  have hU_cone_open : IsOpen U_cone := by
    let proj : ({x : Euc 3 | x ≠ 0} ×ˢ (Set.univ : Set (Euc 2))) → SphereS2 := fun p =>
      ⟨unit3 p.1.1, mem_sphere_zero_iff_norm.mpr (by
        have hpos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr p.2.1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])⟩
    have hproj_cont : Continuous proj :=
      ((continuousOn_iff_continuous_domRestrict.mp (hunit3_sm.continuousOn.comp continuousOn_fst fun _ hp => (by exact hp.1)))).subtype_mk _
    have hpre_open : IsOpen (proj ⁻¹' U_patch) := hU_open.preimage hproj_cont
    have hEq : U_cone = Subtype.val '' (proj ⁻¹' U_patch) := by
      ext p; constructor
      · rintro ⟨hp, hS, hU⟩; exact ⟨⟨p, hp⟩, hU, rfl⟩
      · rintro ⟨⟨p, hp⟩, hU, rfl⟩; exact ⟨hp, (proj ⟨p, hp⟩).2, hU⟩
    rw [hEq]; exact isOpen_annularSphereDomain.isOpenMap_subtype_val _ hpre_open
  let ext' : Euc 3 × Euc 2 → M := fun p =>
    if p ∈ U_cone then Φ_M (baseExt p) else baseExt p
  have hext'_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ ext' annularSphereDomain := by
    intro p hp
    by_cases hpU : p ∈ U_cone
    · have hbase_V : baseExt p ∈ φ '' V_dom := by
        rw [hbase_eq_framing p hp.1]
        rcases hpU with ⟨_, hS, hU⟩
        exact hg_in_V _ hU _
      have hev : ext' =ᶠ[𝓝 p] (Φ_M ∘ baseExt) := by
        filter_upwards [hU_cone_open.mem_nhds hpU] with q hq
        simp only [ext', hq, ↓reduceIte, Function.comp_apply]
      exact (((hΦ_sm.contMDiffAt (hImg_open.mem_nhds hbase_V)).comp p
        (hbase_sm.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hp))).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hθ_mem : unit3 p.1 ∈ SphereS2 := mem_sphere_zero_iff_norm.mpr (by
        have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp.1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
      let θ : SphereS2 := ⟨unit3 p.1, hθ_mem⟩
      have hθ_notU : θ ∉ U_patch := fun h => hpU ⟨hp, hθ_mem, h⟩
      by_cases hcl : θ ∈ closure U_patch
      · have hfr : θ ∈ frontier U_patch := ⟨hcl, hU_open.interior_eq.symm ▸ hθ_notU⟩
        have hnotK : baseExt p ∉ φ '' K_supp := by
          rw [hbase_eq_framing p hp.1]
          exact hg_frontier θ hfr _
        have hnhd : annularSphereDomain ∩ baseExt ⁻¹' (φ '' K_supp)ᶜ ∈ 𝓝 p :=
          Filter.inter_mem (isOpen_annularSphereDomain.mem_nhds hp)
            ((hbase_sm.continuousOn.continuousAt (isOpen_annularSphereDomain.mem_nhds hp)).preimage_mem_nhds
              (hKImg_closed.isOpen_compl.mem_nhds hnotK))
        have hev : ext' =ᶠ[𝓝 p] baseExt := by
          filter_upwards [hnhd] with q ⟨hq_dom, hq_notK⟩
          unfold ext'
          split_ifs with hqU
          · rcases hqU with ⟨_, _, hqPatch⟩
            have hqV : baseExt q ∈ φ '' V_dom := by
              rw [hbase_eq_framing q hq_dom.1]; exact hg_in_V _ hqPatch _
            exact hΦ_fix (baseExt q) hqV hq_notK
          · rfl
        exact ((hbase_sm.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hp)).congr_of_eventuallyEq hev).contMDiffWithinAt
      · let proj : ({x : Euc 3 | x ≠ 0} ×ˢ (Set.univ : Set (Euc 2))) → SphereS2 := fun q =>
          ⟨unit3 q.1.1, mem_sphere_zero_iff_norm.mpr (by
            have hpos : 0 < ‖q.1.1‖ := norm_pos_iff.mpr q.2.1
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])⟩
        have hproj_cont : Continuous proj :=
          ((continuousOn_iff_continuous_domRestrict.mp (hunit3_sm.continuousOn.comp continuousOn_fst fun _ hq => (by exact hq.1)))).subtype_mk _
        have hO_open : IsOpen (Subtype.val '' (proj ⁻¹' (closure U_patch)ᶜ)) :=
          isOpen_annularSphereDomain.isOpenMap_subtype_val _ (isClosed_closure.isOpen_compl.preimage hproj_cont)
        have hp_O : p ∈ Subtype.val '' (proj ⁻¹' (closure U_patch)ᶜ) := ⟨⟨p, hp⟩, hcl, rfl⟩
        have hev : ext' =ᶠ[𝓝 p] baseExt := by
          filter_upwards [hO_open.mem_nhds hp_O] with q hq
          rcases hq with ⟨⟨q', hq'⟩, hq_notcl, rfl⟩
          have hq_notU : q' ∉ U_cone := fun ⟨_, _, hU⟩ => hq_notcl (subset_closure hU)
          simp only [ext', hq_notU, ↓reduceIte]
        exact ((hbase_sm.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hp)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hext'_cont : Continuous (fun q : SphereS2 × ClosedD2 => ext' (q.1.1, q.2.1)) :=
    hext'_sm.continuousOn.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun q => mem_annularSphereDomain_of_sphere q.1 q.2)
  have hΦ_inj : Set.InjOn Φ_M (φ '' V_dom) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    have hx₁ : Ψ (invφ m₁) ∈ V_dom := hΨ_maps (hinvφ_mem hm₁)
    have hx₂ : Ψ (invφ m₂) ∈ V_dom := hΨ_maps (hinvφ_mem hm₂)
    have hΨ_eq : Ψ (invφ m₁) = Ψ (invφ m₂) :=
      congrArg Subtype.val (hφ_oe.injective (show φ_val ⟨Ψ (invφ m₁), hx₁⟩ = φ_val ⟨Ψ (invφ m₂), hx₂⟩ from hEq))
    have hinv_eq : invφ m₁ = invφ m₂ := Ψ.injective hΨ_eq
    rw [← hφ_invφ hm₁, ← hφ_invφ hm₂, hinv_eq]
  let capPair : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
    (q.1, ⟨smoothCap2D q.2.1, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one q.2.1).le⟩)
  have hcapPair_cont : Continuous capPair :=
    continuous_fst.prodMk ((contDiff_smoothCap2D.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hcapPair_inj : Function.Injective capPair := by
    rintro ⟨θ₁, v₁⟩ ⟨θ₂, v₂⟩ hEq
    have hθ : θ₁ = θ₂ := congrArg Prod.fst hEq
    have hv : smoothCap2D v₁.1 = smoothCap2D v₂.1 := congrArg (fun p => p.2.1) hEq
    exact Prod.ext hθ (Subtype.ext (smoothCap2D_injective hv))
  have hbase_on_prod : ∀ q : SphereS2 × ClosedD2, baseExt (q.1.1, q.2.1) = g.framing (capPair q) := fun q => by
    have hnorm1 : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
    have hunit : unit3 q.1.1 = q.1.1 := by simp only [unit3, hnorm1, inv_one, one_smul]
    change g.extMap (unit3 q.1.1, smoothCap2D q.2.1) = g.framing (capPair q)
    rw [hunit]
    exact g.extMap_eq q.1 (capPair q).2
  have hcone_iff : ∀ q : SphereS2 × ClosedD2, (q.1.1, q.2.1) ∈ U_cone ↔ q.1 ∈ U_patch := fun q => by
    have hnorm1 : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
    have hunit : unit3 q.1.1 = q.1.1 := by simp only [unit3, hnorm1, inv_one, one_smul]
    constructor
    · rintro ⟨_, hS, hU⟩
      have hEq : (⟨unit3 q.1.1, hS⟩ : SphereS2) = q.1 := Subtype.ext hunit
      exact hEq ▸ hU
    · intro hU
      refine ⟨mem_annularSphereDomain_of_sphere q.1 q.2, hunit.symm ▸ q.1.2, ?_⟩
      have hEq : (⟨unit3 q.1.1, hunit.symm ▸ q.1.2⟩ : SphereS2) = q.1 := Subtype.ext hunit
      exact hEq.symm ▸ hU
  have hloc_inj : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : SphereS2 × ClosedD2 => ext' (q.1.1, q.2.1)) U := by
    intro p
    obtain ⟨W, hW_nhds, hW_inj⟩ := g.locally_injective (capPair p)
    let W₀ : Set (SphereS2 × ClosedD2) := capPair ⁻¹' W
    have hW₀_nhds : W₀ ∈ 𝓝 p := hcapPair_cont.continuousAt.preimage_mem_nhds hW_nhds
    have hW₀_inj : Set.InjOn (fun q => g.framing (capPair q)) W₀ := fun q₁ hq₁ q₂ hq₂ hEq =>
      hcapPair_inj (hW_inj hq₁ hq₂ hEq)
    by_cases hpU : p.1 ∈ U_patch
    · refine ⟨W₀ ∩ (U_patch ×ˢ Set.univ),
        Filter.inter_mem hW₀_nhds ((hU_open.prod isOpen_univ).mem_nhds ⟨hpU, trivial⟩), ?_⟩
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1 : ext' (q₁.1.1, q₁.2.1) = Φ_M (g.framing (capPair q₁)) := by
        simp only [ext', (hcone_iff q₁).mpr hq₁.2.1, ↓reduceIte, hbase_on_prod]
      have h2 : ext' (q₂.1.1, q₂.2.1) = Φ_M (g.framing (capPair q₂)) := by
        simp only [ext', (hcone_iff q₂).mpr hq₂.2.1, ↓reduceIte, hbase_on_prod]
      dsimp only at hEq
      rw [h1, h2] at hEq
      exact hW₀_inj hq₁.1 hq₂.1
        (hΦ_inj (hg_in_V q₁.1 hq₁.2.1 (capPair q₁).2) (hg_in_V q₂.1 hq₂.2.1 (capPair q₂).2) hEq)
    · by_cases hcl : p.1 ∈ closure U_patch
      · have hfr : p.1 ∈ frontier U_patch := ⟨hcl, hU_open.interior_eq.symm ▸ hpU⟩
        have hnotK : g.framing (capPair p) ∉ φ '' K_supp := hg_frontier p.1 hfr (capPair p).2
        let V_K : Set (SphereS2 × ClosedD2) := (fun q => g.framing (capPair q)) ⁻¹' (φ '' K_supp)ᶜ
        have hVK_nhds : V_K ∈ 𝓝 p :=
          (g.framing.continuous.comp hcapPair_cont).continuousAt.preimage_mem_nhds
            (hKImg_closed.isOpen_compl.mem_nhds hnotK)
        refine ⟨W₀ ∩ V_K, Filter.inter_mem hW₀_nhds hVK_nhds, ?_⟩
        intro q₁ hq₁ q₂ hq₂ hEq
        have heq_of : ∀ q ∈ V_K, ext' (q.1.1, q.2.1) = g.framing (capPair q) := fun q hq => by
          by_cases hqU : q.1 ∈ U_patch
          · simp only [ext', (hcone_iff q).mpr hqU, ↓reduceIte, hbase_on_prod]
            exact hΦ_fix _ (hg_in_V q.1 hqU (capPair q).2) hq
          · simp only [ext', show (q.1.1, q.2.1) ∉ U_cone from fun h => hqU ((hcone_iff q).mp h),
              ↓reduceIte, hbase_on_prod]
        dsimp only at hEq
        rw [heq_of q₁ hq₁.2, heq_of q₂ hq₂.2] at hEq
        exact hW₀_inj hq₁.1 hq₂.1 hEq
      · refine ⟨W₀ ∩ ((closure U_patch)ᶜ ×ˢ Set.univ),
          Filter.inter_mem hW₀_nhds ((isClosed_closure.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hcl, trivial⟩), ?_⟩
        intro q₁ hq₁ q₂ hq₂ hEq
        have h1 : ext' (q₁.1.1, q₁.2.1) = g.framing (capPair q₁) := by
          simp only [ext', show (q₁.1.1, q₁.2.1) ∉ U_cone from fun h => hq₁.2.1 (subset_closure ((hcone_iff q₁).mp h)),
            ↓reduceIte, hbase_on_prod]
        have h2 : ext' (q₂.1.1, q₂.2.1) = g.framing (capPair q₂) := by
          simp only [ext', show (q₂.1.1, q₂.2.1) ∉ U_cone from fun h => hq₂.2.1 (subset_closure ((hcone_iff q₂).mp h)),
            ↓reduceIte, hbase_on_prod]
        dsimp only at hEq
        rw [h1, h2] at hEq
        exact hW₀_inj hq₁.1 hq₂.1 hEq
  exact
    { framing := ⟨fun q => ext' (q.1.1, q.2.1), hext'_cont⟩
      locally_injective := hloc_inj
      disjoint_K := Set.disjoint_empty _
      extMap := ext'
      contMDiffOn_extMap := hext'_sm
      extMap_eq := fun _ _ => rfl }

lemma AnnularCInfFramedSphere.applyLocalChartDiffeo_apply_outside
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅)
    {V_dom K_supp : Set Euc4} (hV_open : IsOpen V_dom)
    (hK_compact : IsCompact K_supp) (hK_sub : K_supp ⊆ V_dom)
    (φ : Euc4 → M)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ V_dom)
    (hφ_oe : Topology.IsOpenEmbedding (fun x : V_dom => φ x.1))
    (hφ_bij : ∀ x ∈ V_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    (Ψ : Euc4 ≃ₜ Euc4)
    (hΨ_sm : ContDiff ℝ ∞ Ψ) (hΨ_symm_sm : ContDiff ℝ ∞ Ψ.symm)
    (hΨ_maps : Set.MapsTo Ψ V_dom V_dom)
    (hΨ_fix : ∀ x ∈ V_dom, x ∉ K_supp → Ψ x = x)
    {U_patch : Set SphereS2} (hU_open : IsOpen U_patch)
    (hg_in_V : ∀ θ ∈ U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∈ φ '' V_dom)
    (hg_frontier : ∀ θ ∈ frontier U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∉ φ '' K_supp)
    {θ : SphereS2} (hnotU : θ ∉ U_patch) :
    (g.applyLocalChartDiffeo hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij Ψ hΨ_sm hΨ_symm_sm
      hΨ_maps hΨ_fix hU_open hg_in_V hg_frontier).core θ = g.core θ := by
  classical
  have hnorm1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hunit : ‖θ.1‖⁻¹ • θ.1 = θ.1 := by rw [hnorm1, inv_one, one_smul]
  have hnotCone : (θ.1, (0 : Euc 2)) ∉
      {p ∈ annularSphereDomain | ∃ h : ‖p.1‖⁻¹ • p.1 ∈ SphereS2, (⟨‖p.1‖⁻¹ • p.1, h⟩ : SphereS2) ∈ U_patch} := by
    rintro ⟨_, hS, hU⟩
    have hEq : (⟨‖θ.1‖⁻¹ • θ.1, hS⟩ : SphereS2) = θ := Subtype.ext hunit
    exact hnotU (hEq ▸ hU)
  change (if _ then _ else g.extMap (‖θ.1‖⁻¹ • θ.1, smoothCap2D 0)) = g.core θ
  rw [ite_eq_right hnotCone, hunit]
  have h0 : smoothCap2D (0 : Euc 2) = 0 := by simp [smoothCap2D]
  rw [h0]
  exact g.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩

lemma AnnularCInfFramedSphere.applyLocalChartDiffeo_apply_inside
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅)
    {V_dom K_supp : Set Euc4} (hV_open : IsOpen V_dom)
    (hK_compact : IsCompact K_supp) (hK_sub : K_supp ⊆ V_dom)
    (φ : Euc4 → M)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ V_dom)
    (hφ_oe : Topology.IsOpenEmbedding (fun x : V_dom => φ x.1))
    (hφ_bij : ∀ x ∈ V_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    (Ψ : Euc4 ≃ₜ Euc4)
    (hΨ_sm : ContDiff ℝ ∞ Ψ) (hΨ_symm_sm : ContDiff ℝ ∞ Ψ.symm)
    (hΨ_maps : Set.MapsTo Ψ V_dom V_dom)
    (hΨ_fix : ∀ x ∈ V_dom, x ∉ K_supp → Ψ x = x)
    {U_patch : Set SphereS2} (hU_open : IsOpen U_patch)
    (hg_in_V : ∀ θ ∈ U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∈ φ '' V_dom)
    (hg_frontier : ∀ θ ∈ frontier U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∉ φ '' K_supp)
    {θ : SphereS2} (hU : θ ∈ U_patch) {x : Euc4} (hxV : x ∈ V_dom) (hxEq : φ x = g.core θ) :
    (g.applyLocalChartDiffeo hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij Ψ hΨ_sm hΨ_symm_sm
      hΨ_maps hΨ_fix hU_open hg_in_V hg_frontier).core θ = φ (Ψ x) := by
  classical
  have hnorm1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hunit : ‖θ.1‖⁻¹ • θ.1 = θ.1 := by rw [hnorm1, inv_one, one_smul]
  have hCone : (θ.1, (0 : Euc 2)) ∈
      {p ∈ annularSphereDomain | ∃ h : ‖p.1‖⁻¹ • p.1 ∈ SphereS2, (⟨‖p.1‖⁻¹ • p.1, h⟩ : SphereS2) ∈ U_patch} := by
    refine ⟨mem_annularSphereDomain_of_sphere θ 0, hunit.symm ▸ θ.2, ?_⟩
    have hEq : (⟨‖θ.1‖⁻¹ • θ.1, hunit.symm ▸ θ.2⟩ : SphereS2) = θ := Subtype.ext hunit
    exact hEq.symm ▸ hU
  have h0 : smoothCap2D (0 : Euc 2) = 0 := by simp [smoothCap2D]
  have hg0 : g.extMap (‖θ.1‖⁻¹ • θ.1, smoothCap2D 0) = φ x := by
    rw [hunit, h0]
    exact (g.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩).trans hxEq.symm
  unfold AnnularCInfFramedSphere.applyLocalChartDiffeo FramedImmersedSphere.core
  change (if _ then _ else _) = φ (Ψ x)
  rw [ite_eq_left hCone]
  dsimp only
  rw [hg0]
  have hm : φ x ∈ Set.range (fun y : V_dom => φ y.1) := ⟨⟨x, hxV⟩, rfl⟩
  rw [dite_eq_left hm]
  have hinv : (hφ_oe.toHomeomorph.symm ⟨φ x, hm⟩) = ⟨x, hxV⟩ := by
    apply hφ_oe.toHomeomorph.injective
    rw [hφ_oe.toHomeomorph.apply_symm_apply]; rfl
  rw [hinv]

lemma AnnularCInfFramedSphere.applyLocalChartDiffeo_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅)
    {V_dom K_supp : Set Euc4} (hV_open : IsOpen V_dom)
    (hK_compact : IsCompact K_supp) (hK_sub : K_supp ⊆ V_dom)
    (φ : Euc4 → M)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ V_dom)
    (hφ_oe : Topology.IsOpenEmbedding (fun x : V_dom => φ x.1))
    (hφ_bij : ∀ x ∈ V_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    (Ψ : Euc4 ≃ₜ Euc4)
    (hΨ_sm : ContDiff ℝ ∞ Ψ) (hΨ_symm_sm : ContDiff ℝ ∞ Ψ.symm)
    (hΨ_maps : Set.MapsTo Ψ V_dom V_dom)
    (hΨ_fix : ∀ x ∈ V_dom, x ∉ K_supp → Ψ x = x)
    {U_patch : Set SphereS2} (hU_open : IsOpen U_patch)
    (hg_in_V : ∀ θ ∈ U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∈ φ '' V_dom)
    (hg_frontier : ∀ θ ∈ frontier U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∉ φ '' K_supp) :
    Set.range (g.applyLocalChartDiffeo hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij Ψ hΨ_sm hΨ_symm_sm
      hΨ_maps hΨ_fix hU_open hg_in_V hg_frontier).framing ⊆
      Set.range g.framing ∪ φ '' V_dom := by
  classical
  rintro _ ⟨⟨θ, v⟩, rfl⟩
  have hnorm1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hunit : ‖θ.1‖⁻¹ • θ.1 = θ.1 := by rw [hnorm1, inv_one, one_smul]
  unfold AnnularCInfFramedSphere.applyLocalChartDiffeo
  change (if _ then _ else _) ∈ _
  split_ifs with hC
  · right
    have hU : θ ∈ U_patch := by
      rcases hC with ⟨_, hS, hU⟩
      have hEq : (⟨‖θ.1‖⁻¹ • θ.1, hS⟩ : SphereS2) = θ := Subtype.ext hunit
      exact hEq ▸ hU
    have hg_mem : g.extMap (‖θ.1‖⁻¹ • θ.1, smoothCap2D v.1) ∈ Set.range (fun y : V_dom => φ y.1) := by
      rw [hunit]
      have hcap : g.extMap (θ.1, smoothCap2D v.1) =
          g.framing (θ, ⟨smoothCap2D v.1, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one v.1).le⟩) :=
        g.extMap_eq θ ⟨smoothCap2D v.1, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one v.1).le⟩
      rw [hcap]
      rcases hg_in_V θ hU _ with ⟨x, hxV, hxEq⟩
      exact ⟨⟨x, hxV⟩, hxEq⟩
    dsimp only; rw [dite_eq_left hg_mem]
    exact ⟨Ψ (hφ_oe.toHomeomorph.symm ⟨_, hg_mem⟩).1, hΨ_maps (hφ_oe.toHomeomorph.symm ⟨_, hg_mem⟩).2, rfl⟩
  · left
    dsimp only
    rw [hunit]
    exact ⟨(θ, ⟨smoothCap2D v.1, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one v.1).le⟩),
      (g.extMap_eq θ ⟨smoothCap2D v.1, mem_closedBall_zero_iff.mpr (norm_smoothCap2D_lt_one v.1).le⟩).symm⟩

/-- **Framed Immersed Whitney Move on `AnnularCInfFramedSphere` (`immersedWhitneyMoveAnnularSphere_4d`)**:
Executes `whitneyVerticalShift4D δ ε` along a smooth framed Whitney disc chart `φ` on an open patch
`U_patch ⊆ SphereS2`, eliminating ALL intersections of `g.core` with the obstructing sheet
`φ '' Set.range parabSheetF` inside `U_patch`, leaving `g.core` identically fixed outside `U_patch`,
and keeping the entire moved framing inside `Set.range g.framing ∪ φ '' V_dom`! -/
theorem immersedWhitneyMoveAnnularSphere_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {V_dom K_supp : Set Euc4} (hV_open : IsOpen V_dom)
    (hK_compact : IsCompact K_supp) (hK_sub : K_supp ⊆ V_dom)
    (hV_maps : Set.MapsTo (whitneyVerticalShift4D δ ε) V_dom V_dom)
    (hK_covers : ∀ x ∈ V_dom, |x 0| < ε → x 1 ^ 2 < 1 + δ → x ∈ K_supp)
    (φ : Euc4 → M)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ V_dom)
    (hφ_oe : Topology.IsOpenEmbedding (fun x : V_dom => φ x.1))
    (hφ_bij : ∀ x ∈ V_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    {U_patch : Set SphereS2} (hU_open : IsOpen U_patch)
    (hg_in_V : ∀ θ ∈ U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∈ φ '' V_dom)
    (hg_parab : ∀ θ ∈ U_patch, ∃ x ∈ V_dom, x 2 = 1 - x 1 ^ 2 ∧ x 3 = 0 ∧ φ x = g.core θ)
    (hg_frontier : ∀ θ ∈ frontier U_patch, ∀ v : ClosedD2, g.framing (θ, v) ∉ φ '' K_supp) :
    ∃ g' : AnnularCInfFramedSphere M ∅,
      (∀ θ ∉ U_patch, g'.core θ = g.core θ) ∧
      (∀ θ ∈ U_patch, g'.core θ ∉ φ '' (V_dom ∩ Set.range parabSheetF)) ∧
      Set.range g'.framing ⊆ Set.range g.framing ∪ φ '' V_dom := by
  have hΨ_fix : ∀ x ∈ V_dom, x ∉ K_supp → whitneyVerticalShift4D δ ε x = x := fun x hxV hxnotK => by
    apply whitneyVerticalShift4D_outside hδ hε
    by_contra h
    push Not at h
    exact hxnotK (hK_covers x hxV h.1 h.2)
  let g' := g.applyLocalChartDiffeo hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij
    (whitneyVerticalShift4D δ ε) (whitneyVerticalShift4D_contDiff δ ε)
    (whitneyVerticalShift4D_symm_contDiff δ ε) hV_maps hΨ_fix hU_open hg_in_V hg_frontier
  refine ⟨g',
    fun θ hnotU => g.applyLocalChartDiffeo_apply_outside hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij
      _ _ _ hV_maps hΨ_fix hU_open hg_in_V hg_frontier hnotU,
    fun θ hU hmem => ?_,
    g.applyLocalChartDiffeo_range_subset hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij
      _ _ _ hV_maps hΨ_fix hU_open hg_in_V hg_frontier⟩
  rcases hg_parab θ hU with ⟨x, hxV, hx2, hx3, hxEq⟩
  have hg'_eq := g.applyLocalChartDiffeo_apply_inside hV_open hK_compact hK_sub φ hφ_sm hφ_oe hφ_bij
    (whitneyVerticalShift4D δ ε) (whitneyVerticalShift4D_contDiff δ ε)
    (whitneyVerticalShift4D_symm_contDiff δ ε) hV_maps hΨ_fix hU_open hg_in_V hg_frontier hU hxV hxEq
  rcases hmem with ⟨y, ⟨hyV, hyF⟩, hyEq⟩
  have hEq_phi : φ y = φ (whitneyVerticalShift4D δ ε x) := hyEq.trans hg'_eq
  have hy_eq : y = whitneyVerticalShift4D δ ε x :=
    congrArg Subtype.val (hφ_oe.injective (show (fun z : V_dom => φ z.1) ⟨y, hyV⟩ =
      (fun z : V_dom => φ z.1) ⟨whitneyVerticalShift4D δ ε x, hV_maps hxV⟩ from hEq_phi))
  exact whitneyVerticalShift4D_disjoint_parabSheetF hδ hε hx2 hx3 (hy_eq ▸ hyF)

end Part4ImmersedWhitneyMove

/-! ## Part 5 — Automatic `SmoothTransverseChart`, `meridian`, & `AnnularSphereCollarDualSystem` Assembly -/

section Part5AutoDualSystemAssembly

private lemma contDiff_sphereReflectTo_local (x₀ : SphereS2) :
    ContDiff ℝ ∞ (sphereReflectTo x₀) := by
  unfold sphereReflectTo
  split_ifs
  · exact contDiff_id
  · exact contDiff_id.sub ((((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).div_const _)).smul contDiff_const)

private lemma sphereReflectTo_hemispherePlus_contDiff (x₀ : SphereS2) :
    ContDiff ℝ ∞ (fun u : Euc 2 => sphereReflectTo x₀ (sphereS2HemispherePlus u)) :=
  (contDiff_sphereReflectTo_local x₀).comp contDiff_sphereS2HemispherePlus

private lemma sphereReflectTo_hemispherePlus_zero (x₀ : SphereS2) :
    sphereReflectTo x₀ (sphereS2HemispherePlus 0) = x₀.1 := by
  have h0 : sphereS2HemispherePlus 0 = Core.northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, Core.northPoleS2]
  rw [h0, sphereReflectTo_northPole]

private lemma sphereReflectTo_hemispherePlus_injective (x₀ : SphereS2) :
    Function.Injective (fun u : Euc 2 => sphereReflectTo x₀ (sphereS2HemispherePlus u)) := by
  intro u₁ u₂ hEq
  have h1 : sphereS2HemispherePlus u₁ = sphereS2HemispherePlus u₂ := by
    have := congrArg (sphereReflectTo x₀) hEq
    rwa [sphereReflectTo_involutive, sphereReflectTo_involutive] at this
  exact sphereS2HemispherePlus_injective h1

/-- **Automatic `SmoothTransverseChart` + `chart_excl` + Exact `meridian` Builder
(`exists_transverseChart_and_meridian_4d`)**:
Given ANY two smooth annular framed 2-spheres `sph` (embedded!) and `dual` (immersed!) intersecting
transversely at `sph.core s_dual = dual.core pole ∉ ObsOther` (for closed `ObsOther`), automatically
constructs:
1. `T : SmoothTransverseChart r δ_tiny ∅ (Set.range sph.core) (Set.range dual.core) (sph.core s_dual)`,
2. `chart_excl`: `(Set.range sph.core ∪ ObsOther) ∩ T.chart.scaledEmbed '' closedBall 0 1 ⊆ T.chart.scaledEmbed '' (PlaneA ∩ closedBall 0 1)`,
3. `latR > 0`, `merCenter = 0`, `merRad = 1 / 2` with `‖0‖ ^ 2 + (1 / 2) ^ 2 ≤ 1`, AND
4. **`meridian`**: `∀ z : BoundaryS1, dual.core (puncturedSphereCap pole hlatR (boundaryS1ToD2 z)) = T.chart.scaledEmbed (euc2ProdToEuc4 (0, (1 / 2) • z.1))`! -/
theorem exists_transverseChart_and_meridian_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ_tiny : ControlRadius)
    (sph dual : AnnularCInfFramedSphere M ∅)
    (hsph_inj : Function.Injective sph.core)
    (s_dual pole : SphereS2)
    (hEq : sph.core s_dual = dual.core pole)
    {ObsOther : Set M} (hObs_closed : IsClosed ObsOther)
    (hp_avoid : sph.core s_dual ∉ ObsOther)
    (htrans : IsManifoldTransverseAt 4
      (fun u : Euc 2 => sph.extMap (sphereReflectTo s_dual (sphereS2HemispherePlus u), 0))
      (fun v : Euc 2 => dual.extMap (sphereReflectTo pole (sphereS2HemispherePlus v), 0))
      0 0) :
    ∃ (T : SmoothTransverseChart r δ_tiny ∅ (Set.range sph.core) (Set.range dual.core) (sph.core s_dual))
      (latR : ℝ) (hlatR : 0 < latR),
      ((Set.range sph.core ∪ ObsOther) ∩ T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
        T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1)) ∧
      (∀ z : BoundaryS1,
        dual.core (puncturedSphereCap pole hlatR (boundaryS1ToD2 z)) =
          T.chart.scaledEmbed (euc2ProdToEuc4 (0, (1 / 2 : ℝ) • (z : Euc 2)))) := by
  let g₁ : Euc 2 → M := fun u => sph.extMap (sphereReflectTo s_dual (sphereS2HemispherePlus u), 0)
  let g₂ : Euc 2 → M := fun v => dual.extMap (sphereReflectTo pole (sphereS2HemispherePlus v), 0)
  have hg₁_eq : ∀ u : Euc 2, g₁ u = sph.core ⟨sphereReflectTo s_dual (sphereS2HemispherePlus u),
      sphereReflectTo_mem_sphere s_dual (sphereS2HemispherePlus_mem_sphere u)⟩ := fun u =>
    sph.extMap_eq
      ⟨sphereReflectTo s_dual (sphereS2HemispherePlus u),
        sphereReflectTo_mem_sphere s_dual (sphereS2HemispherePlus_mem_sphere u)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hg₂_eq : ∀ v : Euc 2, g₂ v = dual.core ⟨sphereReflectTo pole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere pole (sphereS2HemispherePlus_mem_sphere v)⟩ := fun v =>
    dual.extMap_eq
      ⟨sphereReflectTo pole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere pole (sphereS2HemispherePlus_mem_sphere v)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hg₁_0 : g₁ 0 = sph.core s_dual := by
    rw [hg₁_eq 0]; congr 1; exact Subtype.ext (sphereReflectTo_hemispherePlus_zero s_dual)
  have hg₂_0 : g₂ 0 = dual.core pole := by
    rw [hg₂_eq 0]; congr 1; exact Subtype.ext (sphereReflectTo_hemispherePlus_zero pole)
  have hg₁_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁ :=
    sph.contMDiffOn_extMap.comp_contMDiff
      ((sphereReflectTo_hemispherePlus_contDiff s_dual).prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere s_dual (sphereS2HemispherePlus_mem_sphere u)⟩ 0
  have hg₂_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂ :=
    dual.contMDiffOn_extMap.comp_contMDiff
      ((sphereReflectTo_hemispherePlus_contDiff pole).prodMk contDiff_const).contMDiff fun v =>
        mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere pole (sphereS2HemispherePlus_mem_sphere v)⟩ 0
  let p : M := sph.core s_dual
  let e₀ := chartAt Euc4 p
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ e₀.source := mem_chart_source Euc4 p
  have htr_e₀ : IsTransverseAt (e₀ ∘ g₁) (e₀ ∘ g₂) 0 0 :=
    (isManifoldTransverseAt_iff_chart hg₁_sm.contMDiffAt hg₂_sm.contMDiffAt he₀
      (hg₁_0.symm ▸ hp_src) ((hg₂_0.trans hEq.symm).symm ▸ hp_src)).mp htrans
  let V₁ : Set (Euc 2) := g₁ ⁻¹' e₀.source
  let V₂ : Set (Euc 2) := g₂ ⁻¹' e₀.source
  have hV₁_open : IsOpen V₁ := e₀.open_source.preimage hg₁_sm.continuous
  have hV₂_open : IsOpen V₂ := e₀.open_source.preimage hg₂_sm.continuous
  have h0V₁ : (0 : Euc 2) ∈ V₁ := by show g₁ 0 ∈ e₀.source; rw [hg₁_0]; exact hp_src
  have h0V₂ : (0 : Euc 2) ∈ V₂ := by show g₂ 0 ∈ e₀.source; rw [hg₂_0, ← hEq]; exact hp_src
  have he₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ e₀.source := contMDiffOn_of_mem_maximalAtlas he₀
  have h1_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₁) V₁ :=
    contMDiffOn_iff_contDiffOn.mp (he₀_cd.comp hg₁_sm.contMDiffOn (fun _ h => h))
  have h2_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₂) V₂ :=
    contMDiffOn_iff_contDiffOn.mp (he₀_cd.comp hg₂_sm.contMDiffOn (fun _ h => h))
  -- Open control + ObsOther-avoiding neighborhood `W_M` of `p`
  have hη_pos : 0 < δ_tiny (r p) / 3 := by linarith [δ_tiny.pos (r p)]
  let W_ctrl : Set M := {x : M | dist (r x) (r p) < δ_tiny (r p) / 3 ∧ 2 / 3 * δ_tiny (r p) < δ_tiny (r x)}
  have hW_ctrl_open : IsOpen W_ctrl :=
    (isOpen_lt (hr.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (δ_tiny.continuous_toFun.comp hr))
  have hp_ctrl : p ∈ W_ctrl := ⟨by simpa [dist_self] using hη_pos, by linarith [δ_tiny.pos (r p)]⟩
  let W_M : Set M := e₀.source ∩ ObsOtherᶜ ∩ W_ctrl
  have hW_M_open : IsOpen W_M := (e₀.open_source.inter hObs_closed.isOpen_compl).inter hW_ctrl_open
  have hp_WM : p ∈ W_M := ⟨⟨hp_src, hp_avoid⟩, hp_ctrl⟩
  let W_euc : Set Euc4 := e₀.target ∩ e₀.symm ⁻¹' W_M
  have hW_euc_open : IsOpen W_euc := e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hW_M_open
  have hp_Weuc : (e₀ ∘ g₁) 0 ∈ W_euc :=
    ⟨e₀.map_source (hg₁_0.symm ▸ hp_src), by
      change e₀.symm (e₀ (g₁ 0)) ∈ W_M; rw [hg₁_0, e₀.left_inv hp_src]; exact hp_WM⟩
  obtain ⟨ph, R, hR_pos, hph_cd, hph_symm_cd, hR_src, hph0, hR_W, hPlaneA, hPlaneB⟩ :=
    exists_euc4_smooth_transverse_straightening hV₁_open hV₂_open h1_cd h2_cd
      h0V₁ h0V₂ (congrArg e₀ (hg₁_0.trans (hEq.trans hg₂_0.symm))) htr_e₀ hW_euc_open hp_Weuc
  -- Choose `scale > 0` small enough that:
  -- (a) `4 * scale < R`, and
  -- (b) `e_new.symm '' closedBall 0 scale` misses `sph.core '' (S² \ {g₁-cap of radius R/2})`!
  let e_new : OpenPartialHomeomorph M Euc4 := e₀.trans ph.symm
  have he_new_max : e_new ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := by
    refine e_new.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact hph_symm_cd.contMDiffOn.comp (he₀_cd.mono Set.inter_subset_left) (fun _ hx => hx.2)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he₀).comp (hph_cd.contMDiffOn.mono Set.inter_subset_left) (fun _ hz => hz.2)
  have hcb_tgt : Metric.closedBall (0 : Euc4) R ⊆ e_new.target := fun z hz =>
    ⟨hR_src hz, (hR_W ⟨z, hz, rfl⟩).1⟩
  have he_new_symm_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) R, e_new.symm z = e₀.symm (ph z) := fun _ _ => rfl
  -- Open cap on `SphereS2` of radius `R / 2` around `s_dual`: its complement in `SphereS2` is compact!
  let capOpen : Set SphereS2 :=
    (fun u : Euc 2 => (⟨sphereReflectTo s_dual (sphereS2HemispherePlus u),
      sphereReflectTo_mem_sphere s_dual (sphereS2HemispherePlus_mem_sphere u)⟩ : SphereS2)) '' Metric.ball (0 : Euc 2) (R / 2)
  have hcapOpen_open : IsOpen capOpen := by
    -- Image of `ball 0 (R/2)` under `sphereReflectTo s_dual ∘ sphereS2HemispherePlus` is `{w ∈ S² | ⟪w, s_dual⟫ > c}`!
    let c : ℝ := ((R / 2) ^ 2 - 1) / ((R / 2) ^ 2 + 1)
    have hEq_cap : capOpen = {w : SphereS2 | inner ℝ w.1 s_dual.1 > (1 - (R / 2) ^ 2) / (1 + (R / 2) ^ 2)} := by
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩
        have hu_lt : ‖u‖ ^ 2 < (R / 2) ^ 2 := by
          have := mem_ball_zero_iff.mp hu
          nlinarith [norm_nonneg u, hR_pos]
        have hin : inner ℝ (sphereReflectTo s_dual (sphereS2HemispherePlus u)) s_dual.1 =
            (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2) := by
          rw [← sphereReflectTo_northPole s_dual, sphereReflectTo_inner]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp only [Core.northPoleS2, sphereS2HemispherePlus, stereoDenom, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_trivial, mul_zero, zero_add, mul_one]
          ring
        change inner ℝ _ _ > _
        rw [hin, gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · intro hw
        change (1 - (R / 2) ^ 2) / (1 + (R / 2) ^ 2) < inner ℝ w.1 s_dual.1 at hw
        let q : Euc 3 := sphereReflectTo s_dual w.1
        have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereReflectTo_mem_sphere s_dual w.2)
        have hq2 : q 2 = inner ℝ w.1 s_dual.1 := by
          have h1 : inner ℝ q Core.northPoleS2.1 = inner ℝ w.1 s_dual.1 := by
            dsimp only [q]
            conv_lhs => rw [← sphereReflectTo_involutive s_dual Core.northPoleS2.1]
            rw [sphereReflectTo_inner, sphereReflectTo_northPole]
          rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [Core.northPoleS2]
        have hq2_gt : -1 < q 2 := by
          have hlb : -1 < (1 - (R / 2) ^ 2) / (1 + (R / 2) ^ 2) := by
            rw [lt_div_iff₀ (by positivity)]; nlinarith
          linarith
        let u : Euc 2 := WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
        have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) hq_norm
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have hu_sq : ‖u‖ ^ 2 = (1 - q 2) / (1 + q 2) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          have hd : 1 + q 2 ≠ 0 := by linarith
          field_simp [hd]; nlinarith [hq_sq]
        have hu_mem : u ∈ Metric.ball (0 : Euc 2) (R / 2) := by
          rw [mem_ball_zero_iff]
          have hlt_sq : ‖u‖ ^ 2 < (R / 2) ^ 2 := by
            rw [hu_sq, div_lt_iff₀ (by linarith)]
            rw [div_lt_iff₀ (by positivity)] at hw
            nlinarith [hq2]
          nlinarith [norm_nonneg u, hR_pos]
        refine ⟨u, hu_mem, Subtype.ext ?_⟩
        have hhp : sphereS2HemispherePlus u = q := by
          have hd : 1 + q 2 ≠ 0 := by linarith
          have hden : stereoDenom u = 2 / (1 + q 2) := by
            unfold stereoDenom
            have h01 : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            rw [show 1 + u 0 ^ 2 + u 1 ^ 2 = 1 + (u 0 ^ 2 + u 1 ^ 2) by ring, h01, hu_sq]
            field_simp [hd]; ring
          ext i; fin_cases i
          · change 2 * u 0 / stereoDenom u = q 0
            rw [hden]; simp only [u, WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hd]
          · change 2 * u 1 / stereoDenom u = q 1
            rw [hden]; simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hd]
          · change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = q 2
            have h01 : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            rw [hden, show 1 - u 0 ^ 2 - u 1 ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) by ring, h01, hu_sq]
            field_simp [hd]; ring
        change sphereReflectTo s_dual (sphereS2HemispherePlus u) = w.1
        rw [hhp]; exact sphereReflectTo_involutive s_dual w.1
    rw [hEq_cap]
    exact isOpen_lt continuous_const ((continuous_subtype_val.inner continuous_const))
  have hcomp_far : IsCompact (sph.core '' capOpenᶜ) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact hcapOpen_open.isClosed_compl.isCompact.image sph.core.continuous
  have hp_not_far : p ∉ sph.core '' capOpenᶜ := by
    rintro ⟨θ, hnotCap, hθEq⟩
    have hθ : θ = s_dual := hsph_inj hθEq
    rw [hθ] at hnotCap
    exact hnotCap ⟨0, mem_ball_self (by positivity), Subtype.ext (sphereReflectTo_hemispherePlus_zero s_dual)⟩
  have hpre_far_open : IsOpen (e_new.symm ⁻¹' (sph.core '' capOpenᶜ)ᶜ ∩ Metric.ball (0 : Euc4) R) := by
    have hcont : ContinuousOn e_new.symm (Metric.ball (0 : Euc4) R) :=
      e_new.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hcb_tgt)
    rw [inter_comm]
    exact hcont.isOpen_inter_preimage isOpen_ball hcomp_far.isClosed.isOpen_compl
  have h0_mem_pre : (0 : Euc4) ∈ e_new.symm ⁻¹' (sph.core '' capOpenᶜ)ᶜ ∩ Metric.ball (0 : Euc4) R := by
    refine ⟨?_, mem_ball_self hR_pos⟩
    change e₀.symm (ph 0) ∉ sph.core '' capOpenᶜ
    rw [hph0]; change e₀.symm (e₀ (g₁ 0)) ∉ _; rw [hg₁_0, e₀.left_inv hp_src]; exact hp_not_far
  obtain ⟨r_far, hr_far_pos, hr_far_sub⟩ := Metric.isOpen_iff.mp hpre_far_open 0 h0_mem_pre
  let sc : ℝ := min (R / 8) (r_far / 2)
  have hsc_pos : 0 < sc := lt_min (by positivity) (by positivity)
  have hsc_4 : 4 * sc < R := by
    have h1 : sc ≤ R / 8 := min_le_left _ _
    linarith
  let C : SmoothChart4D M ∅ :=
    { e := e_new
      e_mem_atlas := he_new_max
      center := 0
      radius := R
      radius_pos := hR_pos
      scale := sc
      scale_pos := hsc_pos
      closedBall_subset_target := hcb_tgt
      disjoint_K := Set.disjoint_empty _ }
  have hsc_le_R : ∀ z ∈ Metric.closedBall (0 : Euc4) 1, sc • z ∈ Metric.closedBall (0 : Euc4) R := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
    nlinarith [hsc_4, hR_pos]
  have hT_small : HasControlDiameter r δ_tiny C.imgBall := by
    rintro x ⟨zx, hzx, rfl⟩ y ⟨zy, hzy, rfl⟩
    have hx_ctrl := (hR_W ⟨zx, hzx, rfl⟩).2.2
    have hy_ctrl := (hR_W ⟨zy, hzy, rfl⟩).2.2
    have h1 : dist (r (e₀.symm (ph zx))) (r p) < δ_tiny (r p) / 3 := hx_ctrl.1
    have h2 : dist (r (e₀.symm (ph zy))) (r p) < δ_tiny (r p) / 3 := hy_ctrl.1
    have h3 : 2 / 3 * δ_tiny (r p) < δ_tiny (r (e_new.symm zx)) := hx_ctrl.2
    calc dist (r (e_new.symm zx)) (r (e_new.symm zy))
        ≤ dist (r (e₀.symm (ph zx))) (r p) + dist (r p) (r (e₀.symm (ph zy))) := dist_triangle _ _ _
      _ = dist (r (e₀.symm (ph zx))) (r p) + dist (r (e₀.symm (ph zy))) (r p) := by rw [dist_comm (r p)]
      _ < δ_tiny (r p) / 3 + δ_tiny (r p) / 3 := add_lt_add h1 h2
      _ < δ_tiny (r (e_new.symm zx)) := by linarith
  have hT_planeA : C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) ⊆ Set.range sph.core := by
    rintro _ ⟨z, ⟨hzA, hz1⟩, rfl⟩
    have hsz_R := hsc_le_R z hz1
    have hsz_A : sc • z ∈ DiffTop.PlaneA := by
      rcases hzA with ⟨h2, h3⟩; exact ⟨by simp [h2], by simp [h3]⟩
    have hPA := hPlaneA (sc • z) hsz_R hsz_A
    change e₀.symm (ph (0 + sc • z)) ∈ Set.range sph.core
    rw [zero_add, hPA.2, zero_add]
    change e₀.symm (e₀ (g₁ _)) ∈ _
    rw [e₀.left_inv (by simpa [V₁, zero_add] using hPA.1), hg₁_eq]
    exact ⟨_, rfl⟩
  have hT_planeB : C.scaledEmbed '' (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 1) ⊆ Set.range dual.core := by
    rintro _ ⟨z, ⟨hzB, hz1⟩, rfl⟩
    have hsz_R := hsc_le_R z hz1
    have hsz_B : sc • z ∈ DiffTop.PlaneB := by
      rcases hzB with ⟨h0, h1⟩; exact ⟨by simp [h0], by simp [h1]⟩
    have hPB := hPlaneB (sc • z) hsz_R hsz_B
    change e₀.symm (ph (0 + sc • z)) ∈ Set.range dual.core
    rw [zero_add, hPB.2, zero_add]
    change e₀.symm (e₀ (g₂ _)) ∈ _
    rw [e₀.left_inv (by simpa [V₂, zero_add] using hPB.1), hg₂_eq]
    exact ⟨_, rfl⟩
  let T : SmoothTransverseChart r δ_tiny ∅ (Set.range sph.core) (Set.range dual.core) p :=
    { chart := C
      center_eq := by
        change e₀.symm (ph (0 + sc • 0)) = p
        rw [smul_zero, add_zero, hph0]; change e₀.symm (e₀ (g₁ 0)) = p; rw [hg₁_0, e₀.left_inv hp_src]
      scale_four := hsc_4
      imgBall_small := hT_small
      planeA_subset := hT_planeA
      planeB_subset := hT_planeB }
  refine ⟨T, sc / 2, half_pos hsc_pos, ?_, ?_⟩
  · -- `chart_excl`!
    rintro m ⟨hSphObs, z, hz1, rfl⟩
    have hsz_R := hsc_le_R z hz1
    have hsz_WM : C.scaledEmbed z ∈ W_M := by
      change e₀.symm (ph (0 + sc • z)) ∈ W_M; rw [zero_add]; exact (hR_W ⟨sc • z, hsz_R, rfl⟩).2
    rcases hSphObs with ⟨θ, hθEq⟩ | hObs
    · -- `C.scaledEmbed z = sph.core θ`, and since `‖sc • z‖ < r_far`, `θ ∈ capOpen`!
      have hsz_far : sc • z ∈ Metric.ball (0 : Euc4) r_far := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
        have h1 : sc ≤ r_far / 2 := min_le_right _ _
        have hz : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz1
        nlinarith [hr_far_pos]
      have hnotFar : C.scaledEmbed z ∉ sph.core '' capOpenᶜ := by
        have := (hr_far_sub hsz_far).1
        change e_new.symm (0 + sc • z) ∉ _; rwa [zero_add]
      have hθ_cap : θ ∈ capOpen := by
        by_contra hnot; exact hnotFar ⟨θ, hnot, hθEq⟩
      rcases hθ_cap with ⟨u, hu_ball, rfl⟩
      have hu_lt : ‖u‖ < R / 2 := mem_ball_zero_iff.mp hu_ball
      let zA : Euc4 := euc2ProdToEuc4 (u, 0)
      have hzA_R : zA ∈ Metric.closedBall (0 : Euc4) R := by
        rw [mem_closedBall_zero_iff]; have hsq : ‖zA‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [zA, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg zA, norm_nonneg u, hu_lt, hR_pos]
      have hzA_A : zA ∈ DiffTop.PlaneA := ⟨rfl, rfl⟩
      have hPA := hPlaneA zA hzA_R hzA_A
      have hzA_eq : e_new.symm zA = C.scaledEmbed z := by
        change e₀.symm (ph zA) = C.scaledEmbed z
        rw [hPA.2, zero_add]
        have hpL : projLeft (rfl : 2 + 2 = 4) zA = u := by ext i; fin_cases i <;> rfl
        rw [hpL]
        change e₀.symm (e₀ (g₁ u)) = _
        rw [e₀.left_inv (by simpa [V₁, zero_add, hpL] using hPA.1), hg₁_eq, hθEq]
      have hsz_eq_zA : sc • z = zA := by
        have hinj := e_new.symm.injOn (hcb_tgt hsz_R) (hcb_tgt hzA_R)
          (by change e_new.symm (sc • z) = e_new.symm zA; rw [hzA_eq]; change e_new.symm (sc • z) = e_new.symm (0 + sc • z); rw [zero_add])
        exact hinj
      have hz_A : z ∈ DiffTop.PlaneA := by
        have h2 : sc * z 2 = 0 := by simpa [zA, euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 2) hsz_eq_zA
        have h3 : sc * z 3 = 0 := by simpa [zA, euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 3) hsz_eq_zA
        exact ⟨(mul_eq_zero.mp h2).resolve_left hsc_pos.ne', (mul_eq_zero.mp h3).resolve_left hsc_pos.ne'⟩
      exact ⟨z, ⟨hz_A, hz1⟩, rfl⟩
    · exact absurd hObs hsz_WM.1.2
  · -- Exact `meridian`!
    intro z
    let w : Euc4 := euc2ProdToEuc4 (0, (1 / 2 : ℝ) • (z : Euc 2))
    have hw1 : w ∈ Metric.closedBall (0 : Euc4) 1 := by
      rw [mem_closedBall_zero_iff]
      have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hsq : ‖w‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hw0 : w 0 = 0 := rfl
        have hw1' : w 1 = 0 := rfl
        have hw2 : w 2 = (1 / 2 : ℝ) * (z : Euc 2) 0 := rfl
        have hw3 : w 3 = (1 / 2 : ℝ) * (z : Euc 2) 1 := rfl
        rw [hw0, hw1', hw2, hw3]
        simp only [Real.norm_eq_abs, sq_abs]
        have hzsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) hz1
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        nlinarith
      nlinarith [norm_nonneg w]
    have hsw_R := hsc_le_R w hw1
    have hsw_B : sc • w ∈ DiffTop.PlaneB := ⟨by simp [w, euc2ProdToEuc4], by simp [w, euc2ProdToEuc4]⟩
    have hPB := hPlaneB (sc • w) hsw_R hsw_B
    have hpR : projRight (rfl : 2 + 2 = 4) (sc • w) = (sc / 2) • (z : Euc 2) := by
      ext i; fin_cases i
      · change sc * ((1 / 2 : ℝ) * (z : Euc 2) 0) = (sc / 2) * (z : Euc 2) 0; ring
      · change sc * ((1 / 2 : ℝ) * (z : Euc 2) 1) = (sc / 2) * (z : Euc 2) 1; ring
    change dual.core _ = e₀.symm (ph (0 + sc • w))
    rw [zero_add, hPB.2, zero_add, hpR]
    change dual.core _ = e₀.symm (e₀ (g₂ ((sc / 2) • (z : Euc 2))))
    rw [e₀.left_inv (by simpa [V₂, zero_add, hpR] using hPB.1), hg₂_eq]
    congr 1; exact Subtype.ext (puncturedSphereCap_boundary pole (half_pos hsc_pos) z)

/-- Pointwise minimum of two `ControlRadius` functions. -/
def minControlRadius (r₁ r₂ : ControlRadius) : ControlRadius where
  toFun t := min (r₁ t) (r₂ t)
  continuous_toFun := r₁.continuous_toFun.min r₂.continuous_toFun
  pos t := lt_min (r₁.pos t) (r₂.pos t)

/-- **Automatic Dual-System Pair Assembly (`exists_annularSphereCollarDualSystem_pair_of_geometricDuals`)**:
Given a `SmoothOuterCollarSystem C` (at `step3CollarRadius δ_det`) and ANY family of framed immersed
geometric duals `dual : (ι ⊕ κ) → AnnularCInfFramedSphere M ∅` hitting `sph i` transversely at
`(s_dual i, pole i)` and avoiding all other spheres and all collar closures, automatically constructs
BOTH `S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ` AND
`S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ` satisfying ALL FOUR
matching equalities required by `BKKPR20Step3Obligation5D`! -/
theorem exists_annularSphereCollarDualSystem_pair_of_geometricDuals
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ_det : ControlRadius)
    {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY)
    (hC_small_det : ∀ k : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen))
    (hsph_inj : ∀ i, Function.Injective (SmoothOuterCollarSystem.sph belt att i).core)
    (hsph_bij : ∀ (i : ι ⊕ κ) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((SmoothOuterCollarSystem.sph belt att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (SmoothOuterCollarSystem.sph belt att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    (hsph_small : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius δ_det 4 (by omega))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)))
      (Set.range (SmoothOuterCollarSystem.sph belt att i).framing))
    (hsph_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core))
    (hsph_inter_fin : ∀ i j, i ≠ j →
      (Set.range (SmoothOuterCollarSystem.sph belt att i).core ∩
        Set.range (SmoothOuterCollarSystem.sph belt att j).core).Finite)
    (dual : ι ⊕ κ → AnnularCInfFramedSphere M ∅)
    (hdual_small : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius δ_det 4 (by omega))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)))
      (Set.range (dual i).framing))
    (s_dual pole : ι ⊕ κ → SphereS2)
    (hdual_hit : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) = (dual i).core (pole i))
    (hs_dual_out : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) ∉
      (⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
        ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen))
    (hdual_unique : ∀ (i : ι ⊕ κ) (x : SphereS2),
      (dual i).core x ∈
        ((⋃ j, Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
          (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) → x = pole i)
    (htrans : ∀ i : ι ⊕ κ, IsManifoldTransverseAt 4
      (fun u : Euc 2 => (SmoothOuterCollarSystem.sph belt att i).extMap
        (sphereReflectTo (s_dual i) (sphereS2HemispherePlus u), 0))
      (fun v : Euc 2 => (dual i).extMap
        (sphereReflectTo (pole i) (sphereS2HemispherePlus v), 0))
      0 0) :
    ∃ (S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ)
      (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ),
      S_sys.sph = SmoothOuterCollarSystem.sph belt att ∧
      (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
      S_big.sph = SmoothOuterCollarSystem.sph belt att ∧
      (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) := by
  classical
  let sph := SmoothOuterCollarSystem.sph belt att
  let δ_min : ControlRadius :=
    ⟨fun t => min (chainControlRadius δ_det 4 (by omega) t)
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) t),
      (chainControlRadius δ_det 4 (by omega)).continuous_toFun.min
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)).continuous_toFun,
      fun t => lt_min ((chainControlRadius δ_det 4 (by omega)).pos t)
        ((chainControlRadius (step3CollarRadius δ_det) 4 (by omega)).pos t)⟩
  have hcol_cl_lf : LocallyFinite (fun k : χ => closure (C.φ k '' whitneyModelOuterThickOpen)) :=
    C.φ_lf.closure
  have hObs_closed (i : ι ⊕ κ) :
      IsClosed ((⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)), Set.range (sph j).core) ∪
        ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen)) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    refine IsClosed.union ?_ (hcol_cl_lf.isClosed_iUnion fun _ => isClosed_closure)
    have hlf_sub : LocallyFinite (fun j : {j : ι ⊕ κ // j ≠ i} => Set.range (sph j.1).core) :=
      hsph_lf.comp_injective Subtype.val_injective
    have hEq : (⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)), Set.range (sph j).core) =
        ⋃ j : {j : ι ⊕ κ // j ≠ i}, Set.range (sph j.1).core := by
      ext m; simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists]
    rw [hEq]
    exact hlf_sub.isClosed_iUnion fun j => (isCompact_range (sph j.1).core.continuous).isClosed
  have hex (i : ι ⊕ κ) := exists_transverseChart_and_meridian_4d hr δ_min (sph i) (dual i) (hsph_inj i)
    (s_dual i) (pole i) (hdual_hit i) (hObs_closed i) (hs_dual_out i) (htrans i)
  choose T_min latR hlatR hexcl hmer using hex
  let hT_det (i : ι ⊕ κ) : SmoothTransverseChart r (chainControlRadius δ_det 4 (by omega)) ∅
      (Set.range (sph i).core) (Set.range (dual i).core) ((sph i).core (s_dual i)) :=
    { chart := (T_min i).chart
      center_eq := (T_min i).center_eq
      scale_four := (T_min i).scale_four
      imgBall_small := fun x hx y hy => ((T_min i).imgBall_small x hx y hy).trans_le (min_le_left _ _)
      planeA_subset := (T_min i).planeA_subset
      planeB_subset := (T_min i).planeB_subset }
  let hT_big (i : ι ⊕ κ) : SmoothTransverseChart r (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)) ∅
      (Set.range (sph i).core) (Set.range (dual i).core) ((sph i).core (s_dual i)) :=
    { chart := (T_min i).chart
      center_eq := (T_min i).center_eq
      scale_four := (T_min i).scale_four
      imgBall_small := fun x hx y hy => ((T_min i).imgBall_small x hx y hy).trans_le (min_le_right _ _)
      planeA_subset := (T_min i).planeA_subset
      planeB_subset := (T_min i).planeB_subset }
  have hexcl_sub (i : ι ⊕ κ) :
      ((⋃ j, Set.range (sph j).core) ∪ (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) ∩
        (T_min i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
      (T_min i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) := by
    refine (Set.inter_subset_inter_left _ ?_).trans (hexcl i)
    rintro m (hS | hC)
    · rcases mem_iUnion.mp hS with ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl hj
      · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨j, hji, hj⟩))
    · rcases mem_iUnion.mp hC with ⟨k, hk⟩
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨k, subset_closure hk⟩))
  have hs_out_open (i : ι ⊕ κ) : (sph i).core (s_dual i) ∉
      (⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)), Set.range (sph j).core) ∪
        ⋃ k : χ, C.φ k '' whitneyModelOuterThickOpen := fun h =>
    hs_dual_out i (by
      rcases h with h1 | h2
      · exact Or.inl h1
      · rcases mem_iUnion.mp h2 with ⟨k, hk⟩; exact Or.inr (mem_iUnion.mpr ⟨k, subset_closure hk⟩))
  let C_det : SmoothOuterCollarSystem r δ_det ι κ χ belt att perm p pairX pairY :=
    { φ := C.φ
      φ_sm := C.φ_sm
      φ_open := C.φ_open
      φ_bij := C.φ_bij
      φ_pw := C.φ_pw
      φ_lf := C.φ_lf
      φ_small := hC_small_det
      φ_disj_p := C.φ_disj_p
      φ_A_thick := C.φ_A_thick
      φ_B_thick := C.φ_B_thick
      φ_otherA_thick := C.φ_otherA_thick
      φ_otherB_thick := C.φ_otherB_thick
      excess_cover := C.excess_cover }
  let S_sys := C_det.toAnnularSphereCollarDualSystem hsph_inj hsph_bij
    (fun i x hx y hy => (hsph_small i x hx y hy).trans_le (min_le_left _ _))
    hsph_lf hsph_inter_fin dual
    (fun i x hx y hy => (hdual_small i x hx y hy).trans_le (min_le_left _ _))
    s_dual pole hdual_hit hs_out_open hT_det hexcl_sub hdual_unique
    latR hlatR (fun _ => 0) (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) hmer
  let S_big := C.toBigAnnularSphereCollarDualSystem hsph_inj hsph_bij
    (fun i x hx y hy => (hsph_small i x hx y hy).trans_le (min_le_right _ _))
    hsph_lf hsph_inter_fin dual
    (fun i x hx y hy => (hdual_small i x hx y hy).trans_le (min_le_right _ _))
    s_dual pole hdual_hit hs_out_open hT_big hexcl_sub hdual_unique
    latR hlatR (fun _ => 0) (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) hmer
  refine ⟨S_sys, S_big, rfl, fun l => C_det.colTube_core_eq l, rfl, fun l => C.colTubeBig_core_eq l⟩

end Part5AutoDualSystemAssembly

#print axioms whitneyVerticalShift4D
#print axioms whitneyVerticalShift4D_contDiff
#print axioms whitneyVerticalShift4D_bijective_fderiv
#print axioms whitneyVerticalShift4D_disjoint_parabSheetF
#print axioms smoothCap2D
#print axioms smoothCap2D_bijective_fderiv
#print axioms AnnularCInfFramedSphere.applyLocalChartDiffeo
#print axioms immersedWhitneyMoveAnnularSphere_4d
#print axioms exists_transverseChart_and_meridian_4d
#print axioms exists_annularSphereCollarDualSystem_pair_of_geometricDuals

end Poincare4DModern.Outer
