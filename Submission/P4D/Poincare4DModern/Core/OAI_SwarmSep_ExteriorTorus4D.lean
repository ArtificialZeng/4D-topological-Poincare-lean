import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exterior Linking Torus Stage, Meridional Disc & Dual Exterior Cap (`OAI_SwarmSep_ExteriorTorus4D`)

Builds the canonical exterior genus-1 punctured-torus stage `P₂ : SmoothModelSurfaceStage4D b_merid`
around a handle `S.torusMap j` at normal radius `‖v‖ ∈ [1 + ε - η, 1 + ε + η] > 1`:

1. **Smooth Circle Half-Compression (`halfCompressAngle`, `circleHalfCompress`)**:
   Global `C^∞` orientation-preserving diffeomorphism of `S¹` equal to `id` on `{φ 0 ≥ 0}`
   (entire neighborhood of `+e₀`) and `rotAngle2D α (-e₀) ↦ rotAngle2D (α / 2) (-e₀)` on `|α| ≤ 1/2`.
2. **Exterior Torus Embedding (`extTorusMap4D`)**:
   Explicit `C^∞` open embedding `torusThickOpenDom ∩ {‖v_m‖ < 3/2} → torusThickOpenDom` mapping
   into `{‖v‖ = 1 + ε + η * v_m 0 > 1}` (100% strictly outside `modelPuncturedTorus4D`), with
   explicit `C^∞` left inverse `extTorusMapInv4D`.
3. **Exterior Linking Torus Package (`exists_exterior_torus_stage_ST`)**:
   Given standardized dual caps `(D_self, D_dual)` on `S.torusMap j`, pushes `genusOneModelStage_A3`
   forward via `OpenChart4D_A4.stage` through `S.torusMap j ∘ extTorusMap4D` to produce:
   - `P₂ : SmoothModelSurfaceStage4D b_merid` (`genus = 1`, strictly inside `V_amb \ S.thickening`),
   - `D_merid : SmoothCap4D b_merid` (embedded, inside `V_amb \ (S.thickening ∪ P₂.thickening)`,
     meeting `D_self.disc.core` transversely at the single point `u_hit = (1 - ε / Λ_s) • (-e₀)` with
     `|manifoldTransverseSign4D| = 1`),
   - `K_A : SmoothCap4D (P₂.toThickened.basisA 0)` (explicit precomposition `D_dual ∘ Ψ_A`,
     open interior disjoint from `S.thickening ∪ P₂.thickening`, preserving transversality,
     finiteness, and triple-freeness of `D_dual`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Smooth Circle Half-Compression `halfCompressAngle` & `circleHalfCompress` -/

section CircleHalfCompress

/-- Smooth strictly increasing odd reparametrization of `ℝ`:
equals `α / 2` for `|α| ≤ 1/2`, equals `α` for `|α| ≥ 3/2`, and has `deriv ≥ 1/2` everywhere! -/
def halfCompressAngle (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * (1 + Real.smoothTransition ((α ^ 2 - 1 / 4) / 2))

lemma contDiff_halfCompressAngle : ContDiff ℝ ∞ halfCompressAngle := by
  unfold halfCompressAngle
  exact (contDiff_const.mul contDiff_id).mul
    (contDiff_const.add (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const 2)))

lemma halfCompressAngle_eq_half {α : ℝ} (hα : |α| ≤ 1 / 2) :
    halfCompressAngle α = α / 2 := by
  have hsq : α ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg α]
  have h0 : (α ^ 2 - 1 / 4) / 2 ≤ 0 := by linarith
  unfold halfCompressAngle
  rw [Real.smoothTransition.zero_of_nonpos h0]; ring

lemma halfCompressAngle_eq_self {α : ℝ} (hα : 3 / 2 ≤ |α|) :
    halfCompressAngle α = α := by
  have hsq : 9 / 4 ≤ α ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg α]
  have h1 : 1 ≤ (α ^ 2 - 1 / 4) / 2 := by linarith
  unfold halfCompressAngle
  rw [Real.smoothTransition.one_of_one_le h1]; ring

lemma deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero t).hasDerivAt
  have h1 : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => show (0 : ℝ) < s - t from sub_pos.mpr hs⟩
    have hc : Continuous (fun s : ℝ => s - t) := continuous_id.sub continuous_const
    simpa using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (slope Real.smoothTransition t) (𝓝[>] t) (𝓝 (deriv Real.smoothTransition t)) :=
    (hd.tendsto_slope_zero_right.comp h1).congr fun s => by simp [slope_def_field, div_eq_inv_mul]
  have hnn : ∀ᶠ s in 𝓝[>] t, 0 ≤ slope Real.smoothTransition t s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (Real.smoothTransition.monotone (le_of_lt hs))) (sub_pos.mpr hs).le
  exact ge_of_tendsto hlim hnn

lemma deriv_halfCompressAngle_ge_half (α : ℝ) : 1 / 2 ≤ deriv halfCompressAngle α := by
  set t := (α ^ 2 - 1 / 4) / 2
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2) α := by
    simpa using (hasDerivAt_id α).const_mul (1 / 2 : ℝ)
  have h2_in : HasDerivAt (fun x : ℝ => (x ^ 2 - 1 / 4) / 2) α α := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * α) α := by
      simpa using (hasDerivAt_pow 2 α)
    have := (hsq.sub_const (1 / 4 : ℝ)).div_const 2
    refine this.congr_deriv ?_; ring
  have h2_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero t).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => 1 + Real.smoothTransition ((x ^ 2 - 1 / 4) / 2))
      (deriv Real.smoothTransition t * α) α := by
    simpa using (h2_st.comp α h2_in).const_add (1 : ℝ)
  have hprod : HasDerivAt halfCompressAngle
      ((1 / 2) * (1 + Real.smoothTransition t) + (1 / 2) * α * (deriv Real.smoothTransition t * α)) α :=
    h1.mul h2
  rw [hprod.deriv]
  have hst0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
  have hdt0 : 0 ≤ deriv Real.smoothTransition t := deriv_smoothTransition_nonneg t
  have hterm : 0 ≤ (1 / 2 : ℝ) * α * (deriv Real.smoothTransition t * α) := by
    have : (1 / 2 : ℝ) * α * (deriv Real.smoothTransition t * α) = (1 / 2 : ℝ) * α ^ 2 * deriv Real.smoothTransition t := by ring
    rw [this]; positivity
  linarith

lemma strictMono_halfCompressAngle : StrictMono halfCompressAngle :=
  strictMono_of_deriv_pos fun α => by linarith [deriv_halfCompressAngle_ge_half α]

lemma halfCompressAngle_surjective : Function.Surjective halfCompressAngle := by
  intro y
  let M : ℝ := max (|y| + 2) 2
  have hM_ge : 3 / 2 ≤ M := by dsimp only [M]; linarith [le_max_right (|y| + 2) (2 : ℝ)]
  have hlo : halfCompressAngle (-M) ≤ y := by
    rw [halfCompressAngle_eq_self (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hM_ge)]
    have : |y| + 2 ≤ M := le_max_left _ _
    linarith [(abs_le.mp (le_refl |y|)).1]
  have hhi : y ≤ halfCompressAngle M := by
    rw [halfCompressAngle_eq_self (by rw [abs_of_nonneg (by linarith)]; exact hM_ge)]
    have : |y| + 2 ≤ M := le_max_left _ _
    linarith [(abs_le.mp (le_refl |y|)).2]
  have hmem := intermediate_value_Icc (a := -M) (b := M) (by linarith)
    contDiff_halfCompressAngle.continuous.continuousOn ⟨hlo, hhi⟩
  rcases hmem with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Global `C^∞` inverse of `halfCompressAngle`. -/
def halfCompressAngleInv : ℝ → ℝ :=
  Function.invFun halfCompressAngle

lemma halfCompressAngleInv_left (α : ℝ) : halfCompressAngleInv (halfCompressAngle α) = α :=
  Function.leftInverse_invFun strictMono_halfCompressAngle.injective α

lemma halfCompressAngleInv_right (β : ℝ) : halfCompressAngle (halfCompressAngleInv β) = β :=
  Function.rightInverse_invFun halfCompressAngle_surjective β

lemma halfCompressAngleInv_eq_self {β : ℝ} (hβ : 3 / 2 ≤ |β|) :
    halfCompressAngleInv β = β := by
  conv_lhs => rw [← halfCompressAngle_eq_self hβ]
  exact halfCompressAngleInv_left β

lemma contDiff_halfCompressAngleInv : ContDiff ℝ ∞ halfCompressAngleInv := by
  rw [contDiff_iff_contDiffAt]
  intro β
  set α := halfCompressAngleInv β
  have hαβ : halfCompressAngle α = β := halfCompressAngleInv_right β
  have hd_pos : 0 < deriv halfCompressAngle α := by linarith [deriv_halfCompressAngle_ge_half α]
  have hstr : HasStrictDerivAt halfCompressAngle (deriv halfCompressAngle α) α :=
    (contDiff_halfCompressAngle.contDiffAt.hasStrictDerivAt_deriv (by simp))
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv halfCompressAngle α) hd_pos.ne')
  have hsf : HasStrictFDerivAt halfCompressAngle (e : ℝ →L[ℝ] ℝ) α := by
    convert hstr.hasStrictFDerivAt using 1
    ext; simp [e]
  let ph := hsf.toOpenPartialHomeomorph halfCompressAngle
  have hα_src : α ∈ ph.source := hsf.mem_toOpenPartialHomeomorph_source
  have hβ_tgt : β ∈ ph.target := by rw [← hαβ]; exact ph.map_source hα_src
  have hcd_symm : ContDiffAt ℝ ∞ ph.symm β :=
    hαβ ▸ contDiff_halfCompressAngle.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
  have hev_inv : halfCompressAngleInv =ᶠ[𝓝 β] ph.symm := by
    filter_upwards [ph.open_target.mem_nhds hβ_tgt] with y hy
    apply strictMono_halfCompressAngle.injective
    rw [halfCompressAngleInv_right]
    exact (ph.right_inv hy).symm
  exact hcd_symm.congr_of_eventuallyEq hev_inv

lemma abs_halfCompressAngle_lt_pi {α : ℝ} (hα : |α| < Real.pi) :
    |halfCompressAngle α| < Real.pi := by
  have hpi : 3 / 2 < Real.pi := by linarith [Real.pi_gt_three]
  have h1 : halfCompressAngle (-Real.pi) = -Real.pi :=
    halfCompressAngle_eq_self (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith)
  have h2 : halfCompressAngle Real.pi = Real.pi :=
    halfCompressAngle_eq_self (by rw [abs_of_pos Real.pi_pos]; linarith)
  rw [abs_lt] at hα ⊢
  exact ⟨h1 ▸ strictMono_halfCompressAngle hα.1, h2 ▸ strictMono_halfCompressAngle hα.2⟩

lemma abs_torusUnitAngle_gt_of_coord0_pos {φ : Euc2} (hφn : ‖φ‖ = 1) (hφ0 : 0 < φ 0) (hφ1 : φ 0 < 1) :
    3 / 2 < |torusUnitAngle φ| := by
  have hrot := rotAngle2D_torusUnitAngle hφn hφ1
  have h0 := congrArg (fun u : Euc2 => u 0) hrot
  rw [rotAngle2D_torusAntiE0] at h0
  simp only [Matrix.cons_val_zero] at h0
  have hcos_neg : Real.cos (torusUnitAngle φ) < 0 := by linarith
  by_contra hle; push Not at hle
  have h1 : Real.pi / 2 > 3 / 2 := by linarith [Real.pi_gt_three]
  have hpos := Real.cos_pos_of_mem_Ioo (x := torusUnitAngle φ)
    ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  linarith

/-- Smooth orientation-preserving circle diffeomorphism equal to `id` on `{φ 0 ≥ 0}` and
half-compressing angles on `|torusUnitAngle φ| ≤ 1/2`. -/
def circleHalfCompress (φ : Euc2) : Euc2 :=
  if φ 0 < 1 / 2 then rotAngle2D (halfCompressAngle (torusUnitAngle φ)) torusAntiE0 else φ

/-- Smooth inverse of `circleHalfCompress` on `S¹`. -/
def circleHalfCompressInv (ψ : Euc2) : Euc2 :=
  if ψ 0 < 1 / 2 then rotAngle2D (halfCompressAngleInv (torusUnitAngle ψ)) torusAntiE0 else ψ

lemma circleHalfCompress_eq_self {φ : Euc2} (hφn : ‖φ‖ = 1) (hφ0 : 0 < φ 0) :
    circleHalfCompress φ = φ := by
  unfold circleHalfCompress
  split_ifs with hlt
  · have h32 := abs_torusUnitAngle_gt_of_coord0_pos hφn hφ0 (by linarith)
    rw [halfCompressAngle_eq_self h32.le, rotAngle2D_torusUnitAngle hφn (by linarith)]
  · rfl

lemma circleHalfCompressInv_eq_self {ψ : Euc2} (hψn : ‖ψ‖ = 1) (hψ0 : 0 < ψ 0) :
    circleHalfCompressInv ψ = ψ := by
  unfold circleHalfCompressInv
  split_ifs with hlt
  · have h32 := abs_torusUnitAngle_gt_of_coord0_pos hψn hψ0 (by linarith)
    rw [halfCompressAngleInv_eq_self h32.le, rotAngle2D_torusUnitAngle hψn (by linarith)]
  · rfl

lemma norm_circleHalfCompress {φ : Euc2} (hφn : ‖φ‖ = 1) : ‖circleHalfCompress φ‖ = 1 := by
  unfold circleHalfCompress; split_ifs
  · rw [norm_rotAngle2D, norm_torusAntiE0]
  · exact hφn

lemma circleHalfCompress_leftInv {φ : Euc2} (hφn : ‖φ‖ = 1) :
    circleHalfCompressInv (circleHalfCompress φ) = φ := by
  by_cases h0 : 0 < φ 0
  · rw [circleHalfCompress_eq_self hφn h0, circleHalfCompressInv_eq_self hφn h0]
  · push Not at h0
    have hlt : φ 0 < 1 / 2 := by linarith
    have hlt1 : φ 0 < 1 := by linarith
    have hc : circleHalfCompress φ = rotAngle2D (halfCompressAngle (torusUnitAngle φ)) torusAntiE0 := by
      unfold circleHalfCompress; exact ite_eq_left hlt
    have hα := torusUnitAngle_abs_lt_pi φ
    have hβ := abs_halfCompressAngle_lt_pi hα
    have hcos_pos : 0 ≤ Real.cos (halfCompressAngle (torusUnitAngle φ)) := by
      -- Since `φ 0 ≤ 0`, `|torusUnitAngle φ| ≤ π/2`, and `|halfCompressAngle α| ≤ |α| ≤ π/2`!
      have hα_le : |torusUnitAngle φ| ≤ Real.pi / 2 := by
        have hrot := rotAngle2D_torusUnitAngle hφn hlt1
        have h0' := congrArg (fun u : Euc2 => u 0) hrot
        rw [rotAngle2D_torusAntiE0] at h0'
        simp only [Matrix.cons_val_zero] at h0'
        have hcos_nn : 0 ≤ Real.cos (torusUnitAngle φ) := by linarith
        by_contra hgt; push Not at hgt
        have hneg : Real.cos (torusUnitAngle φ) < 0 := by
          rcases le_or_gt 0 (torusUnitAngle φ) with hnn | hneg'
          · rw [abs_of_nonneg hnn] at hgt hα
            exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
          · rw [abs_of_neg hneg'] at hgt hα
            rw [← Real.cos_neg]
            exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
        linarith
      have hβ_le : |halfCompressAngle (torusUnitAngle φ)| ≤ Real.pi / 2 := by
        have h1 : |halfCompressAngle (torusUnitAngle φ)| ≤ |torusUnitAngle φ| := by
          unfold halfCompressAngle
          have hst0 : 0 ≤ Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2) :=
            Real.smoothTransition.nonneg _
          have hst1 : Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2) ≤ 1 :=
            Real.smoothTransition.le_one _
          rw [show (1 / 2 : ℝ) * torusUnitAngle φ * (1 + Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2)) =
              ((1 / 2 : ℝ) * (1 + Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2))) * torusUnitAngle φ by ring,
            abs_mul, abs_of_nonneg (by linarith)]
          nlinarith [abs_nonneg (torusUnitAngle φ)]
        linarith
      exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hβ_le)
    have hψ0_le : (circleHalfCompress φ) 0 ≤ 0 := by
      rw [hc, rotAngle2D_torusAntiE0]; change -Real.cos _ ≤ 0; linarith
    rw [circleHalfCompressInv, ite_eq_left (show (circleHalfCompress φ) 0 < 1 / 2 by linarith),
      hc, torusUnitAngle_rotAngle2D hβ, halfCompressAngleInv_left, rotAngle2D_torusUnitAngle hφn hlt1]

lemma circleHalfCompress_rotAngle_half {α : ℝ} (hα : |α| ≤ 1 / 2) :
    circleHalfCompress (rotAngle2D α torusAntiE0) = rotAngle2D (α / 2) torusAntiE0 := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi],
    by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩
  have hlt : (rotAngle2D α torusAntiE0) 0 < 1 / 2 := by
    rw [rotAngle2D_torusAntiE0]; change -Real.cos α < 1 / 2; linarith
  have hα_pi : |α| < Real.pi := by linarith [Real.two_le_pi]
  unfold circleHalfCompress
  rw [ite_eq_left hlt, torusUnitAngle_rotAngle2D hα_pi, halfCompressAngle_eq_half hα]

lemma contDiffAt_circleHalfCompress_comp {f : Euc4 → Euc2} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hunit : ∀ᶠ w in 𝓝 z, ‖f w‖ = 1) :
    ContDiffAt ℝ ∞ (circleHalfCompress ∘ f) z := by
  have hrotA : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  by_cases h0 : (f z) 0 < 1 / 2
  · have hopen : IsOpen {u : Euc2 | u 0 < 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
    have hev : (circleHalfCompress ∘ f) =ᶠ[𝓝 z]
        fun w => rotAngle2D (halfCompressAngle (torusUnitAngle (f w))) torusAntiE0 := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)] with w hw
      exact ite_eq_left hw
    have htu : ContDiffAt ℝ ∞ torusUnitAngle (f z) :=
      contDiffOn_torusUnitAngle.contDiffAt
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
          (show (f z) 0 < 1 by linarith))
    exact (hrotA.contDiffAt.comp _ (contDiff_halfCompressAngle.contDiffAt.comp _ (htu.comp z hf))).congr_of_eventuallyEq hev
  · push Not at h0
    have hopen : IsOpen {u : Euc2 | 0 < u 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hev : (circleHalfCompress ∘ f) =ᶠ[𝓝 z] f := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show (0 : ℝ) < (f z) 0 by linarith)), hunit] with w hw hun
      exact circleHalfCompress_eq_self hun hw
    exact hf.congr_of_eventuallyEq hev

lemma contDiffAt_circleHalfCompressInv_comp {f : Euc4 → Euc2} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hunit : ∀ᶠ w in 𝓝 z, ‖f w‖ = 1) :
    ContDiffAt ℝ ∞ (circleHalfCompressInv ∘ f) z := by
  have hrotA : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  by_cases h0 : (f z) 0 < 1 / 2
  · have hopen : IsOpen {u : Euc2 | u 0 < 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
    have hev : (circleHalfCompressInv ∘ f) =ᶠ[𝓝 z]
        fun w => rotAngle2D (halfCompressAngleInv (torusUnitAngle (f w))) torusAntiE0 := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)] with w hw
      exact ite_eq_left hw
    have htu : ContDiffAt ℝ ∞ torusUnitAngle (f z) :=
      contDiffOn_torusUnitAngle.contDiffAt
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
          (show (f z) 0 < 1 by linarith))
    exact (hrotA.contDiffAt.comp _ (contDiff_halfCompressAngleInv.contDiffAt.comp _ (htu.comp z hf))).congr_of_eventuallyEq hev
  · push Not at h0
    have hopen : IsOpen {u : Euc2 | 0 < u 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hev : (circleHalfCompressInv ∘ f) =ᶠ[𝓝 z] f := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show (0 : ℝ) < (f z) 0 by linarith)), hunit] with w hw hun
      exact circleHalfCompressInv_eq_self hun hw
    exact hf.congr_of_eventuallyEq hev

end CircleHalfCompress

/-! ## Part 2 — Exterior Linking Torus Embedding `extTorusMap4D` -/

section ExtTorusMap

/-- Explicit `C^∞` open embedding of a model thickened punctured torus (`torusThickOpenDom ∩ {‖v_m‖ < 3/2}`)
into the exterior normal shell `{‖v‖ = 1 + ε + η * v_m 0 > 1}` of `modelPuncturedTorus4D`. -/
def extTorusMap4D (side : Bool) (ε η θ_shift : ℝ) (z : Euc4) : Euc4 :=
  let θ_m := torusThickInvTheta z
  let φ_m := torusThickInvPhi z
  let v_m := torusThickInvV z
  let rad := 1 + ε + η * v_m 0
  let fixedAng := rotAngle2D (θ_shift - η * v_m 1) torusAntiE0
  let v_out := (if side then -rad else rad) • circleHalfCompress φ_m
  if side then torusThickMap (-θ_m) fixedAng v_out
  else torusThickMap fixedAng (-θ_m) v_out

/-- Open domain of `extTorusMap4D` containing the entire `genusOneModelStage_A3.toThickened.thickening`
and its embedded meridional disk. -/
def extTorusDom : Set Euc4 :=
  torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvV z‖ < 3 / 2}

/-- Explicit `C^∞` left inverse of `extTorusMap4D side ε η θ_shift`. -/
def extTorusMapInv4D (side : Bool) (ε η θ_shift : ℝ) (y : Euc4) : Euc4 :=
  let θ_y := torusThickInvTheta y
  let φ_y := torusThickInvPhi y
  let v_y := torusThickInvV y
  let fixed_y := if side then φ_y else θ_y
  let neg_th := if side then θ_y else φ_y
  let θ_m := -neg_th
  let φ_m := circleHalfCompressInv ((if side then -‖v_y‖⁻¹ else ‖v_y‖⁻¹) • v_y)
  let v_m : Euc2 := WithLp.toLp 2 ![(‖v_y‖ - 1 - ε) / η, (θ_shift - torusUnitAngle fixed_y) / η]
  torusThickMap θ_m φ_m v_m

lemma isOpen_extTorusDom : IsOpen extTorusDom :=
  (continuous_norm.comp_continuousOn
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn).isOpen_inter_preimage
      isOpen_torusThickOpenDom isOpen_Iio

lemma torusThickInv_unit_on_dom {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have h1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']

private lemma extTorus_wide_torus_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma extTorusMap4D_torusInv (side : Bool) {ε η θ_shift : ℝ}
    (_hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    extTorusMap4D side ε η θ_shift z ∈ torusThickOpenDom ∧
    torusThickInvTheta (extTorusMap4D side ε η θ_shift z) =
      (if side then -(torusThickInvTheta z)
        else rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0) ∧
    torusThickInvPhi (extTorusMap4D side ε η θ_shift z) =
      (if side then rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0
        else -(torusThickInvTheta z)) ∧
    torusThickInvV (extTorusMap4D side ε η θ_shift z) =
      (if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
        circleHalfCompress (torusThickInvPhi z) ∧
    ‖torusThickInvV (extTorusMap4D side ε η θ_shift z)‖ = 1 + ε + η * (torusThickInvV z) 0 ∧
    1 < 1 + ε + η * (torusThickInvV z) 0 ∧
    1 + ε + η * (torusThickInvV z) 0 < 2 := by
  obtain ⟨hθ1, hφ1⟩ := torusThickInv_unit_on_dom hz.1
  have hv0 : |(torusThickInvV z) 0| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) 0).trans_lt hz.2
  have hrad_gt1 : 1 < 1 + ε + η * (torusThickInvV z) 0 := by nlinarith [(abs_lt.mp hv0).1]
  have hrad_lt2 : 1 + ε + η * (torusThickInvV z) 0 < 2 := by nlinarith [(abs_lt.mp hv0).2]
  have hfix1 : ‖rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hneg1 : ‖-(torusThickInvTheta z)‖ = 1 := by rw [norm_neg, hθ1]
  have hchc1 : ‖circleHalfCompress (torusThickInvPhi z)‖ = 1 := norm_circleHalfCompress hφ1
  have hv_norm : ‖(if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
      circleHalfCompress (torusThickInvPhi z)‖ = 1 + ε + η * (torusThickInvV z) 0 := by
    rw [norm_smul, Real.norm_eq_abs, hchc1, mul_one]
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg,
      abs_of_pos (show 0 < 1 + ε + η * (torusThickInvV z) 0 by linarith)]
  have hv_lt2 : ‖(if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
      circleHalfCompress (torusThickInvPhi z)‖ < 2 := by rw [hv_norm]; exact hrad_lt2
  have hinv : extTorusMap4D side ε η θ_shift z ∈ torusThickOpenDom ∧
      torusThickInvTheta (extTorusMap4D side ε η θ_shift z) =
        (if side then -(torusThickInvTheta z)
          else rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0) ∧
      torusThickInvPhi (extTorusMap4D side ε η θ_shift z) =
        (if side then rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0
          else -(torusThickInvTheta z)) ∧
      torusThickInvV (extTorusMap4D side ε η θ_shift z) =
        (if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
          circleHalfCompress (torusThickInvPhi z) := by
    unfold extTorusMap4D; dsimp only
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := extTorus_wide_torus_inv (θ := rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0)
        (φ := -(torusThickInvTheta z)) (v := (1 + ε + η * (torusThickInvV z) 0) • circleHalfCompress (torusThickInvPhi z))
        hfix1 hneg1 (by simpa using hv_lt2)
      exact h
    · simp only [↓reduceIte]
      have h := extTorus_wide_torus_inv (θ := -(torusThickInvTheta z))
        (φ := rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0)
        (v := -(1 + ε + η * (torusThickInvV z) 0) • circleHalfCompress (torusThickInvPhi z))
        hneg1 hfix1 (by simpa [neg_smul] using hv_lt2)
      simpa [neg_smul] using h
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, by rw [hinv.2.2.2, hv_norm], hrad_gt1, hrad_lt2⟩

lemma extTorusMap4D_leftInv (side : Bool) {ε η θ_shift : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    extTorusMapInv4D side ε η θ_shift (extTorusMap4D side ε η θ_shift z) = z := by
  obtain ⟨_, hθ, hφ, hv, hvn, hrad1, _⟩ := extTorusMap4D_torusInv side hε0 hη0 hηε hεhi hz
  obtain ⟨_, hφ1⟩ := torusThickInv_unit_on_dom hz.1
  have hv1 : |(torusThickInvV z) 1| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) 1).trans_lt hz.2
  have hang_lt : |θ_shift - η * (torusThickInvV z) 1| < Real.pi := by
    have h1 : |θ_shift - η * (torusThickInvV z) 1| ≤ |θ_shift| + |η * (torusThickInvV z) 1| :=
      abs_sub _ _
    rw [abs_mul, abs_of_pos hη0] at h1
    nlinarith
  have hfixed : (if side then torusThickInvPhi (extTorusMap4D side ε η θ_shift z)
      else torusThickInvTheta (extTorusMap4D side ε η θ_shift z)) =
      rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0 := by
    rw [hθ, hφ]; cases side <;> rfl
  have hneg_th : -(if side then torusThickInvTheta (extTorusMap4D side ε η θ_shift z)
      else torusThickInvPhi (extTorusMap4D side ε η θ_shift z)) = torusThickInvTheta z := by
    rw [hθ, hφ]; cases side <;> simp
  have hrad_pos : 0 < 1 + ε + η * (torusThickInvV z) 0 := by linarith
  have hphi_rec : (if side then -‖torusThickInvV (extTorusMap4D side ε η θ_shift z)‖⁻¹
        else ‖torusThickInvV (extTorusMap4D side ε η θ_shift z)‖⁻¹) •
      torusThickInvV (extTorusMap4D side ε η θ_shift z) =
      circleHalfCompress (torusThickInvPhi z) := by
    rw [hvn, hv, smul_smul]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_mul_cancel₀ hrad_pos.ne', one_smul]
    · simp only [↓reduceIte, neg_mul_neg, inv_mul_cancel₀ hrad_pos.ne', one_smul]
  unfold extTorusMapInv4D; dsimp only
  rw [hfixed, hneg_th, hphi_rec, circleHalfCompress_leftInv hφ1, hvn,
    torusUnitAngle_rotAngle2D hang_lt]
  have hv_eq : (WithLp.toLp 2 ![((1 + ε + η * (torusThickInvV z) 0) - 1 - ε) / η,
      (θ_shift - (θ_shift - η * (torusThickInvV z) 1)) / η] : Euc2) = torusThickInvV z := by
    ext i; fin_cases i
    · change ((1 + ε + η * (torusThickInvV z) 0) - 1 - ε) / η = (torusThickInvV z) 0
      field_simp [hη0.ne']; ring
    · change (θ_shift - (θ_shift - η * (torusThickInvV z) 1)) / η = (torusThickInvV z) 1
      field_simp [hη0.ne']; ring
  rw [hv_eq, torusThickMap_torusThickInv hz.1]

lemma contDiffOn_extTorusMap4D (side : Bool) (ε η θ_shift : ℝ) :
    ContDiffOn ℝ ∞ (extTorusMap4D side ε η θ_shift) extTorusDom := by
  intro z hz
  have hdom : z ∈ torusThickOpenDom := hz.1
  have hθ : ContDiffAt ℝ ∞ torusThickInvTheta z :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hφ : ContDiffAt ℝ ∞ torusThickInvPhi z :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hv : ContDiffAt ℝ ∞ torusThickInvV z :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hv0 : ContDiffAt ℝ ∞ (fun w => (torusThickInvV w) 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hv
  have hv1 : ContDiffAt ℝ ∞ (fun w => (torusThickInvV w) 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hv
  have hrotA : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  have hrad : ContDiffAt ℝ ∞ (fun w => 1 + ε + η * (torusThickInvV w) 0) z :=
    contDiffAt_const.add (contDiffAt_const.mul hv0)
  have hfix : ContDiffAt ℝ ∞ (fun w => rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0) z :=
    hrotA.contDiffAt.comp _ (contDiffAt_const.sub (contDiffAt_const.mul hv1))
  have hchc : ContDiffAt ℝ ∞ (fun w => circleHalfCompress (torusThickInvPhi w)) z :=
    contDiffAt_circleHalfCompress_comp hφ (by
      filter_upwards [isOpen_torusThickOpenDom.mem_nhds hdom] with w hw
      exact (torusThickInv_unit_on_dom hw).2)
  have hvout : ContDiffAt ℝ ∞ (fun w =>
      (if side then -(1 + ε + η * (torusThickInvV w) 0) else 1 + ε + η * (torusThickInvV w) 0) •
        circleHalfCompress (torusThickInvPhi w)) z := by
    cases side
    · exact hrad.smul hchc
    · exact hrad.neg.smul hchc
  have hvout0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hvout
  have hvout1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hvout
  have hth_out : ContDiffAt ℝ ∞ (fun w => if side then -(torusThickInvTheta w)
      else rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0) z := by
    cases side
    · exact hfix
    · exact hθ.neg
  have hph_out : ContDiffAt ℝ ∞ (fun w => if side then rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0
      else -(torusThickInvTheta w)) z := by
    cases side
    · exact hθ.neg
    · exact hfix
  have hcd_all : ContDiffAt ℝ ∞ (extTorusMap4D side ε η θ_shift) z := by
    have hEq : extTorusMap4D side ε η θ_shift = fun w =>
        euc2ProdToEuc4
          ((1 + (1 / 4 : ℝ) * ((if side then -(1 + ε + η * (torusThickInvV w) 0) else 1 + ε + η * (torusThickInvV w) 0) •
              circleHalfCompress (torusThickInvPhi w)) 0) •
            (if side then -(torusThickInvTheta w) else rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0),
           (1 + (1 / 4 : ℝ) * ((if side then -(1 + ε + η * (torusThickInvV w) 0) else 1 + ε + η * (torusThickInvV w) 0) •
              circleHalfCompress (torusThickInvPhi w)) 1) •
            (if side then rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0 else -(torusThickInvTheta w))) := by
      funext w; unfold extTorusMap4D; dsimp only; cases side <;> rfl
    rw [hEq]
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((contDiffAt_const.add (contDiffAt_const.mul hvout0)).smul hth_out).prodMk
       ((contDiffAt_const.add (contDiffAt_const.mul hvout1)).smul hph_out))
  exact hcd_all.contDiffWithinAt

lemma contDiffAt_extTorusMapInv4D (side : Bool) {ε η θ_shift : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    ContDiffAt ℝ ∞ (extTorusMapInv4D side ε η θ_shift) (extTorusMap4D side ε η θ_shift z) := by
  set y := extTorusMap4D side ε η θ_shift z
  obtain ⟨hdom, hθy, hφy, hvy, hvn, hrad1, _⟩ := extTorusMap4D_torusInv side hε0 hη0 hηε hεhi hz
  have hθ_at : ContDiffAt ℝ ∞ torusThickInvTheta y :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hφ_at : ContDiffAt ℝ ∞ torusThickInvPhi y :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hv_at : ContDiffAt ℝ ∞ torusThickInvV y :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hv_ne : torusThickInvV y ≠ 0 := norm_ne_zero_iff.mp (by rw [hvn]; linarith)
  have hvn_at : ContDiffAt ℝ ∞ (fun q => ‖torusThickInvV q‖) y := (contDiffAt_norm ℝ hv_ne).comp y hv_at
  have hfixed_at : ContDiffAt ℝ ∞ (fun q => if side then torusThickInvPhi q else torusThickInvTheta q) y := by
    cases side <;> simpa using ‹_›
  have hneg_at : ContDiffAt ℝ ∞ (fun q => -(if side then torusThickInvTheta q else torusThickInvPhi q)) y := by
    cases side
    · exact hφ_at.neg
    · exact hθ_at.neg
  have hunit_at : ContDiffAt ℝ ∞ (fun q => (if side then -‖torusThickInvV q‖⁻¹ else ‖torusThickInvV q‖⁻¹) • torusThickInvV q) y := by
    have hinv_n : ContDiffAt ℝ ∞ (fun q => ‖torusThickInvV q‖⁻¹) y := hvn_at.inv (by rw [hvn]; linarith)
    cases side
    · exact hinv_n.smul hv_at
    · exact hinv_n.neg.smul hv_at
  have hunit_ev : ∀ᶠ q in 𝓝 y, ‖(if side then -‖torusThickInvV q‖⁻¹ else ‖torusThickInvV q‖⁻¹) • torusThickInvV q‖ = 1 := by
    filter_upwards [hvn_at.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ‖torusThickInvV y‖ by rw [hvn]; linarith))] with q hq
    have hq_pos : 0 < ‖torusThickInvV q‖ := hq
    rw [norm_smul, Real.norm_eq_abs]
    cases side <;> simp [abs_of_pos (inv_pos.mpr hq_pos), inv_mul_cancel₀ hq_pos.ne']
  have hphi_m : ContDiffAt ℝ ∞ (fun q =>
      circleHalfCompressInv ((if side then -‖torusThickInvV q‖⁻¹ else ‖torusThickInvV q‖⁻¹) • torusThickInvV q)) y :=
    contDiffAt_circleHalfCompressInv_comp hunit_at hunit_ev
  have hv1 : |(torusThickInvV z) 1| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) 1).trans_lt hz.2
  have hang_lt : |θ_shift - η * (torusThickInvV z) 1| < Real.pi := by
    have h1 : |θ_shift - η * (torusThickInvV z) 1| ≤ |θ_shift| + |η * (torusThickInvV z) 1| := abs_sub _ _
    rw [abs_mul, abs_of_pos hη0] at h1; nlinarith
  have hfix0_lt : (if side then torusThickInvPhi y else torusThickInvTheta y) 0 < 1 := by
    have hf : (if side then torusThickInvPhi y else torusThickInvTheta y) =
        rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0 := by rw [hθy, hφy]; cases side <;> rfl
    rw [hf, rotAngle2D_torusAntiE0]; change -Real.cos (θ_shift - η * (torusThickInvV z) 1) < 1
    have hne : Real.cos (θ_shift - η * (torusThickInvV z) 1) ≠ -1 := fun hc => by
      rcases Real.cos_eq_neg_one_iff.mp hc with ⟨k, hk⟩
      have hlt := abs_lt.mp hang_lt
      have hk1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have hk2 : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have : (-1 : ℤ) < k := by exact_mod_cast hk1
      have : k < (0 : ℤ) := by exact_mod_cast hk2
      omega
    linarith [(abs_le.mp (Real.abs_cos_le_one (θ_shift - η * (torusThickInvV z) 1))).1,
      lt_of_le_of_ne (abs_le.mp (Real.abs_cos_le_one (θ_shift - η * (torusThickInvV z) 1))).1 hne.symm]
  have htu_at : ContDiffAt ℝ ∞ (fun q => torusUnitAngle (if side then torusThickInvPhi q else torusThickInvTheta q)) y := by
    refine (contDiffOn_torusUnitAngle.contDiffAt ?_).comp y hfixed_at
    exact (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds hfix0_lt
  have hvm0 : ContDiffAt ℝ ∞ (fun q => (‖torusThickInvV q‖ - 1 - ε) / η) y :=
    ((hvn_at.sub contDiffAt_const).sub contDiffAt_const).div_const η
  have hvm1 : ContDiffAt ℝ ∞ (fun q => (θ_shift - torusUnitAngle (if side then torusThickInvPhi q else torusThickInvTheta q)) / η) y :=
    (contDiffAt_const.sub htu_at).div_const η
  have hvm : ContDiffAt ℝ ∞ (fun q => (WithLp.toLp 2 ![(‖torusThickInvV q‖ - 1 - ε) / η,
      (θ_shift - torusUnitAngle (if side then torusThickInvPhi q else torusThickInvTheta q)) / η] : Euc2)) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact hvm0
    · exact hvm1
  have hvm0' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hvm
  have hvm1' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hvm
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y
    (((contDiffAt_const.add (contDiffAt_const.mul hvm0')).smul hneg_at).prodMk
     ((contDiffAt_const.add (contDiffAt_const.mul hvm1')).smul hphi_m))

lemma extTorusMap4D_injOn (side : Bool) {ε η θ_shift : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) :
    InjOn (extTorusMap4D side ε η θ_shift) extTorusDom := fun x hx y hy h => by
  rw [← extTorusMap4D_leftInv side hε0 hη0 hηε hεhi hθsh hx,
    ← extTorusMap4D_leftInv side hε0 hη0 hηε hεhi hθsh hy, h]

lemma extTorusMap4D_bijective_fderiv (side : Bool) {ε η θ_shift : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) {z : Euc4} (hz : z ∈ extTorusDom) :
    Function.Bijective (fderiv ℝ (extTorusMap4D side ε η θ_shift) z) := by
  have hF := ((contDiffOn_extTorusMap4D side ε η θ_shift).contDiffAt
    (isOpen_extTorusDom.mem_nhds hz)).differentiableAt (by simp)
  have hG := (contDiffAt_extTorusMapInv4D side hε0 hη0 hηε hεhi hθsh hz).differentiableAt (by simp)
  have hLeft : (extTorusMapInv4D side ε η θ_shift ∘ extTorusMap4D side ε η θ_shift) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_extTorusDom.mem_nhds hz] with w hw
    exact extTorusMap4D_leftInv side hε0 hη0 hηε hεhi hθsh hw
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ (extTorusMap4D side ε η θ_shift) z) := fun u v huv => by
    have ha (x : Euc4) : fderiv ℝ (extTorusMapInv4D side ε η θ_shift) (extTorusMap4D side ε η θ_shift z)
        (fderiv ℝ (extTorusMap4D side ε η θ_shift) z x) = x :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- The entire `genusOneModelStage_A3.toThickened.thickening` lies in `extTorusDom` with `‖v_m‖ ≤ 1`. -/
lemma genusOneModelStage_A3_subset_extTorusDom :
    genusOneModelStage_A3.toThickened.thickening ⊆
      torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvV z‖ ≤ 1} := by
  rintro z (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hU)
  · have hq : ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ < 1 := by
      have hp16 : (1 / 16 : ℝ) ≤ ‖(p.1 : Euc2)‖ := by
        simpa [puncturedDiscBase, punctureCenter_one_zero_A3, punctureRadius_one_A3] using hp 0
      rw [genusOneBaseA3_norm p, div_lt_one (by linarith)]; linarith
    have hq0 : |(euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 0| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 (0 : Fin 2)).trans hq.le).trans (by norm_num)
    have hq1 : |(euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 1| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 (1 : Fin 2)).trans hq.le).trans (by norm_num)
    have hv_le1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hinv := extTorus_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1) (by linarith : ‖(p.2 : Euc2)‖ < 2)
    have heq : genusOneBaseMapA3 (handleToEuc4 p) =
        torusThickMap (chordS1 ((euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 0))
          (chordS1 ((euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 1)) (p.2 : Euc2) := by
      change torusChordMap (invertBaseA3 (handleToEuc4 p)) = _
      unfold torusChordMap; congr 1
      simp [invertBaseA3, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [heq]; exact ⟨hinv.1, by change ‖torusThickInvV _‖ ≤ 1; rw [hinv.2.2.2]; exact hv_le1⟩
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩, rfl⟩
    have hv_le1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hinv := extTorus_wide_torus_inv (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by linarith : ‖(v : Euc2)‖ < 2)
    exact ⟨hinv.1, by change ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ ≤ 1; rw [hinv.2.2.2]; exact hv_le1⟩

end ExtTorusMap

/-! ## Part 3 — Dual Exterior Cap Pullback `dualCapPullback4D` & Meridional Transversality -/

section DualCapAndMeridian

/-- Global `C^∞` orientation-preserving pullback `Ψ_A (u, w)` matching
`extBasisModel4D (!side) (collarLinMap Λ_d (Ψ_A (u, w))) = extTorusMap4D side ε η 0 (torusBasisAMap (u, w))`
on `‖u‖ = 1, ‖w‖ ≤ 1`, while keeping `‖(Ψ_A (u, w)).2‖ ≤ 1` and mapping `‖u‖ < 1` strictly outside
the image of `extTorusMap4D side ε η 0`! -/
def dualCapPullback4D (ε η Λ_d : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4
    (-(1 - (ε + η * Real.cos (w 1 / 8)) / Λ_d) • u,
      WithLp.toLp 2 ![-8 * η * Real.sin (w 1 / 8), w 0 / 2])

/-- Explicit smooth inverse of `dualCapPullback4D ε η Λ_d` on `|w' 0| < 8 * η`. -/
def dualCapPullbackInv4D (ε η Λ_d : ℝ) (y : Euc4) : Euc4 :=
  let u' := (euc4ToEuc2Prod y).1
  let w' := (euc4ToEuc2Prod y).2
  let w1 := 8 * Real.arcsin (-(w' 0) / (8 * η))
  let w0 := 2 * w' 1
  euc2ProdToEuc4
    (-(1 - (ε + η * Real.cos (w1 / 8)) / Λ_d)⁻¹ • u',
      WithLp.toLp 2 ![w0, w1])

lemma contDiff_dualCapPullback4D (ε η Λ_d : ℝ) : ContDiff ℝ ∞ (dualCapPullback4D ε η Λ_d) := by
  have hw (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff
  have hsc : ContDiff ℝ ∞ (fun z : Euc4 => -(1 - (ε + η * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) / Λ_d)) :=
    (contDiff_const.sub ((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp ((hw 1).div_const 8)))).div_const Λ_d)).neg
  have hw' : ContDiff ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![-8 * η * Real.sin ((euc4ToEuc2Prod z).2 1 / 8), (euc4ToEuc2Prod z).2 0 / 2] : Euc2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_sin.comp ((hw 1).div_const 8))
    · exact (hw 0).div_const 2
  exact euc2ProdToEuc4CLM.contDiff.comp ((hsc.smul euc4FstCLM.contDiff).prodMk hw')

lemma dualCapPullback4D_leftInv {ε η Λ_d : ℝ} (_hε0 : 0 < ε) (hη0 : 0 < η) (hΛ0 : 0 < Λ_d)
    (hsm : ε + η < Λ_d / 2) {z : Euc4} (hw1 : |(euc4ToEuc2Prod z).2 1| < 2) :
    dualCapPullbackInv4D ε η Λ_d (dualCapPullback4D ε η Λ_d z) = z := by
  have ha : (euc4ToEuc2Prod z).2 1 / 8 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [(abs_lt.mp hw1).1, Real.two_le_pi], by linarith [(abs_lt.mp hw1).2, Real.two_le_pi]⟩
  have hcos_le : |Real.cos ((euc4ToEuc2Prod z).2 1 / 8)| ≤ 1 := Real.abs_cos_le_one _
  have hsc_pos : 0 < 1 - (ε + η * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) / Λ_d := by
    have : (ε + η * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) / Λ_d < 1 / 2 := by
      rw [div_lt_iff₀ hΛ0]; nlinarith [(abs_le.mp hcos_le).2]
    linarith
  have hw1_rec : 8 * Real.arcsin (-(-8 * η * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)) / (8 * η)) =
      (euc4ToEuc2Prod z).2 1 := by
    have hdiv : -(-8 * η * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)) / (8 * η) =
        Real.sin ((euc4ToEuc2Prod z).2 1 / 8) := by field_simp [hη0.ne']
    rw [hdiv, Real.arcsin_sin ha.1.le ha.2.le]; ring
  unfold dualCapPullbackInv4D dualCapPullback4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hw1_rec, smul_smul, neg_mul_neg, inv_mul_cancel₀ hsc_pos.ne', one_smul]
  have hw_eq : (WithLp.toLp 2 ![2 * ((euc4ToEuc2Prod z).2 0 / 2), (euc4ToEuc2Prod z).2 1] : Euc2) =
      (euc4ToEuc2Prod z).2 := by
    ext i; fin_cases i
    · change 2 * ((euc4ToEuc2Prod z).2 0 / 2) = (euc4ToEuc2Prod z).2 0; ring
    · rfl
  rw [hw_eq, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma dualCapPullback4D_bijective_fderiv {ε η Λ_d : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hΛ0 : 0 < Λ_d)
    (hsm : ε + η < Λ_d / 2) {z : Euc4} (hw1 : |(euc4ToEuc2Prod z).2 1| < 2) :
    Function.Bijective (fderiv ℝ (dualCapPullback4D ε η Λ_d) z) := by
  set y := dualCapPullback4D ε η Λ_d z
  have hF := (contDiff_dualCapPullback4D ε η Λ_d).differentiable (by simp) z
  have hsin_lt : |Real.sin ((euc4ToEuc2Prod z).2 1 / 8)| < 1 := basisNormalRect_sin_abs_lt_one hw1
  have hy0_lt : |-(euc4ToEuc2Prod y).2 0 / (8 * η)| < 1 := by
    have heq : -(euc4ToEuc2Prod y).2 0 / (8 * η) = Real.sin ((euc4ToEuc2Prod z).2 1 / 8) := by
      simp only [y, dualCapPullback4D, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero]
      field_simp [hη0.ne']
    rw [heq]; exact hsin_lt
  have hG_cd : ContDiffAt ℝ ∞ (dualCapPullbackInv4D ε η Λ_d) y := by
    have hw0_at : ContDiffAt ℝ ∞ (fun q : Euc4 => -((euc4ToEuc2Prod q).2 0) / (8 * η)) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).neg.div_const (8 * η)).contDiffAt
    have harc_at : ContDiffAt ℝ ∞ (fun q : Euc4 => 8 * Real.arcsin (-((euc4ToEuc2Prod q).2 0) / (8 * η))) y := by
      have harc0 : ContDiffAt ℝ ∞ Real.arcsin (-((euc4ToEuc2Prod y).2 0) / (8 * η)) :=
        Real.contDiffAt_arcsin (ne_of_gt (abs_lt.mp hy0_lt).1) (ne_of_lt (abs_lt.mp hy0_lt).2)
      have h1 : ContDiffAt ℝ ∞ (Real.arcsin ∘ fun q : Euc4 => -((euc4ToEuc2Prod q).2 0) / (8 * η)) y :=
        harc0.comp y hw0_at
      exact contDiffAt_const.mul h1
    have hcos_at : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        1 - (ε + η * Real.cos ((8 * Real.arcsin (-((euc4ToEuc2Prod q).2 0) / (8 * η))) / 8)) / Λ_d) y :=
      contDiffAt_const.sub ((contDiffAt_const.add (contDiffAt_const.mul
        (Real.contDiff_cos.contDiffAt.comp _ (harc_at.div_const 8)))).div_const Λ_d)
    have hsc_ne : 1 - (ε + η * Real.cos ((8 * Real.arcsin (-((euc4ToEuc2Prod y).2 0) / (8 * η))) / 8)) / Λ_d ≠ 0 := by
      have hcle := (abs_le.mp (Real.abs_cos_le_one ((8 * Real.arcsin (-((euc4ToEuc2Prod y).2 0) / (8 * η))) / 8))).2
      have : (ε + η * Real.cos ((8 * Real.arcsin (-((euc4ToEuc2Prod y).2 0) / (8 * η))) / 8)) / Λ_d < 1 / 2 := by
        rw [div_lt_iff₀ hΛ0]; nlinarith
      linarith
    have hw2_at : ContDiffAt ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![2 * (euc4ToEuc2Prod q).2 1,
        8 * Real.arcsin (-((euc4ToEuc2Prod q).2 0) / (8 * η))] : Euc2)) y := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      · exact harc_at
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y
      (((hcos_at.inv hsc_ne).neg.smul euc4FstCLM.contDiff.contDiffAt).prodMk hw2_at)
  have hLeft : (dualCapPullbackInv4D ε η Λ_d ∘ dualCapPullback4D ε η Λ_d) =ᶠ[𝓝 z] id := by
    have hO : IsOpen {q : Euc4 | |(euc4ToEuc2Prod q).2 1| < 2} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const
    filter_upwards [hO.mem_nhds hw1] with q hq
    exact dualCapPullback4D_leftInv hε0 hη0 hΛ0 hsm hq
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hG_cd.differentiableAt (by simp)) hF, fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ (dualCapPullback4D ε η Λ_d) z) := fun u v huv => by
    have ha (x : Euc4) : fderiv ℝ (dualCapPullbackInv4D ε η Λ_d) y (fderiv ℝ (dualCapPullback4D ε η Λ_d) z x) = x :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

lemma dualCapPullback4D_matches_basisA (side : Bool) {ε η Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hΛ0 : 0 < Λ_d) (hΛ1 : Λ_d ≤ 1 / 2) (hsm : ε + η < Λ_d / 2)
    (p : attachingRegion) :
    extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1))) =
      extTorusMap4D side ε η 0 (torusBasisAMap p) := by
  have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hw0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hw1 : |(p.1.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  set c1 : ℝ := Real.cos ((p.1.2 : Euc2) 1 / 8)
  set s1 : ℝ := Real.sin ((p.1.2 : Euc2) 1 / 8)
  have hc1_le : |c1| ≤ 1 := Real.abs_cos_le_one _
  have hsc_pos : 0 < 1 - (ε + η * c1) / Λ_d := by
    have : (ε + η * c1) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛ0]; nlinarith [(abs_le.mp hc1_le).2]
    linarith
  have hψ_fst : (euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1))).1 =
      -(1 - (ε + η * c1) / Λ_d) • (p.1.1 : Euc2) := by
    simp [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, c1]
  have hψ_snd : (euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1))).2 =
      WithLp.toLp 2 ![-8 * η * s1, (p.1.2 : Euc2) 0 / 2] := by
    simp [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, s1]
  have hψ_norm : ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1))).1‖ =
      1 - (ε + η * c1) / Λ_d := by
    rw [hψ_fst, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos, hu1, mul_one]
  have hrad_col : 1 - Λ_d * (1 - ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1))).1‖) =
      1 - (ε + η * c1) := by
    rw [hψ_norm]; field_simp [hΛ0.ne']; ring
  have hrad_col_pos : 0 < 1 - (ε + η * c1) := by nlinarith [(abs_le.mp hc1_le).2]
  have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1)))).1‖ =
      1 - (ε + η * c1) := by
    rw [collarLinMap_norm_fst (by linarith) (by rw [hrad_col]; exact hrad_col_pos), hrad_col]
  have hcol_dir : ‖(euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1)))).1‖⁻¹ •
      (euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1)))).1 = -(p.1.1 : Euc2) := by
    rw [hcol_norm]; unfold collarLinMap; dsimp only
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hrad_col, hψ_norm, hψ_fst, smul_smul, smul_smul]
    have hneg : (1 - (ε + η * c1))⁻¹ * ((1 - (ε + η * c1)) * (1 - (ε + η * c1) / Λ_d)⁻¹) *
        -(1 - (ε + η * c1) / Λ_d) = -1 := by
      field_simp [hrad_col_pos.ne', hsc_pos.ne', show Λ_d - (ε + η * c1) ≠ 0 by nlinarith [(abs_le.mp hc1_le).2]]
    rw [hneg, neg_one_smul]
  have hcol_snd : (euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1)))).2 =
      WithLp.toLp 2 ![-8 * η * s1, (p.1.2 : Euc2) 0 / 2] := by
    rw [collarLinMap_snd, hψ_snd]
  -- Evaluate `extTorusMap4D side ε η 0 (torusBasisAMap p)`:
  have hφ_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hinvA := torusThickInv_leftInverse hu1 hφ_norm hv_norm.le
  have hA_th : torusThickInvTheta (torusBasisAMap p) = (p.1.1 : Euc2) := hinvA.1
  have hA_ph : torusThickInvPhi (torusBasisAMap p) = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 := hinvA.2.1
  have hA_v : torusThickInvV (torusBasisAMap p) = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0 := hinvA.2.2
  have hAv0 : (torusThickInvV (torusBasisAMap p)) 0 = c1 := by
    rw [hA_v, rotAngle2D_torusBaseE0]; simp only [Matrix.cons_val_zero, c1]; congr 1; ring
  have hAv1 : (torusThickInvV (torusBasisAMap p)) 1 = s1 := by
    rw [hA_v, rotAngle2D_torusBaseE0]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, s1]; congr 1; ring
  have hchc : circleHalfCompress (torusThickInvPhi (torusBasisAMap p)) =
      rotAngle2D ((p.1.2 : Euc2) 0 / 16) torusAntiE0 := by
    rw [hA_ph, show (1 / 8 : ℝ) * (p.1.2 : Euc2) 0 = (p.1.2 : Euc2) 0 / 8 by ring,
      circleHalfCompress_rotAngle_half (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)]
    congr 1; ring
  have hr_eq : 2 - (1 - (ε + η * c1)) = 1 + ε + η * c1 := by ring
  have hneg_anti : ∀ t : ℝ, -(rotAngle2D t torusAntiE0) = rotAngle2D t torusBaseE0 := fun t => by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp
  unfold extBasisModel4D extTorusMap4D; dsimp only
  rw [hcol_dir, hcol_norm, hcol_snd, hA_th, hAv0, hAv1, hchc, hr_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
    show -8 * η * s1 / 8 = -(η * s1) by ring,
    show (p.1.2 : Euc2) 0 / 2 / 8 = (p.1.2 : Euc2) 0 / 16 by ring]
  cases side
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_smul, ← smul_neg, hneg_anti]

/-- On `‖u‖ < 1, ‖w‖ ≤ 1`, the standardized collar point `extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (u, w)))`
has normal radius strictly greater than `1 + ε + η * v_m 0` for EVERY `z` with `‖torusThickInvV z‖ ≤ 1`
having the same fixed angle! Hence `K_A`'s open interior misses `P₂.thickening` completely! -/
lemma dualCapPullback4D_collar_avoids_extTorus (side : Bool) {ε η Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hΛ0 : 0 < Λ_d) (hΛ1 : Λ_d ≤ 1 / 2)
    (hsm : ε + 2 * η < Λ_d / 2)
    {p : StandardHandle} (hp_open : (p.1 : Euc2) ∈ OpenD2)
    (hp_col : 1 / 2 < ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p))).1‖)
    {z : Euc4} (hz_dom : z ∈ torusThickOpenDom) (hz_v : ‖torusThickInvV z‖ ≤ 1) :
    extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p))) ≠
      extTorusMap4D side ε η 0 z := by
  intro hEq
  have hu_lt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_open
  have hw0 : |(p.2 : Euc2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hw1 : |(p.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
  set c1 : ℝ := Real.cos ((p.2 : Euc2) 1 / 8)
  set s1 : ℝ := Real.sin ((p.2 : Euc2) 1 / 8)
  have hc1_le : |c1| ≤ 1 := Real.abs_cos_le_one _
  have hc1_pos : 0 < c1 := basisNormalRect_cos_pos (by linarith)
  have hsc_pos : 0 < 1 - (ε + η * c1) / Λ_d := by
    have : (ε + η * c1) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛ0]; nlinarith [(abs_le.mp hc1_le).2]
    linarith
  have hψ_fst : (euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p))).1 =
      -(1 - (ε + η * c1) / Λ_d) • (p.1 : Euc2) := by
    simp [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, c1]
  have hψ_norm : ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p))).1‖ =
      (1 - (ε + η * c1) / Λ_d) * ‖(p.1 : Euc2)‖ := by
    rw [hψ_fst, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos]
  have hψ_le1 : ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 p))).1‖ ≤ 1 := by
    rw [hψ_norm]
    have h1 : 1 - (ε + η * c1) / Λ_d ≤ 1 := by
      have : 0 ≤ (ε + η * c1) / Λ_d := div_nonneg (by nlinarith) hΛ0.le; linarith
    nlinarith [norm_nonneg (p.1 : Euc2)]
  have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p)))).1‖ =
      1 - Λ_d * (1 - (1 - (ε + η * c1) / Λ_d) * ‖(p.1 : Euc2)‖) := by
    rw [collarLinMap_norm_fst (by linarith) (by nlinarith), hψ_norm]
  have hcol_dom : collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p)) ∈ extBasisDom := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcol_norm]; nlinarith [hψ_norm]
    · rw [hcol_norm]; nlinarith [hψ_norm, hψ_le1]
    · rw [collarLinMap_snd]
      simp only [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero]
      have hs_le : |s1| ≤ 1 := Real.abs_sin_le_one _
      rw [show -8 * η * Real.sin ((p.2 : Euc2) 1 / 8) = -(8 * η) * s1 by dsimp only [s1]; ring,
        abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 8 * η)]
      nlinarith
    · rw [collarLinMap_snd]
      simp only [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hLHS := extBasisModel4D_torusInv (!side) hcol_dom
  have hRHS := extTorusMap4D_torusInv side (θ_shift := 0) hε0 hη0 hηε (by linarith) ⟨hz_dom, show ‖torusThickInvV z‖ < 3 / 2 by linarith⟩
  -- Match the fixed-angle coordinate to get `-(η * s1) = -(η * (torusThickInvV z) 1)`, i.e. `v_m 1 = s1`:
  have hang_eq : rotAngle2D (-(η * s1)) torusAntiE0 =
      rotAngle2D (-(η * (torusThickInvV z) 1)) torusAntiE0 := by
    have hcross : (if !side then torusThickInvTheta (extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p))))
        else torusThickInvPhi (extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p))))) =
        rotAngle2D (-(η * s1)) torusAntiE0 := by
      rw [hLHS.2.1, hLHS.2.2.1, collarLinMap_snd]
      simp only [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        Matrix.cons_val_zero, show -8 * η * Real.sin ((p.2 : Euc2) 1 / 8) / 8 = -(η * s1) by dsimp only [s1]; ring]
      cases side <;> rfl
    have hfix : (if !side then torusThickInvTheta (extTorusMap4D side ε η 0 z)
        else torusThickInvPhi (extTorusMap4D side ε η 0 z)) =
        rotAngle2D (-(η * (torusThickInvV z) 1)) torusAntiE0 := by
      rw [hRHS.2.1, hRHS.2.2.1]; simp only [zero_sub]; cases side <;> rfl
    rw [← hcross, ← hfix, hEq]
  have hs1_lt : |-(η * s1)| < Real.pi := by
    rw [abs_neg, abs_mul, abs_of_pos hη0]
    have hs_le : |s1| ≤ 1 := Real.abs_sin_le_one _
    nlinarith only [hs_le, hη0, hηε, hsm, hΛ1, Real.two_le_pi]
  have hv1_lt : |-(η * (torusThickInvV z) 1)| < Real.pi := by
    rw [abs_neg, abs_mul, abs_of_pos hη0]
    have h1 : |(torusThickInvV z) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) (1 : Fin 2)).trans hz_v
    nlinarith only [h1, hη0, hηε, hsm, hΛ1, Real.two_le_pi]
  have hvm1_eq : (torusThickInvV z) 1 = s1 := by
    have htu := congrArg torusUnitAngle hang_eq
    rw [torusUnitAngle_rotAngle2D hs1_lt, torusUnitAngle_rotAngle2D hv1_lt] at htu
    nlinarith only [htu, hη0]
  -- Compare `‖torusThickInvV‖` on both sides: LHS > 1 + ε + η * c1 ≥ 1 + ε + η * v_m 0 = RHS!
  have hvm0_le : (torusThickInvV z) 0 ≤ c1 := by
    have hsq := euc2_norm_sq_expand (torusThickInvV z)
    have hcs := Real.cos_sq_add_sin_sq ((p.2 : Euc2) 1 / 8)
    rw [hvm1_eq] at hsq
    have hle1 : (torusThickInvV z) 0 ^ 2 + s1 ^ 2 ≤ 1 := by nlinarith only [hsq, hz_v, norm_nonneg (torusThickInvV z)]
    have h0sq : (torusThickInvV z) 0 ^ 2 ≤ c1 ^ 2 := by
      have hcs' : c1 ^ 2 + s1 ^ 2 = 1 := hcs
      nlinarith only [hle1, hcs']
    nlinarith only [h0sq, hc1_pos]
  have hvn_eq : 2 - ‖(euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p)))).1‖ =
      1 + ε + η * (torusThickInvV z) 0 := by
    rw [← hLHS.2.2.2.2, hEq, hRHS.2.2.2.2.1]
  rw [hcol_norm] at hvn_eq
  have h1 : 2 - (1 - Λ_d * (1 - (1 - (ε + η * c1) / Λ_d) * ‖(p.1 : Euc2)‖)) =
      1 + ε + η * c1 + (Λ_d - (ε + η * c1)) * (1 - ‖(p.1 : Euc2)‖) := by
    field_simp [hΛ0.ne']; ring
  rw [h1] at hvn_eq
  have hdiff_pos : 0 < (Λ_d - (ε + η * c1)) * (1 - ‖(p.1 : Euc2)‖) :=
    mul_pos (by nlinarith only [(abs_le.mp hc1_le).2, hε0, hη0, hsm]) (by linarith only [hu_lt])
  nlinarith only [hvn_eq, hdiff_pos, hvm0_le, hη0]

/-- On `v = 0` (`D_merid.core`), `extTorusMap4D side ε η 0 (torusChordMap ((1/64) • q, 0))` has
`‖v‖ = 1 + ε`, while `K_A.core u` (`w = 0`, collar `1 - δ_d/4 ≤ ‖u'‖`) has `‖v‖ ≥ 1 + ε + η > 1 + ε`! -/
lemma dualCapPullback4D_core_collar_avoids_merid (side : Bool) {ε η Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hΛ0 : 0 < Λ_d) (hΛ1 : Λ_d ≤ 1 / 2)
    (hsm : ε + 2 * η < Λ_d / 2)
    {u : ClosedD2} (hu_col : 1 / 2 < ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)))).1‖)
    {q : ClosedD2} :
    extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)))) ≠
      extTorusMap4D side ε η 0 (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))) := by
  intro hEq
  have hq0 : |(1 / 64 : ℝ) * (q : Euc2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 0).trans (mem_closedBall_zero_iff.mp q.2)
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (q : Euc2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 1).trans (mem_closedBall_zero_iff.mp q.2)
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hch_inv := extTorus_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1) (by simp : ‖(0 : Euc2)‖ < 2)
  have hch_eq : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0)) =
      torusThickMap (chordS1 ((1 / 64 : ℝ) * (q : Euc2) 0)) (chordS1 ((1 / 64 : ℝ) * (q : Euc2) 1)) 0 := by
    simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hch_dom : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0)) ∈ extTorusDom := by
    rw [hch_eq]; exact ⟨hch_inv.1, by change ‖torusThickInvV _‖ < 3 / 2; rw [hch_inv.2.2.2]; norm_num⟩
  have hRHS := extTorusMap4D_torusInv side (θ_shift := 0) hε0 hη0 hηε (by linarith) hch_dom
  have hRHS_vn : ‖torusThickInvV (extTorusMap4D side ε η 0
      (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))))‖ = 1 + ε := by
    rw [hRHS.2.2.2.2.1, hch_eq, hch_inv.2.2.2]; simp
  set z0 := handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hsc_pos : 0 < 1 - (ε + η) / Λ_d := by
    have : (ε + η) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛ0]; linarith
    linarith
  have hψ_norm : ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d z0)).1‖ = (1 - (ε + η) / Λ_d) * ‖(u : Euc2)‖ := by
    simp only [z0, dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      PiLp.zero_apply, zero_div, Real.cos_zero, mul_one, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hsc_pos]
  have hψ_le1 : ‖(euc4ToEuc2Prod (dualCapPullback4D ε η Λ_d z0)).1‖ ≤ 1 := by
    rw [hψ_norm]
    have hpos : 0 ≤ (ε + η) / Λ_d := by positivity
    have h1 : 1 - (ε + η) / Λ_d ≤ 1 := by linarith only [hpos]
    nlinarith only [h1, hsc_pos, mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc2)]
  have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d z0))).1‖ =
      1 - Λ_d * (1 - (1 - (ε + η) / Λ_d) * ‖(u : Euc2)‖) := by
    rw [collarLinMap_norm_fst (by linarith) (by nlinarith), hψ_norm]
  have hcol_dom : collarLinMap Λ_d (dualCapPullback4D ε η Λ_d z0) ∈ extBasisDom := by
    refine ⟨by rw [hcol_norm]; nlinarith [hψ_norm], by rw [hcol_norm]; nlinarith [hψ_norm, hψ_le1], ?_, ?_⟩
    · rw [collarLinMap_snd]; simp [z0, dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4]
    · rw [collarLinMap_snd]; simp [z0, dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4]
  have hLHS := extBasisModel4D_torusInv (!side) hcol_dom
  have hvn_eq : 2 - ‖(euc4ToEuc2Prod (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d z0))).1‖ = 1 + ε := by
    rw [← hLHS.2.2.2.2, hEq, hRHS_vn]
  rw [hcol_norm] at hvn_eq
  have h1 : 2 - (1 - Λ_d * (1 - (1 - (ε + η) / Λ_d) * ‖(u : Euc2)‖)) =
      1 + ε + η + (Λ_d - (ε + η)) * (1 - ‖(u : Euc2)‖) := by
    field_simp [hΛ0.ne']; ring
  rw [h1] at hvn_eq
  have hnn : 0 ≤ (Λ_d - (ε + η)) * (1 - ‖(u : Euc2)‖) :=
    mul_nonneg (by linarith) (by linarith [mem_closedBall_zero_iff.mp u.2])
  linarith

/-- On `P₂.thickening` (`genusOneModelStage_A3.toThickened.thickening`), `extTorusMap4D side ε η 0`
NEVER hits `extBasisModel4D side (collarLinMap Λ_s (u, 0))` (the zero-sheet collar of `D_self`)! -/
lemma extTorusMap4D_stage_avoids_selfCollar (side : Bool) {ε η Λ_s : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hΛ0 : 0 < Λ_s) (hΛ1 : Λ_s ≤ 1 / 2)
    {u : ClosedD2} (hu_lo : 1 / 2 < ‖(u : Euc2)‖)
    {z : Euc4} (hz : z ∈ genusOneModelStage_A3.toThickened.thickening) :
    extTorusMap4D side ε η 0 z ≠
      extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) := by
  intro hEq
  have hz_dom := genusOneModelStage_A3_subset_extTorusDom hz
  have hLHS := extTorusMap4D_torusInv side (θ_shift := 0) hε0 hη0 hηε hεhi ⟨hz_dom.1,
    show ‖torusThickInvV z‖ < 3 / 2 by linarith [show ‖torusThickInvV z‖ ≤ 1 from hz_dom.2]⟩
  set z0 := handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hu_le : ‖(u : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
  have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_s z0)).1‖ = 1 - Λ_s * (1 - ‖(u : Euc2)‖) := by
    rw [collarLinMap_norm_fst (by simpa [z0, euc4ToEuc2Prod_handleToEuc4] using (show 0 < ‖(u : Euc2)‖ by linarith))
      (by simp only [z0, euc4ToEuc2Prod_handleToEuc4]; nlinarith)]
    simp [z0, euc4ToEuc2Prod_handleToEuc4]
  have hcol_dom : collarLinMap Λ_s z0 ∈ extBasisDom := by
    refine ⟨by rw [hcol_norm]; nlinarith, by rw [hcol_norm]; nlinarith, ?_, ?_⟩
    · rw [collarLinMap_snd]; simp [z0, euc4ToEuc2Prod_handleToEuc4]
    · rw [collarLinMap_snd]; simp [z0, euc4ToEuc2Prod_handleToEuc4]
  have hRHS := extBasisModel4D_torusInv side hcol_dom
  -- 1. Extract `torusThickInvTheta z = torusBaseE0` from matching the cross-angle `torusAntiE0`:
  have hθ_eq : torusThickInvTheta z = torusBaseE0 := by
    have h1 : -(torusThickInvTheta z) = torusAntiE0 := by
      have hL : (if side then torusThickInvTheta (extTorusMap4D side ε η 0 z)
          else torusThickInvPhi (extTorusMap4D side ε η 0 z)) = -(torusThickInvTheta z) := by
        rw [hLHS.2.1, hLHS.2.2.1]; cases side <;> rfl
      have hR : (if side then torusThickInvTheta (extBasisModel4D side (collarLinMap Λ_s z0))
          else torusThickInvPhi (extBasisModel4D side (collarLinMap Λ_s z0))) = torusAntiE0 := by
        rw [hRHS.2.1, hRHS.2.2.1, collarLinMap_snd]
        simp only [z0, euc4ToEuc2Prod_handleToEuc4, PiLp.zero_apply, zero_div, rotAngle2D_zero]
        cases side <;> rfl
      rw [← hL, ← hR, hEq]
    have hanti : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
    rw [← neg_neg (torusThickInvTheta z), h1, hanti]
  -- 2. Extract `torusThickInvPhi z = torusBaseE0` from matching the unit vector of `v`:
  have hφ_eq : torusThickInvPhi z = torusBaseE0 := by
    have hv_eq := congrArg torusThickInvV hEq
    rw [hLHS.2.2.2.1, hRHS.2.2.2.1, collarLinMap_snd] at hv_eq
    simp only [z0, euc4ToEuc2Prod_handleToEuc4, PiLp.zero_apply, zero_div, rotAngle2D_zero] at hv_eq
    have hvn_eq : 1 + ε + η * (torusThickInvV z) 0 = 2 - ‖(euc4ToEuc2Prod (collarLinMap Λ_s z0)).1‖ := by
      rw [← hLHS.2.2.2.2.1, ← hRHS.2.2.2.2, hEq]
    have hrad_pos : 0 < 1 + ε + η * (torusThickInvV z) 0 := by linarith [hLHS.2.2.2.2.2.1]
    have hchc_eq : circleHalfCompress (torusThickInvPhi z) = torusBaseE0 := by
      rw [← hvn_eq] at hv_eq
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv_eq
        exact smul_right_injective Euc2 hrad_pos.ne' hv_eq
      · simp only [↓reduceIte, neg_smul] at hv_eq
        have hanti : torusAntiE0 = -torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
        rw [hanti, smul_neg] at hv_eq
        exact smul_right_injective Euc2 hrad_pos.ne' (neg_injective hv_eq)
    have hφ1 := (torusThickInv_unit_on_dom hz_dom.1).2
    have hbase1 : ‖torusBaseE0‖ = 1 := norm_torusBaseE0
    rw [← circleHalfCompress_leftInv hφ1, hchc_eq, circleHalfCompressInv_eq_self hbase1 (by simp [torusBaseE0])]
  -- 3. Contradiction: no point of `genusOneModelStage_A3.toThickened.thickening` has `(θ, φ) = (e₀, e₀)`!
  rcases hz with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hU
  · have hp16 : (1 / 16 : ℝ) ≤ ‖(p.1 : Euc2)‖ := by
      simpa [puncturedDiscBase, punctureCenter_one_zero_A3, punctureRadius_one_A3] using hp 0
    have hq_norm : ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ = (1 / 64 : ℝ) / ‖(p.1 : Euc2)‖ :=
      genusOneBaseA3_norm p
    have hq_pos : 0 < ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ := by
      rw [hq_norm]; exact div_pos (by norm_num) (by linarith)
    have hq_le1 : ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ ≤ 1 := by
      rw [hq_norm, div_le_one (by linarith)]; linarith
    have hq0 : |(euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 0| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 (0 : Fin 2)).trans hq_le1).trans (by norm_num)
    have hq1 : |(euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 1| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 (1 : Fin 2)).trans hq_le1).trans (by norm_num)
    have hinv := extTorus_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1)
      (by linarith [mem_closedBall_zero_iff.mp p.2.2] : ‖(p.2 : Euc2)‖ < 2)
    have heq : genusOneBaseMapA3 (handleToEuc4 p) =
        torusThickMap (chordS1 ((euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 0))
          (chordS1 ((euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 1)) (p.2 : Euc2) := by
      change torusChordMap (invertBaseA3 (handleToEuc4 p)) = _
      unfold torusChordMap; congr 1
      simp [invertBaseA3, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [heq, hinv.2.1] at hθ_eq
    rw [heq, hinv.2.2.1] at hφ_eq
    have hsq0 : ((euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 0) ^ 2 = 0 := by
      rw [← norm_sq_chordS1_sub_e0 hq0, hθ_eq, sub_self, norm_zero, zero_pow two_ne_zero]
    have hsq1 : ((euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1 1) ^ 2 = 0 := by
      rw [← norm_sq_chordS1_sub_e0 hq1, hφ_eq, sub_self, norm_zero, zero_pow two_ne_zero]
    have hnsq := euc2_norm_sq_expand (euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1
    change 0 < ‖(euc4ToEuc2Prod (invertBaseA3 (handleToEuc4 p))).1‖ at hq_pos
    nlinarith
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hdist, -⟩, rfl⟩, rfl⟩
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    dsimp only [id] at hθ_eq hφ_eq
    rw [hinv.1] at hθ_eq; rw [hinv.2.1] at hφ_eq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 at hdist
    rw [hθ_eq, hφ_eq, sub_self, norm_zero] at hdist; norm_num at hdist

set_option maxHeartbeats 800000 in
/-- Unique transverse intersection of `D_merid`'s model core with `D_self`'s standardized collar:
in Euclidean torus coordinates, `extTorusMap4D side ε η 0 (torusChordMap ((1/64) • q, 0))` equals
`extBasisModel4D side (collarLinMap Λ_s (u, 0))` iff `q = 0` and `u = (1 - ε / Λ_s) • torusAntiE0`,
and the two 2D core maps are manifold-transverse there! -/
lemma extMerid_unique_transverse_self (side : Bool) {ε η Λ_s : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hΛ0 : 0 < Λ_s) (hΛ1 : Λ_s ≤ 1 / 2) (hεΛ : ε < Λ_s / 2) :
    let f_self : Euc2 → Euc4 := fun u =>
      extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, 0)))
    let f_merid : Euc2 → Euc4 := fun q =>
      extTorusMap4D side ε η 0 (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)))
    let u_hit : Euc2 := (1 - ε / Λ_s) • torusAntiE0
    (∀ u q : ClosedD2, 1 / 2 < ‖(u : Euc2)‖ →
      (f_self u.1 = f_merid q.1 ↔ u.1 = u_hit ∧ q.1 = 0)) ∧
    ((LinearMap.range (fderiv ℝ f_self u_hit).toLinearMap) ⊔
      (LinearMap.range (fderiv ℝ f_merid 0).toLinearMap) = ⊤) := by
  intro f_self f_merid u_hit
  have hu_hit_pos : 0 < 1 - ε / Λ_s := by
    have : ε / Λ_s < 1 / 2 := by rw [div_lt_iff₀ hΛ0]; linarith
    linarith
  have hu_hit_norm : ‖u_hit‖ = 1 - ε / Λ_s := by
    dsimp only [u_hit]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_hit_pos, norm_torusAntiE0, mul_one]
  have hcol_hit : collarLinMap Λ_s (euc2ProdToEuc4 (u_hit, 0)) = euc2ProdToEuc4 ((1 - ε) • torusAntiE0, 0) := by
    unfold collarLinMap; dsimp only
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm]
    congr 1; apply Prod.ext
    · dsimp only [u_hit]; rw [smul_smul]; congr 1
      field_simp [hΛ0.ne', hu_hit_pos.ne', show Λ_s - ε ≠ 0 by linarith]; ring
    · rfl
  have hchord_at : ∀ q : Euc2, ‖q‖ ≤ 2 →
      torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)) ∈ extTorusDom ∧
      torusThickInvTheta (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) = chordS1 ((1 / 64 : ℝ) * q 0) ∧
      torusThickInvPhi (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) = chordS1 ((1 / 64 : ℝ) * q 1) ∧
      torusThickInvV (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) = 0 := fun q hq => by
    have hq0 : |(1 / 64 : ℝ) * q 0| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hq1 : |(1 / 64 : ℝ) * q 1| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hinv := extTorus_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1) (by simp : ‖(0 : Euc2)‖ < 2)
    have heq : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)) =
        torusThickMap (chordS1 ((1 / 64 : ℝ) * q 0)) (chordS1 ((1 / 64 : ℝ) * q 1)) 0 := by
      simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [heq]; exact ⟨⟨hinv.1, by change ‖torusThickInvV _‖ < 3 / 2; rw [hinv.2.2.2]; norm_num⟩, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩
  have hhit_eq : f_self u_hit = f_merid 0 := by
    dsimp only [f_self, f_merid]
    rw [hcol_hit]
    have hch := hchord_at 0 (by simp)
    have h0_s1 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    have hchc0 : circleHalfCompress torusBaseE0 = torusBaseE0 :=
      circleHalfCompress_eq_self norm_torusBaseE0 (by simp [torusBaseE0])
    have hanti : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
    unfold extBasisModel4D extTorusMap4D; dsimp only
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hch.2.1, hch.2.2.1, hch.2.2.2]
    simp only [PiLp.zero_apply, mul_zero, add_zero, sub_zero, zero_div, rotAngle2D_zero, h0_s1, hchc0, hanti,
      norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 1 - ε by linarith), norm_torusAntiE0, mul_one,
      smul_smul, inv_mul_cancel₀ (show (1 - ε) ≠ 0 by linarith), one_smul, show 2 - (1 - ε) = 1 + ε by ring]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, neg_smul, ← smul_neg, hanti]
  constructor
  · intro u q hu_lo
    constructor
    · intro hEq
      have hch := hchord_at q.1 ((mem_closedBall_zero_iff.mp q.2).trans (by norm_num))
      have hR := extTorusMap4D_torusInv side (θ_shift := 0) hε0 hη0 hηε hεhi hch.1
      have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 (u.1, 0)))).1‖ =
          1 - Λ_s * (1 - ‖(u : Euc2)‖) := by
        rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show 0 < ‖(u : Euc2)‖ by linarith))
          (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [mem_closedBall_zero_iff.mp u.2])]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hcol_dom : collarLinMap Λ_s (euc2ProdToEuc4 (u.1, 0)) ∈ extBasisDom := by
        refine ⟨by rw [hcol_norm]; nlinarith [mem_closedBall_zero_iff.mp u.2],
          by rw [hcol_norm]; nlinarith [mem_closedBall_zero_iff.mp u.2], ?_, ?_⟩
        · rw [collarLinMap_snd]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [collarLinMap_snd]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hL := extBasisModel4D_torusInv side hcol_dom
      have hq0_le : |(1 / 64 : ℝ) * (q : Euc2) 0| ≤ 2 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 0).trans (mem_closedBall_zero_iff.mp q.2)
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hq1_le : |(1 / 64 : ℝ) * (q : Euc2) 1| ≤ 2 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 1).trans (mem_closedBall_zero_iff.mp q.2)
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      -- 1. `q 0 = 0` from matching `cross = -e₀` with `-chordS1 (q₀ / 64)`:
      have hq0_zero : (q : Euc2) 0 = 0 := by
        have h1 : torusAntiE0 = -(chordS1 ((1 / 64 : ℝ) * (q : Euc2) 0)) := by
          have hA : (if side then torusThickInvTheta (f_self u.1) else torusThickInvPhi (f_self u.1)) = torusAntiE0 := by
            dsimp only [f_self]; rw [hL.2.1, hL.2.2.1, collarLinMap_snd]
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, rotAngle2D_zero]
            cases side <;> rfl
          have hB : (if side then torusThickInvTheta (f_merid q.1) else torusThickInvPhi (f_merid q.1)) =
              -(chordS1 ((1 / 64 : ℝ) * (q : Euc2) 0)) := by
            dsimp only [f_merid]; rw [hR.2.1, hR.2.2.1, hch.2.1]; cases side <;> rfl
          rw [← hA, ← hB, hEq]
        have hch0 : chordS1 ((1 / 64 : ℝ) * (q : Euc2) 0) = torusBaseE0 := by
          have hanti : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
          rw [← neg_neg (chordS1 ((1 / 64 : ℝ) * (q : Euc2) 0)), ← h1, hanti]
        have hsq := norm_sq_chordS1_sub_e0 hq0_le
        rw [hch0, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
        nlinarith
      -- 2. `q 1 = 0` and `‖u‖ = 1 - ε / Λ_s` from matching `v`:
      have hvn : 2 - (1 - Λ_s * (1 - ‖(u : Euc2)‖)) = 1 + ε := by
        have h := congrArg (fun y => ‖torusThickInvV y‖) hEq
        dsimp only [f_self, f_merid] at h
        rw [hL.2.2.2.2, hcol_norm, hR.2.2.2.2.1, hch.2.2.2] at h; simpa using h
      have hu_norm : ‖(u : Euc2)‖ = 1 - ε / Λ_s := by field_simp [hΛ0.ne']; linarith
      have hq1_zero : (q : Euc2) 1 = 0 := by
        have hv_eq := congrArg torusThickInvV hEq
        dsimp only [f_self, f_merid] at hv_eq
        rw [hL.2.2.2.1, hR.2.2.2.1, hcol_norm, collarLinMap_snd, hch.2.2.1, hch.2.2.2] at hv_eq
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, rotAngle2D_zero,
          mul_zero, add_zero] at hv_eq
        have hch1_pos : 0 < (chordS1 ((1 / 64 : ℝ) * (q : Euc2) 1)) 0 := by
          simp only [chordS1, Matrix.cons_val_zero]
          have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 1).trans (mem_closedBall_zero_iff.mp q.2)
          have hsq : ((1 / 64 : ℝ) * (q : Euc2) 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
            rw [← sq_abs, abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (q.1 1)]
          linarith
        rw [circleHalfCompress_eq_self (norm_chordS1 hq1_le) hch1_pos, hvn] at hv_eq
        have hch1 : chordS1 ((1 / 64 : ℝ) * (q : Euc2) 1) = torusBaseE0 := by
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv_eq
            exact (smul_right_injective Euc2 (by linarith : (1 + ε) ≠ 0) hv_eq).symm
          · simp only [↓reduceIte, neg_smul] at hv_eq
            have hanti : torusAntiE0 = -torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
            rw [hanti, smul_neg] at hv_eq
            exact (smul_right_injective Euc2 (by linarith : (1 + ε) ≠ 0) (neg_injective hv_eq)).symm
        have hsq := norm_sq_chordS1_sub_e0 hq1_le
        rw [hch1, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
        nlinarith only [hsq]
      -- 3. `u = u_hit` from matching `dir` with `fixedAng = torusAntiE0`:
      have hu_dir : ‖(u : Euc2)‖⁻¹ • (u : Euc2) = torusAntiE0 := by
        have h1 : (if side then torusThickInvPhi (f_self u.1) else torusThickInvTheta (f_self u.1)) =
            ‖(u : Euc2)‖⁻¹ • (u : Euc2) := by
          dsimp only [f_self]; rw [hL.2.1, hL.2.2.1, hcol_norm]
          have hcol_d : ‖(euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 (u.1, 0)))).1‖⁻¹ •
              (euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 (u.1, 0)))).1 = ‖(u : Euc2)‖⁻¹ • (u : Euc2) := by
            rw [hcol_norm]; unfold collarLinMap; dsimp only
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [smul_smul, ← mul_assoc,
              inv_mul_cancel₀ (by nlinarith only [mem_closedBall_zero_iff.mp u.2, hΛ0, hΛ1, hu_lo] : (1 - Λ_s * (1 - ‖(u : Euc2)‖)) ≠ 0), one_mul]
          rw [← hcol_norm, hcol_d]; cases side <;> rfl
        have h2 : (if side then torusThickInvPhi (f_merid q.1) else torusThickInvTheta (f_merid q.1)) = torusAntiE0 := by
          dsimp only [f_merid]; rw [hR.2.1, hR.2.2.1, hch.2.2.2]
          simp only [PiLp.zero_apply, mul_zero, sub_zero, rotAngle2D_zero]; cases side <;> rfl
        rw [← h1, ← h2, hEq]
      refine ⟨?_, ?_⟩
      · dsimp only [u_hit]; rw [← hu_dir, ← hu_norm, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      · ext i; fin_cases i
        · exact hq0_zero
        · exact hq1_zero
    · rintro ⟨hu, hq⟩; rw [hu, hq]; exact hhit_eq
  · -- Transversality at `(u_hit, 0)`: pull back through the `C^∞` local diffeo `extBasisModelInv4D side`!
    set y0 := f_self u_hit
    have hcol_hit_dom : collarLinMap Λ_s (euc2ProdToEuc4 (u_hit, 0)) ∈ extBasisDom := by
      rw [hcol_hit]; refine ⟨?_, ?_, ?_, ?_⟩
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 1 - ε by linarith),
          norm_torusAntiE0]; linarith
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 1 - ε by linarith),
          norm_torusAntiE0]; linarith
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hG_cd : ContDiffAt ℝ ∞ (extBasisModelInv4D side) y0 :=
      contDiffAt_extBasisModelInv4D side hcol_hit_dom
    have hG_bij : Function.Bijective (fderiv ℝ (extBasisModelInv4D side) y0) := by
      have hF_bij := extBasisModel4D_bijective_fderiv side hcol_hit_dom
      have hLeft : (extBasisModelInv4D side ∘ extBasisModel4D side) =ᶠ[𝓝 (collarLinMap Λ_s (euc2ProdToEuc4 (u_hit, 0)))] id := by
        filter_upwards [isOpen_extBasisDom.mem_nhds hcol_hit_dom] with w hw
        exact extBasisModel4D_leftInv side hw
      have hfd := hLeft.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp (collarLinMap Λ_s (euc2ProdToEuc4 (u_hit, 0))) (hG_cd.differentiableAt (by simp))
        (((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hcol_hit_dom)).differentiableAt (by simp)),
        fderiv_id] at hfd
      have hsurj : Function.Surjective (fderiv ℝ (extBasisModelInv4D side) y0) := fun v =>
        ⟨fderiv ℝ (extBasisModel4D side) _ v, by
          have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hfd; simpa using this⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
    have hu_hit_fst_pos : (0 : ℝ) < ‖euc4FstCLM (euc2ProdToEuc4 (u_hit, 0))‖ := by
      change 0 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_hit, 0))).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm]; exact hu_hit_pos
    let L0_hit : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
    have hL0_hit_val : ∀ u : Euc2, L0_hit u = euc2ProdToEuc4 (u, 0) := fun _ => rfl
    -- Compute `g₁ := extBasisModelInv4D side ∘ f_self` near `u_hit` and `g₂ := extBasisModelInv4D side ∘ f_merid` near `0`:
    have hg1_ev : (extBasisModelInv4D side ∘ f_self) =ᶠ[𝓝 u_hit] fun u => collarLinMap Λ_s (euc2ProdToEuc4 (u, 0)) := by
      have hcol_cont : ContinuousAt (collarLinMap Λ_s ∘ L0_hit) u_hit :=
        ContinuousAt.comp (g := collarLinMap Λ_s) (f := L0_hit)
          ((collarLinMap_contDiffOn Λ_s).contDiffAt
            ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hu_hit_fst_pos)).continuousAt
          L0_hit.continuous.continuousAt
      filter_upwards [hcol_cont.preimage_mem_nhds (isOpen_extBasisDom.mem_nhds hcol_hit_dom)] with u hu
      exact extBasisModel4D_leftInv side hu
    have hf1_diff : DifferentiableAt ℝ f_self u_hit := by
      have hcol_at : ContDiffAt ℝ ∞ (collarLinMap Λ_s ∘ L0_hit) u_hit :=
        ((collarLinMap_contDiffOn Λ_s).contDiffAt
          ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hu_hit_fst_pos)).comp u_hit
          L0_hit.contDiff.contDiffAt
      exact (((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hcol_hit_dom)).comp u_hit hcol_at).differentiableAt (by simp)
    have hf2_diff : DifferentiableAt ℝ f_merid 0 := by
      have hch_at : ContDiffAt ℝ ∞ (fun q : Euc2 => torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) 0 := by
        have haff : ContDiff ℝ ∞ (fun q : Euc2 => euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)) :=
          euc2ProdToEuc4CLM.contDiff.comp ((((1 / 64 : ℝ) • ContinuousLinearMap.id ℝ Euc2).contDiff).prodMk contDiff_const)
        exact (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds
          (by simp [chordDomA3, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))).comp 0 haff.contDiffAt
      exact (((contDiffOn_extTorusMap4D side ε η 0).contDiffAt
        (isOpen_extTorusDom.mem_nhds (hchord_at 0 (by simp)).1)).comp 0 hch_at).differentiableAt (by simp)
    -- Show `range (fderiv g₁ u_hit) = Euc2 × {0}` and `range (fderiv g₂ 0) = {0} × Euc2`!
    have hL1 : fderiv ℝ (extBasisModelInv4D side ∘ f_self) u_hit =
        (fderiv ℝ (extBasisModelInv4D side) y0).comp (fderiv ℝ f_self u_hit) :=
      fderiv_comp u_hit (hG_cd.differentiableAt (by simp)) hf1_diff
    have hL2 : fderiv ℝ (extBasisModelInv4D side ∘ f_merid) 0 =
        (fderiv ℝ (extBasisModelInv4D side) y0).comp (fderiv ℝ f_merid 0) := by
      have h := fderiv_comp (0 : Euc2) (hhit_eq ▸ hG_cd.differentiableAt (by simp)) hf2_diff
      simpa only [hhit_eq] using h
    -- Any `(v₁, 0)` lies in `range (fderiv g₁ u_hit)` because `collarLinMap Λ_s` has bijective fderiv and fixes `w = 0`:
    have hr1 : ∀ v₁ : Euc2, euc2ProdToEuc4 (v₁, 0) ∈ LinearMap.range (fderiv ℝ (extBasisModelInv4D side ∘ f_self) u_hit).toLinearMap := by
      intro v₁
      have hcbij := collarLinMap_bijective_fderiv hΛ0
        (z := euc2ProdToEuc4 (u_hit, 0)) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm] using hu_hit_pos)
        (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm]; field_simp [hΛ0.ne']; linarith)
      obtain ⟨w, hw⟩ := hcbij.2 (euc2ProdToEuc4 (v₁, 0))
      -- Since `collarLinMap Λ_s` fixes the second factor `euc4SndCLM`, `euc4SndCLM w = 0`:
      have hw2 : (euc4ToEuc2Prod w).2 = 0 := by
        have hcomp : (euc4SndCLM ∘ collarLinMap Λ_s) =ᶠ[𝓝 (euc2ProdToEuc4 (u_hit, 0))] euc4SndCLM :=
          Filter.Eventually.of_forall fun x => by change (euc4ToEuc2Prod (collarLinMap Λ_s x)).2 = _; exact collarLinMap_snd Λ_s x
        have hfd := hcomp.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp (euc2ProdToEuc4 (u_hit, 0)) euc4SndCLM.differentiableAt
          (((collarLinMap_contDiffOn Λ_s).contDiffAt
            ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hu_hit_fst_pos)).differentiableAt (by simp)),
          euc4SndCLM.fderiv, euc4SndCLM.fderiv] at hfd
        have hev := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w) hfd
        simp only [ContinuousLinearMap.comp_apply, hw] at hev
        change euc4SndCLM w = 0
        rw [← hev]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨(euc4ToEuc2Prod w).1, ?_⟩
      change fderiv ℝ (extBasisModelInv4D side ∘ f_self) u_hit (euc4ToEuc2Prod w).1 = euc2ProdToEuc4 (v₁, 0)
      rw [hg1_ev.fderiv_eq]
      let L0 : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.id ℝ Euc2 |>.prod 0)
      have hinc : (fun u : Euc2 => collarLinMap Λ_s (euc2ProdToEuc4 (u, 0))) = collarLinMap Λ_s ∘ L0 := rfl
      rw [hinc, fderiv_comp u_hit (((collarLinMap_contDiffOn Λ_s).contDiffAt
          ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hu_hit_fst_pos)).differentiableAt (by simp))
          L0.differentiableAt]
      have hlin : fderiv ℝ (⇑L0) u_hit (euc4ToEuc2Prod w).1 = w := by
        rw [L0.fderiv]
        change euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, 0) = w
        rw [← hw2, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [ContinuousLinearMap.comp_apply, hlin]
      exact hw
    -- Compute `g₂(q) = extBasisModelInv4D side (f_merid q)` explicitly near `0`:
    have hg2_ev : (extBasisModelInv4D side ∘ f_merid) =ᶠ[𝓝 (0 : Euc2)] fun q =>
        euc2ProdToEuc4 ((1 - ε) • torusAntiE0,
          WithLp.toLp 2 ![8 * torusUnitAngle (-(chordS1 ((1 / 64 : ℝ) * q 0))),
            8 * Real.arctan ((chordS1 ((1 / 64 : ℝ) * q 1)) 1 / (chordS1 ((1 / 64 : ℝ) * q 1)) 0)]) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc2) zero_lt_one] with q hq
      have hq1 : ‖q‖ ≤ 1 := (mem_ball_zero_iff.mp hq).le
      have hch := hchord_at q (by linarith)
      have hR := extTorusMap4D_torusInv side (θ_shift := 0) hε0 hη0 hηε hεhi hch.1
      have hq1_le : |(1 / 64 : ℝ) * q 1| ≤ 2 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq1
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hch1_pos : 0 < (chordS1 ((1 / 64 : ℝ) * q 1)) 0 := by
        simp only [chordS1, Matrix.cons_val_zero]
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq1
        have hsq : ((1 / 64 : ℝ) * q 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
          rw [← sq_abs, abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (q 1)]
        linarith
      change extBasisModelInv4D side (extTorusMap4D side ε η 0 (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)))) = _
      unfold extBasisModelInv4D; dsimp only
      rw [hR.2.2.2.2.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hch.2.1, hch.2.2.1, hch.2.2.2,
        circleHalfCompress_eq_self (norm_chordS1 hq1_le) hch1_pos]
      simp only [PiLp.zero_apply, mul_zero, add_zero, sub_zero, rotAngle2D_zero,
        show 2 - (1 + ε) = 1 - ε by ring]
      congr 1; apply Prod.ext
      · cases side <;> rfl
      · ext i; fin_cases i
        · cases side <;> rfl
        · change 8 * Real.arctan _ = 8 * Real.arctan _
          apply congrArg (fun t => 8 * Real.arctan t)
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact mul_div_mul_left _ _ (show (1 + ε) ≠ 0 by linarith)
          · simp only [↓reduceIte]
            exact mul_div_mul_left _ _ (show -(1 + ε) ≠ 0 by linarith)
    -- Show `fderiv (extBasisModelInv4D side ∘ f_merid) 0` sends `(q₀, q₁)` to `(0, ((1/8) q₀, (1/8) q₁))`:
    have hr2 : ∀ v₂ : Euc2, euc2ProdToEuc4 (0, v₂) ∈ LinearMap.range (fderiv ℝ (extBasisModelInv4D side ∘ f_merid) 0).toLinearMap := by
      intro v₂
      -- Compute directional derivatives along `e₀` and `e₁` via 1D `HasDerivAt`:
      have hd_s1_0 : HasDerivAt (fun t : ℝ => (chordS1 ((1 / 64 : ℝ) * t)) 0) 0 0 := by
        have hEq : (fun t : ℝ => (chordS1 ((1 / 64 : ℝ) * t)) 0) = fun t => 1 - ((1 / 64 : ℝ) * t) ^ 2 / 2 := by
          funext t; simp [chordS1]
        rw [hEq]
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 64 : ℝ)).pow 2
        have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h1.div_const 2)
        refine h2.congr_deriv ?_; simp
      have hd_s1_1 : HasDerivAt (fun t : ℝ => (chordS1 ((1 / 64 : ℝ) * t)) 1) (1 / 64) 0 := by
        have hEq : (fun t : ℝ => (chordS1 ((1 / 64 : ℝ) * t)) 1) =
            fun t => ((1 / 64 : ℝ) * t) * Real.sqrt (1 - ((1 / 64 : ℝ) * t) ^ 2 / 4) := by
          funext t; simp [chordS1]
        rw [hEq]
        have h1 : HasDerivAt (fun t : ℝ => (1 / 64 : ℝ) * t) (1 / 64) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 64 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - ((1 / 64 : ℝ) * t) ^ 2 / 4)) 0 0 := by
          have hin : HasDerivAt (fun t : ℝ => 1 - ((1 / 64 : ℝ) * t) ^ 2 / 4) 0 0 := by
            have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((h1.pow 2).div_const 4)
            refine this.congr_deriv ?_; simp
          simpa using hin.sqrt (by norm_num)
        have hm := h1.mul h2
        refine hm.congr_deriv ?_; norm_num
      have hd_w0 : HasDerivAt (fun t : ℝ => 8 * torusUnitAngle (-(chordS1 ((1 / 64 : ℝ) * t)))) (1 / 8) 0 := by
        have hEq : (fun t : ℝ => 8 * torusUnitAngle (-(chordS1 ((1 / 64 : ℝ) * t)))) =
            fun t => 16 * Real.arctan ((chordS1 ((1 / 64 : ℝ) * t)) 1 / (1 + (chordS1 ((1 / 64 : ℝ) * t)) 0)) := by
          funext t; unfold torusUnitAngle; simp only [PiLp.neg_apply, neg_neg, sub_neg_eq_add]; ring
        rw [hEq]
        have h00 : (chordS1 ((1 / 64 : ℝ) * 0)) 0 = 1 := by simp [chordS1]
        have h01 : (chordS1 ((1 / 64 : ℝ) * 0)) 1 = 0 := by simp [chordS1]
        have hdiv := hd_s1_1.div (hd_s1_0.const_add (1 : ℝ)) (by rw [h00]; norm_num)
        have harc := (Real.hasDerivAt_arctan _).comp 0 hdiv
        have hmul := harc.const_mul (16 : ℝ)
        refine hmul.congr_deriv ?_
        have h00' : (chordS1 0) 0 = 1 := by simpa using h00
        have h01' : (chordS1 0) 1 = 0 := by simpa using h01
        simp only [Pi.div_apply, mul_zero, h00', h01']; norm_num
      have hd_w1 : HasDerivAt (fun t : ℝ => 8 * Real.arctan ((chordS1 ((1 / 64 : ℝ) * t)) 1 / (chordS1 ((1 / 64 : ℝ) * t)) 0)) (1 / 8) 0 := by
        have h00 : (chordS1 ((1 / 64 : ℝ) * 0)) 0 = 1 := by simp [chordS1]
        have h01 : (chordS1 ((1 / 64 : ℝ) * 0)) 1 = 0 := by simp [chordS1]
        have hdiv := hd_s1_1.div hd_s1_0 (by rw [h00]; norm_num)
        have harc := (Real.hasDerivAt_arctan _).comp 0 hdiv
        have hmul := harc.const_mul (8 : ℝ)
        refine hmul.congr_deriv ?_
        have h00' : (chordS1 0) 0 = 1 := by simpa using h00
        have h01' : (chordS1 0) 1 = 0 := by simpa using h01
        simp only [Pi.div_apply, mul_zero, h00', h01']; norm_num
      have hg2_deriv : HasFDerivAt (extBasisModelInv4D side ∘ f_merid)
          (euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ Euc2))) 0 := by
        refine HasFDerivAt.congr_of_eventuallyEq ?_ hg2_ev
        have hproj0 : HasFDerivAt (fun q : Euc2 => q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        have hproj1 : HasFDerivAt (fun q : Euc2 => q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
        have hw0_fd : HasFDerivAt (fun q : Euc2 => 8 * torusUnitAngle (-(chordS1 ((1 / 64 : ℝ) * q 0))))
            ((1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
          have := hd_w0.hasFDerivAt.comp (0 : Euc2) hproj0
          refine this.congr_fderiv ?_; ext x; simp; ring
        have hw1_fd : HasFDerivAt (fun q : Euc2 => 8 * Real.arctan ((chordS1 ((1 / 64 : ℝ) * q 1)) 1 / (chordS1 ((1 / 64 : ℝ) * q 1)) 0))
            ((1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
          have := hd_w1.hasFDerivAt.comp (0 : Euc2) hproj1
          refine this.congr_fderiv ?_; ext x; simp; ring
        have hpi0 : HasFDerivAt (fun q : Euc2 =>
            ![8 * torusUnitAngle (-(chordS1 ((1 / 64 : ℝ) * q 0))),
              8 * Real.arctan ((chordS1 ((1 / 64 : ℝ) * q 1)) 1 / (chordS1 ((1 / 64 : ℝ) * q 1)) 0)])
            (ContinuousLinearMap.pi
              ![(1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
                (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]) 0 := by
          refine hasFDerivAt_pi.mpr fun i => ?_
          fin_cases i
          · exact hw0_fd
          · exact hw1_fd
        have hpi : HasFDerivAt (fun q : Euc2 => (WithLp.toLp 2
            ![8 * torusUnitAngle (-(chordS1 ((1 / 64 : ℝ) * q 0))),
              8 * Real.arctan ((chordS1 ((1 / 64 : ℝ) * q 1)) 1 / (chordS1 ((1 / 64 : ℝ) * q 1)) 0)] : Euc2))
            ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ Euc2) 0 := by
          have h1 := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp
            (0 : Euc2) hpi0
          refine h1.congr_fderiv ?_; ext x i; fin_cases i <;> simp
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp (0 : Euc2) ((hasFDerivAt_const _ (0 : Euc2)).prodMk hpi)
      refine ⟨(8 : ℝ) • v₂, ?_⟩
      change fderiv ℝ (extBasisModelInv4D side ∘ f_merid) 0 ((8 : ℝ) • v₂) = euc2ProdToEuc4 (0, v₂)
      rw [hg2_deriv.fderiv]
      change euc2ProdToEuc4 (0, (1 / 8 : ℝ) • ((8 : ℝ) • v₂)) = euc2ProdToEuc4 (0, v₂)
      rw [smul_smul]; norm_num
    -- Combine `hr1` and `hr2` and apply `(fderiv (extBasisModelInv4D side) y0)⁻¹`:
    rw [eq_top_iff]; intro v _
    let w := fderiv ℝ (extBasisModelInv4D side) y0 v
    obtain ⟨u1, hu1⟩ := hr1 (euc4ToEuc2Prod w).1
    obtain ⟨u2, hu2⟩ := hr2 (euc4ToEuc2Prod w).2
    have hsum : fderiv ℝ (extBasisModelInv4D side) y0 (fderiv ℝ f_self u_hit u1 + fderiv ℝ f_merid 0 u2) =
        fderiv ℝ (extBasisModelInv4D side) y0 v := by
      rw [map_add]
      have h1 : fderiv ℝ (extBasisModelInv4D side) y0 (fderiv ℝ f_self u_hit u1) =
          euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, 0) := by
        simpa [hL1] using hu1
      have h2 : fderiv ℝ (extBasisModelInv4D side) y0 (fderiv ℝ f_merid 0 u2) =
          euc2ProdToEuc4 (0, (euc4ToEuc2Prod w).2) := by
        simpa [hL2] using hu2
      rw [h1, h2]
      change euc2ProdToEuc4CLM ((euc4ToEuc2Prod w).1, 0) + euc2ProdToEuc4CLM (0, (euc4ToEuc2Prod w).2) = w
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hv_eq := hG_bij.1 hsum
    rw [← hv_eq]
    exact Submodule.add_mem_sup ⟨u1, rfl⟩ ⟨u2, rfl⟩

end DualCapAndMeridian

/-! ## Part 4 — Exterior Torus Open Chart & Complete Stage Package (`exists_exterior_torus_stage_ST`) -/

section ExteriorTorusStage

/-- Construct an `OpenChart4D_A4 M` pushing `extTorusDom` through `S.torusMap j ∘ extTorusMap4D side ε η θ_shift`
whenever `extTorusMap4D side ε η θ_shift` maps `extTorusDom` into an injective open neighborhood `W_tor` of
`modelPuncturedTorus4D`. -/
def extTorusOpenChart_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor) (hWtor_dom : W_tor ⊆ S.torusOpenDom j)
    (hWtor_inj : Set.InjOn (S.torusMap j) W_tor)
    {ε η θ_shift : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) :
    OpenChart4D_A4 M where
  map := S.torusMap j ∘ extTorusMap4D side ε η θ_shift
  dom := extTorusDom ∩ extTorusMap4D side ε η θ_shift ⁻¹' W_tor
  isOpen_dom := (contDiffOn_extTorusMap4D side ε η θ_shift).continuousOn.isOpen_inter_preimage
    isOpen_extTorusDom hWtor_open
  smooth_on := ((S.contMDiffOn_torusMap j).mono hWtor_dom).comp
    ((contDiffOn_extTorusMap4D side ε η θ_shift).contMDiffOn.mono inter_subset_left) inter_subset_right
  regular := fun z hz => by
    let c := chartAt Euc4 (S.torusMap j (extTorusMap4D side ε η θ_shift z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.torusMap j (extTorusMap4D side ε η θ_shift z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (extTorusMap4D side ε η θ_shift z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds (hWtor_dom hz.2))))
    have hMcd := (contDiffOn_extTorusMap4D side ε η θ_shift).contDiffAt (isOpen_extTorusDom.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ extTorusMap4D side ε η θ_shift) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ (hWtor_dom hz.2)).comp
      (extTorusMap4D_bijective_fderiv side hε0 hη0 hηε hεhi hθsh hz.1)
  injective := fun z₁ hz₁ z₂ hz₂ hEq =>
    extTorusMap4D_injOn side hε0 hη0 hηε hεhi hθsh hz₁.1 hz₂.1 (hWtor_inj hz₁.2 hz₂.2 hEq)

set_option maxHeartbeats 2400000 in
/-- **Exterior Linking Torus Stage Package (`exists_exterior_torus_stage_ST`)**:
Given a `SmoothModelSurfaceStage4D b`, handle `j`, `side : Bool`, standardized dual caps
`(D_self, D_dual)` on `S.torusMap j`, and ANY open neighborhood `V_amb ⊇ S.torusMap j '' modelPuncturedTorus4D`
disjoint from `K`, constructs:
- `b_merid : FramedDiskBoundary M K`,
- `P₂ : SmoothModelSurfaceStage4D b_merid` (`genus = 1`),
- `D_merid : SmoothCap4D b_merid` (embedded!),
- `K_A : SmoothCap4D (P₂.toThickened.basisA 0)` (explicit pullback `D_dual ∘ dualCapPullback4D`),
with ALL exterior disjointness, single-transverse-hit, and double-point preservation properties! -/
theorem exists_exterior_torus_stage_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_self b_dual : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_dual : SmoothCap4D b_dual)
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hself_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hdual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))))
    (hself_disj : Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hdual_disj : Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (b_merid : FramedDiskBoundary M K) (P₂ : SmoothModelSurfaceStage4D b_merid)
      (D_merid : SmoothCap4D b_merid) (K_A : SmoothCap4D (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩))
      (ε η : ℝ),
      P₂.toThickened.genus = 1 ∧
      0 < ε ∧ 0 < η ∧ 2 * η ≤ ε ∧ ε + 2 * η < 1 / 16 ∧
      (∀ z ∈ genusOneModelStage_A3.toThickened.thickening,
        S.torusMap j (extTorusMap4D side ε η 0 z) ∈ P₂.toThickened.thickening) ∧
      (∀ p : attachingRegion,
        (P₂.toThickened.basisB ⟨0, P₂.genus_pos⟩).map p =
          S.torusMap j (extTorusMap4D side ε η 0 (torusBasisBMap p))) ∧
      P₂.toThickened.thickening ⊆ V_amb \ S.toThickened.thickening ∧
      Set.range D_merid.disc.framing ⊆ V_amb \ S.toThickened.thickening ∧
      Function.Injective D_merid.disc.framing ∧
      Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        P₂.toThickened.thickening ∧
      Disjoint P₂.toThickened.thickening (Set.range D_self.disc.core) ∧
      Disjoint (Set.range D_merid.disc.core) (Set.range K_A.disc.core) ∧
      Set.range K_A.disc.framing ⊆ Set.range D_dual.disc.framing ∧
      K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Disjoint (K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        P₂.toThickened.thickening ∧
      (∃ u_hit : ClosedD2, (u_hit : Euc2) ∈ OpenD2 ∧
        (∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
          u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 ∧
        (∀ orient : SmoothOrientation4D M,
          |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0| = 1)) ∧
      (∀ (orient : SmoothOrientation4D M) (x y : ClosedD2), x ≠ y →
        K_A.disc.core x = K_A.disc.core y →
        (∀ a b' : ClosedD2, a ≠ b' → D_dual.disc.core a = D_dual.disc.core b' →
          manifoldTransverseSign4D orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) a.1 b'.1 ≠ 0) →
        manifoldTransverseSign4D orient (discCoreMap4D K_A.disc) (discCoreMap4D K_A.disc) x.1 y.1 ≠ 0) ∧
      ({p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ K_A.disc.core p.1 = K_A.disc.core p.2}.Finite) ∧
      ((∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z) →
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          K_A.disc.core x = K_A.disc.core y → K_A.disc.core x ≠ K_A.disc.core z)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  -- Step 1: Compactness of `modelPuncturedTorus4D` and open injective `W_tor` avoiding `D_self(‖u‖ ≤ 1-δ_s/4)`,
  -- `D_dual(‖u‖ ≤ 1-δ_d/4)`, `S.baseMap`, and other handles!
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  -- Open injective `W_tor` around `modelPuncturedTorus4D` and `δ_tor > 0` thickening inside `W_tor`:
  obtain ⟨W_tor, _, hWtor_open, htor_Wtor, hWtor_dom, hWtor_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  obtain ⟨δ_tor, hδtor_pos, hδtor_sub⟩ := htor_cpt.exists_thickening_subset_open hWtor_open htor_Wtor
  have hExtBasis_in_Wtor : ∀ (side' : Bool) {Λ : ℝ} (_hΛ0 : 0 < Λ) (_hΛ1 : Λ ≤ 1 / 2)
      (q : StandardHandle), 1 / 2 < ‖(q.1 : Euc2)‖ → Λ * (1 - ‖(q.1 : Euc2)‖) < δ_tor →
      extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)) ∈ W_tor := by
    intro side' Λ hΛ0 hΛ1 q hq_lo hq_δ
    have hq_le : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ (handleToEuc4 q))).1‖ = 1 - Λ * (1 - ‖(q.1 : Euc2)‖) := by
      rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_handleToEuc4] using (show 0 < ‖(q.1 : Euc2)‖ by linarith))
        (by simp only [euc4ToEuc2Prod_handleToEuc4]; nlinarith)]
      simp [euc4ToEuc2Prod_handleToEuc4]
    have hw0_le : |(q.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2)
    have hw1_le : |(q.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 1).trans (mem_closedBall_zero_iff.mp q.2.2)
    have hcol_dom : collarLinMap Λ (handleToEuc4 q) ∈ extBasisDom := by
      refine ⟨by rw [hcol_norm]; nlinarith, by rw [hcol_norm]; nlinarith, ?_, ?_⟩
      · rw [collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; linarith
      · rw [collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; linarith
    obtain ⟨hdom, hθ, hφ, _, hvn⟩ := extBasisModel4D_torusInv side' hcol_dom
    obtain ⟨hθ1, hφ1⟩ := torusThickInv_unit_on_dom hdom
    set θ_o := torusThickInvTheta (extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)))
    set φ_o := torusThickInvPhi (extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)))
    set v_o := torusThickInvV (extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)))
    have hvo_norm : ‖v_o‖ = 1 + Λ * (1 - ‖(q.1 : Euc2)‖) := by
      dsimp only [v_o]; rw [hvn, hcol_norm]; ring
    have hvo_ge1 : 1 ≤ ‖v_o‖ := by rw [hvo_norm]; nlinarith
    set v₁ : Euc2 := ‖v_o‖⁻¹ • v_o
    have hv₁_norm : ‖v₁‖ = 1 := by
      dsimp only [v₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hcross_neg : (if side' then θ_o else φ_o) 0 ≤ -(1 / 2 : ℝ) := by
      have heq : (if side' then θ_o else φ_o) = rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0 := by
        rw [hθ, hφ, collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; cases side' <;> rfl
      rw [heq, rotAngle2D_torusAntiE0]; change -Real.cos ((q.2 : Euc2) 0 / 8) ≤ -(1 / 2 : ℝ)
      have ha : |((q.2 : Euc2) 0 / 8)| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hsq : ((q.2 : Euc2) 0 / 8) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((q.2 : Euc2) 0 / 8)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (q.2 : Euc2) 0 / 8)]
    have hbase_mem : torusThickMap θ_o φ_o v₁ ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨θ_o, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ_o, mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_norm.le⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖θ_o - torusBaseE0‖ ^ 2 + ‖φ_o - torusBaseE0‖ ^ 2
      have hdist : (3 / 2 : ℝ) ≤ ‖(if side' then θ_o else φ_o) - torusBaseE0‖ := by
        have h := PiLp.norm_apply_le ((if side' then θ_o else φ_o) - torusBaseE0) 0
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h
        have hc : (if side' then θ_o else φ_o) 0 - torusBaseE0 0 ≤ -(3 / 2 : ℝ) := by
          simp [torusBaseE0]; linarith
        exact (show (3 / 2 : ℝ) ≤ |(if side' then θ_o else φ_o) 0 - torusBaseE0 0| by
          rw [abs_of_nonpos (by linarith)]; linarith).trans h
      cases side'
      · simp only [Bool.false_eq_true, ↓reduceIte] at hdist; nlinarith [sq_nonneg ‖θ_o - torusBaseE0‖]
      · simp only [↓reduceIte] at hdist; nlinarith [sq_nonneg ‖φ_o - torusBaseE0‖]
    apply hδtor_sub; rw [Metric.mem_thickening_iff]
    refine ⟨torusThickMap θ_o φ_o v₁, hbase_mem, ?_⟩
    rw [dist_eq_norm, ← torusThickMap_torusThickInv hdom]
    have hdiff_v : ‖v_o - v₁‖ = Λ * (1 - ‖(q.1 : Euc2)‖) := by
      have hsub : v_o - v₁ = (1 - ‖v_o‖⁻¹) • v_o := by dsimp only [v₁]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        have : ‖v_o‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvo_ge1; linarith),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith), hvo_norm]; ring
    have hsq : ‖torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁‖ ^ 2 =
        (1 / 16 : ℝ) * ‖v_o - v₁‖ ^ 2 := by
      have h1 : torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁ =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (v_o 0 - v₁ 0)) • θ_o,
            ((1 / 4 : ℝ) * (v_o 1 - v₁ 1)) • φ_o) := by
        unfold torusThickMap
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; apply Prod.ext
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
      rw [h1]
      have hnsq : ∀ a b' : Euc2, ‖euc2ProdToEuc4 (a, b')‖ ^ 2 = ‖a‖ ^ 2 + ‖b'‖ ^ 2 := fun a b' => by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      rw [hnsq, norm_smul, norm_smul, hθ1, hφ1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply]; ring
    nlinarith [norm_nonneg (torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁), hdiff_v]
  let δ_s_use : ℝ := min (δ_s / 4) (δ_tor / (2 * Λ_s))
  let δ_d_use : ℝ := min (δ_d / 4) (δ_tor / (2 * Λ_d))
  have hδsu_pos : 0 < δ_s_use := lt_min (by positivity) (by positivity)
  have hδdu_pos : 0 < δ_d_use := lt_min (by positivity) (by positivity)
  have hδsu_le : δ_s_use ≤ δ_s / 4 := min_le_left _ _
  have hδdu_le : δ_d_use ≤ δ_d / 4 := min_le_left _ _
  have hδsu_tor : Λ_s * δ_s_use < δ_tor := by
    have h1 : δ_s_use ≤ δ_tor / (2 * Λ_s) := min_le_right _ _
    have h2 : Λ_s * δ_s_use ≤ Λ_s * (δ_tor / (2 * Λ_s)) := mul_le_mul_of_nonneg_left h1 hΛs0.le
    have h3 : Λ_s * (δ_tor / (2 * Λ_s)) = δ_tor / 2 := by field_simp [hΛs0.ne']
    linarith
  have hδdu_tor : Λ_d * δ_d_use < δ_tor := by
    have h1 : δ_d_use ≤ δ_tor / (2 * Λ_d) := min_le_right _ _
    have h2 : Λ_d * δ_d_use ≤ Λ_d * (δ_tor / (2 * Λ_d)) := mul_le_mul_of_nonneg_left h1 hΛd0.le
    have h3 : Λ_d * (δ_tor / (2 * Λ_d)) = δ_tor / 2 := by field_simp [hΛd0.ne']
    linarith
  let K_self_in : Set M := D_self.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ_s_use}
  let K_dual_in : Set M := D_dual.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_d_use}
  have hKsi_cl : IsClosed K_self_in :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D_self.disc.core.continuous).isClosed
  have hKdi_cl : IsClosed K_dual_in :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D_dual.disc.framing.continuous).isClosed
  have hKsi_disj : Disjoint K_self_in S.toThickened.thickening :=
    hself_disj.mono_left (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (by linarith [show ‖(u : Euc2)‖ ≤ 1 - δ_s_use from hu]), rfl⟩)
  have hKdi_disj : Disjoint K_dual_in S.toThickened.thickening :=
    hdual_disj.mono_left (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, mem_ball_zero_iff.mpr (by linarith [show ‖(p.1 : Euc2)‖ ≤ 1 - δ_d_use from hp]), rfl⟩)
  have hBase_cl : IsClosed (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    have hcl_pb : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      have hEq : puncturedDiscBase S.toThickened.genus S.genus_pos =
          ⋂ l : Fin S.toThickened.genus, {p : StandardHandle |
            punctureRadius S.toThickened.genus ≤ ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus l‖} := by
        ext p; simp [puncturedDiscBase]
      rw [hEq]; exact isClosed_iInter fun l => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact ((hcl_pb.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)).isClosed
  have hTor_other_cl : IsClosed (⋃ l : {l : Fin S.toThickened.genus // l ≠ j},
      S.torusMap l.1 '' modelPuncturedTorus4D) :=
    isClosed_iUnion_of_finite fun l =>
      (htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap l.1).continuousOn.mono (S.torus_subset_dom l.1))).isClosed
  -- Also avoid `S.baseMap '' puncturedDiscBase` near `θ = -e₀` / `φ = -e₀`:
  -- Wait: `S.torusMap j '' modelPuncturedTorus4D` DOES meet `S.baseMap` on the puncture seam,
  -- whereas `extTorusMap4D` maps ONLY into `{|torusUnitAngle θ| ≤ 1/4} ∪ {|torusUnitAngle φ| ≤ 1/4}`!
  -- So define compact `K_band := {torusThickMap θ φ v | ‖θ‖=1, ‖φ‖=1, ‖v‖≤1, (|angle θ|≤1/4 ∨ |angle φ|≤1/4)}`!
  let K_band : Set Euc4 :=
    {w ∈ modelPuncturedTorus4D | (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ -(1 / 2 : ℝ)}
  have hKband_sub_tor : K_band ⊆ modelPuncturedTorus4D := fun _ hw => hw.1
  have hKband_cpt : IsCompact K_band := by
    have hcl : IsClosed (modelPuncturedTorus4D ∩
        {w | (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ -(1 / 2 : ℝ)}) := by
      have hθc : ContinuousOn (fun w => (torusThickInvTheta w) 0) modelPuncturedTorus4D :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          ((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
      have hφc : ContinuousOn (fun w => (torusThickInvPhi w) 0) modelPuncturedTorus4D :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
      -- Closed relative to compact `modelPuncturedTorus4D`!
      have h1 := hθc.preimage_isClosed_of_isClosed htor_cpt.isClosed (isClosed_Iic (a := -(1 / 2 : ℝ)))
      have h2 := hφc.preimage_isClosed_of_isClosed htor_cpt.isClosed (isClosed_Iic (a := -(1 / 2 : ℝ)))
      convert h1.union h2 using 1
      ext w; simp only [mem_inter_iff, mem_union, mem_preimage, mem_Iic, mem_ofPred_eq]; tauto
    exact htor_cpt.of_isClosed_subset hcl hKband_sub_tor
  have hKband_disj_base : Disjoint (S.torusMap j '' K_band)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    rw [Set.disjoint_left]; rintro y ⟨w, hw, rfl⟩ hyB
    have hmem : S.torusMap j w ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, w, hw.1, rfl⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hr_pos : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
    let u_s : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j)
    have hu_s : ‖u_s‖ = 1 := by
      dsimp only [u_s]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
        show ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus from hq,
        inv_mul_cancel₀ hr_pos.ne']
    let p_s : attachingRegion := ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hu_s.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hu_s⟩
    have hps_eq : punctureSeamMap S.toThickened.genus S.genus_pos j p_s = q := by
      apply Prod.ext
      · apply Subtype.ext; change punctureCenter _ j + punctureRadius _ • u_s = q.1.1
        dsimp only [u_s]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
      · rfl
    rw [← hps_eq, S.seam_glue j p_s] at hEq
    have hsm_mem : torusThickMap (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1
        (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 p_s.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1, p_s.1.2),
        ⟨le_of_eq (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).2.symm, trivial⟩, rfl⟩
    have hw_eq := S.injOn_torus j hsm_mem hw.1 hEq
    have hinv_s := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.2)
      (mem_closedBall_zero_iff.mp p_s.1.2.2)
    have hbdry := (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).2
    have hθs : torusThickInvTheta w = (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 := by rw [← hw_eq, hinv_s.1]
    have hφs : torusThickInvPhi w = (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 := by rw [← hw_eq, hinv_s.2.1]
    rcases hw.2 with hθ_neg | hφ_neg
    · rw [hθs] at hθ_neg
      have h0 : (3 / 2 : ℝ) ≤ ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖ := by
        have h := PiLp.norm_apply_le ((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0) 0
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h
        have hc : (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 0 - torusBaseE0 0 ≤ -(3 / 2 : ℝ) := by
          simp [torusBaseE0]; linarith
        exact (show (3 / 2 : ℝ) ≤ |(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 0 - torusBaseE0 0| by
          rw [abs_of_nonpos (by linarith)]; linarith).trans h
      change ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖ ^ 2 +
        ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at hbdry
      nlinarith [sq_nonneg ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖]
    · rw [hφs] at hφ_neg
      have h0 : (3 / 2 : ℝ) ≤ ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖ := by
        have h := PiLp.norm_apply_le ((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0) 0
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h
        have hc : (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 0 - torusBaseE0 0 ≤ -(3 / 2 : ℝ) := by
          simp [torusBaseE0]; linarith
        exact (show (3 / 2 : ℝ) ≤ |(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 0 - torusBaseE0 0| by
          rw [abs_of_nonpos (by linarith)]; linarith).trans h
      change ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖ ^ 2 +
        ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at hbdry
      nlinarith [sq_nonneg ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖]
  let V_band : Set M := V_amb ∩ K_self_inᶜ ∩ K_dual_inᶜ ∩
    (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))ᶜ ∩
    (⋃ l : {l : Fin S.toThickened.genus // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ
  have hVband_open : IsOpen V_band :=
    (((hVamb_open.inter hKsi_cl.isOpen_compl).inter hKdi_cl.isOpen_compl).inter
      hBase_cl.isOpen_compl).inter hTor_other_cl.isOpen_compl
  have hKband_Vband : S.torusMap j '' K_band ⊆ V_band := by
    rintro _ ⟨w, hw, rfl⟩
    have hmemS : S.torusMap j w ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw.1, rfl⟩)
    refine ⟨⟨⟨⟨hVamb_tor ⟨w, hw.1, rfl⟩,
      fun h => Set.disjoint_left.mp hKsi_disj h hmemS⟩,
      fun h => Set.disjoint_left.mp hKdi_disj h hmemS⟩,
      fun h => Set.disjoint_left.mp hKband_disj_base ⟨w, hw, rfl⟩ h⟩, ?_⟩
    intro hO; rcases mem_iUnion.mp hO with ⟨⟨l, hlj⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hlj) hl ⟨w, hw.1, rfl⟩
  -- Open `W_band ⊆ W_tor` mapping into `V_band`:
  let W_band : Set Euc4 := W_tor ∩ S.torusMap j ⁻¹' V_band
  have hWband_open : IsOpen W_band :=
    ((S.contMDiffOn_torusMap j).continuousOn.mono hWtor_dom).isOpen_inter_preimage hWtor_open hVband_open
  have hKband_Wband : K_band ⊆ W_band := fun w hw => ⟨htor_Wtor hw.1, hKband_Vband ⟨w, hw, rfl⟩⟩
  obtain ⟨δ_b, hδb_pos, hδb_sub⟩ := hKband_cpt.exists_thickening_subset_open hWband_open hKband_Wband
  -- Step 2: Choose tiny `ε, η > 0` so `extTorusMap4D side ε η 0` maps `extTorusDom` into `W_band`
  -- AND `dualCapPullback4D` stays inside `D_dual`'s standardized collar `{1 - δ_d_use ≤ ‖u‖ ≤ 1}`!
  let m_eps : ℝ := min (min (δ_b / 4) (1 / 32))
    (min (Λ_s * δ_s_use / 4) (Λ_d * δ_d_use / 4))
  have hmeps_pos : 0 < m_eps :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  let ε : ℝ := m_eps / 2
  let η : ℝ := ε / 4
  have hε0 : 0 < ε := by positivity
  have hη0 : 0 < η := by positivity
  have hηε : 2 * η ≤ ε := by dsimp only [η]; linarith
  have hε_le_δb : ε + 2 * η < δ_b := by
    have h1 : m_eps ≤ δ_b / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε, η]; linarith
  have hε_le16 : ε + 2 * η < 1 / 16 := by
    have h1 : m_eps ≤ 1 / 32 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε, η]; linarith
  have hε_Λsu : ε + 2 * η < Λ_s * δ_s_use / 2 := by
    have h1 : m_eps ≤ Λ_s * δ_s_use / 4 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ε, η]; linarith
  have hε_Λdu : ε + 2 * η < Λ_d * δ_d_use / 2 := by
    have h1 : m_eps ≤ Λ_d * δ_d_use / 4 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [ε, η]; linarith
  have hε_Λs : ε + 2 * η < Λ_s * δ_s / 8 := by nlinarith
  have hε_Λd : ε + 2 * η < Λ_d * δ_d / 8 := by nlinarith
  have hεhi : ε + 2 * η < 1 / 2 := by linarith
  have hθsh : |(0 : ℝ)| + 2 * η < Real.pi := by simp; linarith [Real.two_le_pi]
  -- Every `z ∈ extTorusDom` maps under `extTorusMap4D side ε η 0` into `W_band`!
  have hExt_in_Wband : ∀ z ∈ extTorusDom, extTorusMap4D side ε η 0 z ∈ W_band := by
    intro z hz
    obtain ⟨hdom, hθ, hφ, hv, hvn, hrad1, _⟩ := extTorusMap4D_torusInv side hε0 hη0 hηε hεhi hz
    obtain ⟨hθ1, hφ1⟩ := torusThickInv_unit_on_dom hz.1
    have hv0_lt : |(torusThickInvV z) 0| < 3 / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) (0 : Fin 2)).trans_lt hz.2
    have hv1_lt : |(torusThickInvV z) 1| < 3 / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) (1 : Fin 2)).trans_lt hz.2
    have hrad_le : 1 + ε + η * (torusThickInvV z) 0 < 1 + δ_b := by nlinarith [(abs_lt.mp hv0_lt).2]
    have hcos_gt : 1 / 2 ≤ Real.cos (-(η * (torusThickInvV z) 1)) := by
      have ha : |-(η * (torusThickInvV z) 1)| ≤ 1 / 4 := by
        rw [abs_neg, abs_mul, abs_of_pos hη0]; nlinarith
      have hsq : (-(η * (torusThickInvV z) 1)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (-(η * (torusThickInvV z) 1))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := -(η * (torusThickInvV z) 1))]
    -- Project `v_out` onto the unit sphere `v₁ = (±1) • circleHalfCompress φ_m`:
    set θ_out := torusThickInvTheta (extTorusMap4D side ε η 0 z)
    set φ_out := torusThickInvPhi (extTorusMap4D side ε η 0 z)
    set v_out := torusThickInvV (extTorusMap4D side ε η 0 z)
    set v₁ : Euc2 := (if side then (-1 : ℝ) else (1 : ℝ)) • circleHalfCompress (torusThickInvPhi z)
    have hv₁_norm : ‖v₁‖ = 1 := by
      cases side <;> simp [v₁, norm_circleHalfCompress hφ1]
    have hθo1 : ‖θ_out‖ = 1 := (torusThickInv_unit_on_dom hdom).1
    have hφo1 : ‖φ_out‖ = 1 := (torusThickInv_unit_on_dom hdom).2
    have hfix_neg : (if side then φ_out else θ_out) 0 ≤ -(1 / 2 : ℝ) := by
      have heq : (if side then φ_out else θ_out) = rotAngle2D (-(η * (torusThickInvV z) 1)) torusAntiE0 := by
        rw [hθ, hφ]; simp only [zero_sub]; cases side <;> rfl
      rw [heq, rotAngle2D_torusAntiE0]; change -Real.cos _ ≤ _; linarith
    have hbase_mem : torusThickMap θ_out φ_out v₁ ∈ K_band := by
      have hinv1 := torusThickInv_leftInverse hθo1 hφo1 hv₁_norm.le
      refine ⟨⟨((⟨θ_out, mem_sphere_zero_iff_norm.mpr hθo1⟩, ⟨φ_out, mem_sphere_zero_iff_norm.mpr hφo1⟩),
        ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_norm.le⟩), ⟨?_, trivial⟩, rfl⟩, ?_⟩
      · change (1 / 16 : ℝ) ≤ ‖θ_out - torusBaseE0‖ ^ 2 + ‖φ_out - torusBaseE0‖ ^ 2
        have hdist : (3 / 2 : ℝ) ≤ ‖(if side then φ_out else θ_out) - torusBaseE0‖ := by
          have h := PiLp.norm_apply_le ((if side then φ_out else θ_out) - torusBaseE0) 0
          rw [Real.norm_eq_abs, PiLp.sub_apply] at h
          have hc : (if side then φ_out else θ_out) 0 - torusBaseE0 0 ≤ -(3 / 2 : ℝ) := by
            simp [torusBaseE0]; linarith
          exact (show (3 / 2 : ℝ) ≤ |(if side then φ_out else θ_out) 0 - torusBaseE0 0| by
            rw [abs_of_nonpos (by linarith)]; linarith).trans h
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hdist
          nlinarith [sq_nonneg ‖φ_out - torusBaseE0‖]
        · simp only [↓reduceIte] at hdist
          nlinarith [sq_nonneg ‖θ_out - torusBaseE0‖]
      · rw [hinv1.1, hinv1.2.1]
        cases side
        · left; simpa using hfix_neg
        · right; simpa using hfix_neg
    apply hδb_sub; rw [Metric.mem_thickening_iff]
    refine ⟨torusThickMap θ_out φ_out v₁, hbase_mem, ?_⟩
    rw [dist_eq_norm, ← torusThickMap_torusThickInv hdom]
    have hdiff_v : ‖v_out - v₁‖ = ε + η * (torusThickInvV z) 0 := by
      have hsub : v_out - v₁ = (if side then -(ε + η * (torusThickInvV z) 0) else (ε + η * (torusThickInvV z) 0)) •
          circleHalfCompress (torusThickInvPhi z) := by
        rw [hv]; dsimp only [v₁]; cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← sub_smul]; congr 1; ring
        · simp only [↓reduceIte]
          change (-(1 + ε + η * (torusThickInvV z) 0)) • _ - (-1 : ℝ) • _ = _
          rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, norm_circleHalfCompress hφ1, mul_one]
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg,
        abs_of_pos (show 0 < ε + η * (torusThickInvV z) 0 by linarith)]
    have hsq : ‖torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁‖ ^ 2 =
        (1 / 16 : ℝ) * ‖v_out - v₁‖ ^ 2 := by
      have h1 : torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁ =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (v_out 0 - v₁ 0)) • θ_out,
            ((1 / 4 : ℝ) * (v_out 1 - v₁ 1)) • φ_out) := by
        unfold torusThickMap
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; apply Prod.ext
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
      rw [h1]
      have hnsq : ∀ a b' : Euc2, ‖euc2ProdToEuc4 (a, b')‖ ^ 2 = ‖a‖ ^ 2 + ‖b'‖ ^ 2 := fun a b' => by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      rw [hnsq, norm_smul, norm_smul, hθo1, hφo1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply]; ring
    nlinarith [norm_nonneg (torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁), hdiff_v]
  -- Step 3: Push `genusOneModelStage_A3` forward via `OpenChart4D_A4.stage` to get `P₂`!
  let Φ := extTorusOpenChart_ST S j side W_tor hWtor_open hWtor_dom hWtor_inj hε0 hη0 hηε hεhi hθsh
  have hDom_eq : extTorusDom ⊆ Φ.dom := fun z hz => ⟨hz, (hExt_in_Wband z hz).1⟩
  have hStage_sub : genusOneModelStage_A3.toThickened.thickening ⊆ Φ.dom := fun z hz =>
    hDom_eq ⟨(genusOneModelStage_A3_subset_extTorusDom hz).1,
      show ‖torusThickInvV z‖ < 3 / 2 by linarith [show ‖torusThickInvV z‖ ≤ 1 from (genusOneModelStage_A3_subset_extTorusDom hz).2]⟩
  have hPhi_Vband : ∀ z ∈ extTorusDom, Φ.map z ∈ V_band := fun z hz => (hExt_in_Wband z hz).2
  have hPhi_not_S : ∀ z ∈ extTorusDom, Φ.map z ∉ S.toThickened.thickening := fun z hz hmem => by
    have hV := hPhi_Vband z hz
    rw [S.thickening_eq] at hmem
    rcases hmem with hB | hT
    · exact hV.1.2 hB
    · rcases mem_iUnion.mp hT with ⟨l, w, hw, hwEq⟩
      by_cases hlj : l = j
      · subst hlj
        have heq_w : extTorusMap4D side ε η 0 z = w := hWtor_inj (hExt_in_Wband z hz).1 (htor_Wtor hw) hwEq.symm
        rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, -, hvEq⟩
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hvn := (extTorusMap4D_torusInv side (θ_shift := 0) hε0 hη0 hηε hεhi hz).2.2.2.2
        have h1 : torusThickInvV (extTorusMap4D side ε η 0 z) = v.1 := by rw [heq_w, ← hvEq, hinv.2.2]
        rw [h1] at hvn
        linarith [mem_closedBall_zero_iff.mp v.2]
      · exact hV.2 (mem_iUnion.mpr ⟨⟨l, hlj⟩, w, hw, hwEq⟩)
  have hStage_Vband : Φ.map '' genusOneModelStage_A3.toThickened.thickening ⊆ V_band := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPhi_Vband z ⟨(genusOneModelStage_A3_subset_extTorusDom hz).1,
      show ‖torusThickInvV z‖ < 3 / 2 by linarith [show ‖torusThickInvV z‖ ≤ 1 from (genusOneModelStage_A3_subset_extTorusDom hz).2]⟩
  have hStage_disj_K : Disjoint (Φ.map '' genusOneModelStage_A3.toThickened.thickening) K :=
    hVamb_K.mono_left (hStage_Vband.trans (fun _ hw => hw.1.1.1.1))
  let b_merid : FramedDiskBoundary M K :=
    Φ.boundary genusOneBaseBoundaryA3 (genusOneModelStage_A3.toThickened.bdry_subset.trans hStage_sub)
      (hStage_disj_K.mono_left (image_mono genusOneModelStage_A3.toThickened.bdry_subset))
  let P₂ : SmoothModelSurfaceStage4D b_merid :=
    Φ.stage genusOneModelStage_A3 hStage_sub hStage_disj_K (fun _ => rfl)
  -- Step 4: Build embedded `D_merid : SmoothCap4D b_merid` via `Φ.map ∘ torusChordMap ∘ affDisc4D 0 (1/64)`!
  let U_merid : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 32 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUmerid_open : IsOpen U_merid :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hMerid_chord : ∀ z ∈ U_merid, affDisc4D 0 (1 / 64) z ∈ chordDomA3 ∧
      torusChordMap (affDisc4D 0 (1 / 64) z) ∈ extTorusDom := fun z hz => by
    have hq_norm : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1‖ < 1 / 2 := by
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]; linarith [hz.1]
    have hv_norm : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).2‖ < 5 / 4 := by
      simpa [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2
    have hq0 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 0| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 (0 : Fin 2)).trans hq_norm.le).trans (by norm_num)
    have hq1 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 1| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 (1 : Fin 2)).trans hq_norm.le).trans (by norm_num)
    have hinv := extTorus_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1) (by linarith)
    refine ⟨⟨by simpa [euc4FstCLM] using (show ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1‖ < 1 by linarith),
      by simpa [euc4SndCLM] using (show ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).2‖ < 3 / 2 by linarith)⟩,
      hinv.1, by
        change ‖torusThickInvV (torusThickMap (chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 0))
          (chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 1)) (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).2)‖ < 3 / 2
        rw [hinv.2.2.2]; linarith⟩
  let F_merid : Euc4 → M := Φ.map ∘ torusChordMap ∘ affDisc4D 0 (1 / 64)
  have hFmerid_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_merid U_merid :=
    Φ.smooth_on.comp ((chordMap_smooth_A3.comp (contDiff_affDisc4D 0 (1 / 64)).contDiffOn
      (fun z hz => (hMerid_chord z hz).1)).contMDiffOn) (fun z hz => hDom_eq (hMerid_chord z hz).2)
  have hFmerid_bij : ∀ z ∈ U_merid, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_merid z) ∘ F_merid) z) := fun z hz => by
    have hch_at : ContDiffAt ℝ ∞ (torusChordMap ∘ affDisc4D 0 (1 / 64)) z :=
      (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (hMerid_chord z hz).1)).comp z
        (contDiff_affDisc4D 0 (1 / 64)).contDiffAt
    have hch_bij : Function.Bijective (fderiv ℝ (torusChordMap ∘ affDisc4D 0 (1 / 64)) z) := by
      rw [fderiv_comp z ((chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (hMerid_chord z hz).1)).differentiableAt (by simp))
        ((contDiff_affDisc4D 0 (1 / 64)).differentiable (by simp) z)]
      exact (chordMap_bijective_fderiv_A3 _ (hMerid_chord z hz).1).comp (affDisc4D_bijective_fderiv 0 (by norm_num) z)
    exact Φ.comp_regular hch_at (hDom_eq (hMerid_chord z hz).2) hch_bij
  have hFmerid_inj : Set.InjOn F_merid U_merid := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := Φ.injective (hDom_eq (hMerid_chord z₁ hz₁).2) (hDom_eq (hMerid_chord z₂ hz₂).2) hEq
    have h2 := congrArg chord4DInvA3 h1
    rw [chordMap_leftInverse_A3 _ (hMerid_chord z₁ hz₁).1, chordMap_leftInverse_A3 _ (hMerid_chord z₂ hz₂).1] at h2
    have h3 := congrArg (affDisc4DInv 0 (1 / 64)) h2
    rwa [affDisc4D_leftInv 0 (by norm_num), affDisc4D_leftInv 0 (by norm_num)] at h3
  have hHandle_Umerid : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_merid := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2],
      by rw [euc4ToEuc2Prod_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
  obtain ⟨E_merid, hEmerid_md, hEmerid_ev, hEmerid_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUmerid_open hHandle_Umerid hFmerid_cd
  have hMerid_inj_std : Function.Injective (fun p : StandardHandle => E_merid (handleToEuc4 p)) := fun p₁ p₂ hEq => by
    dsimp only at hEq
    rw [hEmerid_eq p₁, hEmerid_eq p₂] at hEq
    exact isEmbedding_handleToEuc4.injective
      (hFmerid_inj (hHandle_Umerid ⟨p₁, mem_univ _, rfl⟩) (hHandle_Umerid ⟨p₂, mem_univ _, rfl⟩) hEq)
  have hMerid_open_disj_stage : Disjoint ((fun p : StandardHandle => E_merid (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) P₂.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hEq⟩
    dsimp only at hEq
    rw [hEmerid_eq p] at hEq
    have hz_eq : z = torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p)) :=
      Φ.injective (hStage_sub hz) (hDom_eq (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2) hEq
    -- `‖q‖ = (1/64) * ‖p.1‖ < 1/64`, impossible in `genusOneModelStage_A3.toThickened.thickening`!
    have hq_lt : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1‖ < 1 / 64 := by
      simp only [affDisc4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
      linarith [mem_ball_zero_iff.mp hp]
    rcases hz with ⟨_, ⟨r, hr, rfl⟩, rfl⟩ | hU
    · have h1 := congrArg chord4DInvA3 hz_eq
      have hr16 : (1 / 16 : ℝ) ≤ ‖(r.1 : Euc2)‖ := by
        simpa [puncturedDiscBase, punctureCenter_one_zero_A3, punctureRadius_one_A3] using hr 0
      have hr_ch : invertBaseA3 (handleToEuc4 r) ∈ chordDomA3 :=
        invertBaseA3_maps ⟨by simpa [handleToEuc4, euc4FstCLM] using (show 1 / 32 < ‖(r.1 : Euc2)‖ by linarith),
          by simpa [handleToEuc4, euc4SndCLM] using (show ‖(r.2 : Euc2)‖ < 3 / 2 by linarith [mem_closedBall_zero_iff.mp r.2.2])⟩
      change chord4DInvA3 (torusChordMap (invertBaseA3 (handleToEuc4 r))) = _ at h1
      rw [chordMap_leftInverse_A3 _ hr_ch,
        chordMap_leftInverse_A3 _ (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).1] at h1
      have h2 := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) h1
      rw [genusOneBaseA3_norm r] at h2
      have hge164 : (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) / ‖(r.1 : Euc2)‖ := by
        rw [le_div_iff₀ (by linarith)]; linarith [mem_closedBall_zero_iff.mp r.1.2]
      change (1 / 64 : ℝ) / ‖(r.1 : Euc2)‖ = ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1‖ at h2
      linarith
    · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hdist, -⟩, rfl⟩, rfl⟩
      have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hq0 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 0| ≤ 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 (0 : Fin 2)).trans hq_lt.le).trans (by norm_num)
      have hq1 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 1| ≤ 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 (1 : Fin 2)).trans hq_lt.le).trans (by norm_num)
      have hinv2 := extTorus_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1)
        (by simpa [affDisc4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
          (show ‖(p.2 : Euc2)‖ < 2 by linarith [mem_closedBall_zero_iff.mp p.2.2]))
      change torusThickMap θ.1 φ.1 v.1 = torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p)) at hz_eq
      have hθe : θ.1 = chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 0) := by
        rw [← hinv1.1, hz_eq]; exact hinv2.2.1
      have hφe : φ.1 = chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 1) := by
        rw [← hinv1.2.1, hz_eq]; exact hinv2.2.2.1
      change (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 at hdist
      rw [hθe, hφe, norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, ← euc2_norm_sq_expand] at hdist
      nlinarith [norm_nonneg (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1]
  let D_merid : SmoothCap4D b_merid :=
    { disc :=
        { framing := ⟨fun p => E_merid (handleToEuc4 p), hEmerid_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            change E_merid (handleToEuc4 p.1) = _
            rw [hEmerid_eq p.1]; change Φ.map (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p.1))) =
              Φ.map (genusOneBaseBoundaryA3.map p)
            rw [genusOneBaseBoundaryA3_map p]; congr 2
            simp [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          disjoint_K := hVamb_K.mono_left (by
            rintro _ ⟨p, rfl⟩; change E_merid (handleToEuc4 p) ∈ V_amb; rw [hEmerid_eq p]
            exact (hPhi_Vband _ (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2).1.1.1.1)
          locally_injective := fun p => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => hMerid_inj_std h⟩
          extMap := E_merid
          contMDiff_extMap := hEmerid_md
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        have hev : (chartAt Euc4 (E_merid (handleToEuc4 p)) ∘ E_merid) =ᶠ[𝓝 (handleToEuc4 p)]
            (chartAt Euc4 (F_merid (handleToEuc4 p)) ∘ F_merid) := by
          filter_upwards [hEmerid_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
          simp only [Function.comp_def, hw, hEmerid_eq p]
        rw [hev.fderiv_eq]; exact hFmerid_bij _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)
      open_disj_bdy := hMerid_open_disj_stage.mono_right P₂.toThickened.bdry_subset }
  -- Step 5: Build `K_A : SmoothCap4D (P₂.toThickened.basisA 0)` by precomposing `D_dual` with `dualCapPullback4D ε η Λ_d`!
  let Ψ := dualCapPullback4D ε η Λ_d
  have hΨ_handle : ∀ p : StandardHandle, ∃ q : StandardHandle,
      Ψ (handleToEuc4 p) = handleToEuc4 q ∧
      ((p.1 : Euc2) ∈ OpenD2 → (q.1 : Euc2) ∈ OpenD2) ∧
      (1 - δ_d / 4 ≤ ‖(q.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ ≥ 1 / 2) := fun p => by
    have hw0 : |(p.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hw1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    set c1 := Real.cos ((p.2 : Euc2) 1 / 8)
    have hc1_le : |c1| ≤ 1 := Real.abs_cos_le_one _
    have hc1_pos : 0 < c1 := basisNormalRect_cos_pos (by linarith)
    have hsc_pos : 0 < 1 - (ε + η * c1) / Λ_d := by
      have : (ε + η * c1) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛd0]; nlinarith [(abs_le.mp hc1_le).2]
      linarith
    have hsc_lt1 : 1 - (ε + η * c1) / Λ_d < 1 := by
      have : 0 < (ε + η * c1) / Λ_d := div_pos (by nlinarith) hΛd0; linarith
    have hu_le : ‖-(1 - (ε + η * c1) / Λ_d) • (p.1 : Euc2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2, norm_nonneg (p.1 : Euc2)]
    have hw_le : ‖(WithLp.toLp 2 ![-8 * η * Real.sin ((p.2 : Euc2) 1 / 8), (p.2 : Euc2) 0 / 2] : Euc2)‖ ≤ 1 := by
      have hs : |Real.sin ((p.2 : Euc2) 1 / 8)| ≤ 1 := Real.abs_sin_le_one _
      have hsq : ‖(WithLp.toLp 2 ![-8 * η * Real.sin ((p.2 : Euc2) 1 / 8), (p.2 : Euc2) 0 / 2] : Euc2)‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (-8 * η * Real.sin ((p.2 : Euc2) 1 / 8)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs]; have h2 : |-8 * η * Real.sin ((p.2 : Euc2) 1 / 8)| ≤ 1 / 2 := by
            rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul, abs_of_pos hη0]
            nlinarith
          nlinarith [abs_nonneg (-8 * η * Real.sin ((p.2 : Euc2) 1 / 8))]
        have h2 : ((p.2 : Euc2) 0 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg ((p.2 : Euc2) 0)]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-8 * η * Real.sin ((p.2 : Euc2) 1 / 8), (p.2 : Euc2) 0 / 2] : Euc2)]
    refine ⟨(⟨-(1 - (ε + η * c1) / Λ_d) • (p.1 : Euc2), mem_closedBall_zero_iff.mpr hu_le⟩,
      ⟨WithLp.toLp 2 ![-8 * η * Real.sin ((p.2 : Euc2) 1 / 8), (p.2 : Euc2) 0 / 2], mem_closedBall_zero_iff.mpr hw_le⟩),
      by simp [Ψ, dualCapPullback4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, c1], fun h => ?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos]
      nlinarith [mem_ball_zero_iff.mp h, norm_nonneg (p.1 : Euc2)]
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos] at h
      nlinarith [norm_nonneg (p.1 : Euc2)]
  have hΨ_norm_bdy : ∀ p : attachingRegion,
      1 - δ_d / 4 ≤ ‖(euc4ToEuc2Prod (Ψ (handleToEuc4 p.1))).1‖ := fun p => by
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hc1 : |Real.cos ((p.1.2 : Euc2) 1 / 8)| ≤ 1 := Real.abs_cos_le_one _
    have hsc_pos : 0 < 1 - (ε + η * Real.cos ((p.1.2 : Euc2) 1 / 8)) / Λ_d := by
      have : (ε + η * Real.cos ((p.1.2 : Euc2) 1 / 8)) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛd0]; nlinarith [(abs_le.mp hc1).2]
      linarith
    simp only [Ψ, dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos, hu1, mul_one]
    have : (ε + η * Real.cos ((p.1.2 : Euc2) 1 / 8)) / Λ_d ≤ δ_d / 4 := by
      rw [div_le_iff₀ hΛd0]; nlinarith [(abs_le.mp hc1).2]
    linarith
  have hKA_open_disj_P2 : Disjoint ((fun p : StandardHandle => D_dual.disc.extMap (Ψ (handleToEuc4 p))) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) P₂.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hEq⟩
    dsimp only at hEq
    obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle p
    rw [hq_eq, D_dual.disc.extMap_eq] at hEq
    by_cases hq_col : ‖(q.1 : Euc2)‖ ≤ 1 - δ_d_use
    · have hV := hStage_Vband ⟨z, hz, rfl⟩
      exact hV.1.1.2 ⟨q, hq_col, hEq.symm⟩
    · push Not at hq_col
      have hq_lo : 1 / 2 < ‖(q.1 : Euc2)‖ := by linarith
      have hq_col4 : 1 - δ_d / 4 ≤ ‖(q.1 : Euc2)‖ := by linarith
      have hW_mem : extBasisModel4D (!side) (collarLinMap Λ_d (Ψ (handleToEuc4 p))) ∈ W_tor := by
        rw [hq_eq]
        exact hExtBasis_in_Wtor (!side) hΛd0 hΛd1 q hq_lo (by nlinarith)
      rw [hdual_col q hq_col4, ← hq_eq] at hEq
      have hz_dom := genusOneModelStage_A3_subset_extTorusDom hz
      have hcol_dom_gt : 1 / 2 < ‖(euc4ToEuc2Prod (Ψ (handleToEuc4 p))).1‖ := by
        rw [hq_eq, euc4ToEuc2Prod_handleToEuc4]; exact hq_lo
      exact dualCapPullback4D_collar_avoids_extTorus side hε0 hη0 hηε hΛd0 hΛd1 (by nlinarith) hp hcol_dom_gt hz_dom.1 hz_dom.2
        (hWtor_inj hW_mem (hExt_in_Wband z ⟨hz_dom.1, show ‖torusThickInvV z‖ < 3 / 2 by linarith [show ‖torusThickInvV z‖ ≤ 1 from hz_dom.2]⟩).1 hEq.symm)
  have hΨ_inj : Set.InjOn Ψ {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 2} := fun x₁ hx₁ x₂ hx₂ h => by
    have h1 := congrArg (dualCapPullbackInv4D ε η Λ_d) h
    rwa [dualCapPullback4D_leftInv hε0 hη0 hΛd0 (by nlinarith) hx₁,
      dualCapPullback4D_leftInv hε0 hη0 hΛd0 (by nlinarith) hx₂] at h1
  let K_A : SmoothCap4D (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩) :=
    { disc :=
        { framing := ⟨fun p => D_dual.disc.extMap (Ψ (handleToEuc4 p)),
            (D_dual.disc.contMDiff_extMap.continuous.comp (contDiff_dualCapPullback4D ε η Λ_d).continuous).comp
              isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle p.1
            have hq_col4 : 1 - δ_d / 4 ≤ ‖(q.1 : Euc2)‖ := by
              have h := hΨ_norm_bdy p; rwa [hq_eq, euc4ToEuc2Prod_handleToEuc4] at h
            change D_dual.disc.extMap (Ψ (handleToEuc4 p.1)) = Φ.map (torusBasisAMap p)
            rw [hq_eq, D_dual.disc.extMap_eq, hdual_col q hq_col4, ← hq_eq]
            change S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullback4D ε η Λ_d (handleToEuc4 p.1)))) =
              S.torusMap j (extTorusMap4D side ε η 0 (torusBasisAMap p))
            rw [dualCapPullback4D_matches_basisA side hε0 hη0 hΛd0 hΛd1 (by nlinarith) p]
          disjoint_K := D_dual.disc.disjoint_K.mono_left (by
            rintro _ ⟨p, rfl⟩
            obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle p
            exact ⟨q, by rw [← D_dual.disc.extMap_eq, ← hq_eq]; rfl⟩)
          locally_injective := fun p => by
            obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle p
            obtain ⟨U, hU_nhds, hU_inj⟩ := D_dual.disc.locally_injective q
            obtain ⟨V, hVU, hV_open, hqV⟩ := _root_.mem_nhds_iff.mp hU_nhds
            have hcont : Continuous (fun r : StandardHandle => (hΨ_handle r).choose) := by
              have hEq : (fun r : StandardHandle => handleToEuc4 (hΨ_handle r).choose) =
                  fun r => Ψ (handleToEuc4 r) := funext fun r => (hΨ_handle r).choose_spec.1.symm
              exact isEmbedding_handleToEuc4.continuous_iff.mpr (by
                rw [show (handleToEuc4 ∘ fun r => (hΨ_handle r).choose) = _ from hEq]
                exact (contDiff_dualCapPullback4D ε η Λ_d).continuous.comp isEmbedding_handleToEuc4.continuous)
            have hq_ch : (hΨ_handle p).choose = q :=
              isEmbedding_handleToEuc4.injective ((hΨ_handle p).choose_spec.1.symm.trans hq_eq)
            refine ⟨(fun r => (hΨ_handle r).choose) ⁻¹' V,
              (hV_open.preimage hcont).mem_nhds (show (hΨ_handle p).choose ∈ V by rw [hq_ch]; exact hqV), fun r₁ hr₁ r₂ hr₂ hEq => ?_⟩
            have hr_eq : (hΨ_handle r₁).choose = (hΨ_handle r₂).choose :=
              hU_inj (hVU hr₁) (hVU hr₂) (by
                rw [← D_dual.disc.extMap_eq, ← D_dual.disc.extMap_eq,
                  ← (hΨ_handle r₁).choose_spec.1, ← (hΨ_handle r₂).choose_spec.1]; exact hEq)
            have hr_w1 : ∀ r : StandardHandle, |(euc4ToEuc2Prod (handleToEuc4 r)).2 1| < 2 := fun r => by
              rw [euc4ToEuc2Prod_handleToEuc4]
              exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le r.2.1 (1 : Fin 2)).trans
                (mem_closedBall_zero_iff.mp r.2.2)).trans_lt (by norm_num)
            exact isEmbedding_handleToEuc4.injective (hΨ_inj (hr_w1 r₁) (hr_w1 r₂)
              ((hΨ_handle r₁).choose_spec.1.trans ((congrArg handleToEuc4 hr_eq).trans (hΨ_handle r₂).choose_spec.1.symm)))
          extMap := D_dual.disc.extMap ∘ Ψ
          contMDiff_extMap := D_dual.disc.contMDiff_extMap.comp (contDiff_dualCapPullback4D ε η Λ_d).contMDiff
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle p
        have hDcd : ContDiffAt ℝ ∞ (chartAt Euc4 (D_dual.disc.extMap (handleToEuc4 q)) ∘ D_dual.disc.extMap) (handleToEuc4 q) := by
          let e := chartAt Euc4 (D_dual.disc.extMap (handleToEuc4 q))
          have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (D_dual.disc.extMap (handleToEuc4 q)) :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
          exact contMDiffAt_iff_contDiffAt.mp (he.comp (handleToEuc4 q) D_dual.disc.contMDiff_extMap.contMDiffAt)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D_dual.disc.extMap (Ψ (handleToEuc4 p))) ∘ D_dual.disc.extMap) ∘ Ψ) (handleToEuc4 p))
        have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D_dual.disc.extMap (Ψ (handleToEuc4 p))) ∘ D_dual.disc.extMap) (Ψ (handleToEuc4 p)) := by
          rw [hq_eq]; exact hDcd.differentiableAt (by simp)
        rw [fderiv_comp (handleToEuc4 p) hD_diff
          ((contDiff_dualCapPullback4D ε η Λ_d).differentiable (by simp) (handleToEuc4 p))]
        have h1 : Function.Bijective (fderiv ℝ (chartAt Euc4 (D_dual.disc.extMap (Ψ (handleToEuc4 p))) ∘ D_dual.disc.extMap) (Ψ (handleToEuc4 p))) := by
          rw [hq_eq]; exact D_dual.bij_fderiv q
        have h2 : Function.Bijective (fderiv ℝ Ψ (handleToEuc4 p)) :=
          dualCapPullback4D_bijective_fderiv hε0 hη0 hΛd0 (by nlinarith)
            (by rw [euc4ToEuc2Prod_handleToEuc4]
                exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans
                  (mem_closedBall_zero_iff.mp p.2.2)).trans_lt (by norm_num))
        exact h1.comp h2
      open_disj_bdy := hKA_open_disj_P2.mono_right (P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩) }
  -- Step 6: Prove remaining exterior disjointness, unique transverse hit `u_hit`, and `K_A` double-point preservation!
  have hP2_disj_self : Disjoint P₂.toThickened.thickening (Set.range D_self.disc.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨u, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_s_use
    · exact (hStage_Vband ⟨z, hz, rfl⟩).1.1.1.2 ⟨u, hu, hEq⟩
    · push Not at hu
      have hu_lo : 1 / 2 < ‖(u : Euc2)‖ := by linarith
      have hu_col4 : 1 - δ_s / 4 ≤ ‖(u : Euc2)‖ := by linarith
      let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hself_eq : D_self.disc.core u = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p0))) :=
        hself_col p0 hu_col4
      have hW_mem : extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p0)) ∈ W_tor :=
        hExtBasis_in_Wtor side hΛs0 hΛs1 p0 hu_lo (by nlinarith)
      rw [hself_eq] at hEq
      have hz_dom := genusOneModelStage_A3_subset_extTorusDom hz
      exact extTorusMap4D_stage_avoids_selfCollar side hε0 hη0 hηε hεhi hΛs0 hΛs1 hu_lo hz
        (hWtor_inj (hExt_in_Wband z ⟨hz_dom.1, show ‖torusThickInvV z‖ < 3 / 2 by linarith [show ‖torusThickInvV z‖ ≤ 1 from hz_dom.2]⟩).1 hW_mem hEq.symm)
  have hMerid_disj_KA : Disjoint (Set.range D_merid.disc.core) (Set.range K_A.disc.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ ⟨u, hEq⟩
    let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p_q : StandardHandle := (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r, hr_eq, _, _⟩ := hΨ_handle p_u
    have hKA_eq : K_A.disc.core u = D_dual.disc.framing r := by
      change D_dual.disc.extMap (Ψ (handleToEuc4 p_u)) = _; rw [hr_eq, D_dual.disc.extMap_eq]
    have hM_eq : D_merid.disc.core q = Φ.map (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))) := by
      change E_merid (handleToEuc4 p_q) = _; rw [hEmerid_eq p_q]
      change Φ.map (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p_q))) = _
      congr 2; simp [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hM_dom : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0)) ∈ extTorusDom := by
      have h1 := (hMerid_chord _ (hHandle_Umerid ⟨p_q, mem_univ _, rfl⟩)).2
      simpa [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    rw [hKA_eq, hM_eq] at hEq
    by_cases hr : ‖(r.1 : Euc2)‖ ≤ 1 - δ_d_use
    · exact (hPhi_Vband _ hM_dom).1.1.2 ⟨r, hr, hEq⟩
    · push Not at hr
      have hr_lo : 1 / 2 < ‖(r.1 : Euc2)‖ := by linarith
      have hr_col4 : 1 - δ_d / 4 ≤ ‖(r.1 : Euc2)‖ := by linarith
      have hW_mem : extBasisModel4D (!side) (collarLinMap Λ_d (Ψ (handleToEuc4 p_u))) ∈ W_tor := by
        rw [hr_eq]; exact hExtBasis_in_Wtor (!side) hΛd0 hΛd1 r hr_lo (by nlinarith)
      rw [hdual_col r hr_col4, ← hr_eq] at hEq
      have hcol_gt : 1 / 2 < ‖(euc4ToEuc2Prod (Ψ (handleToEuc4 p_u))).1‖ := by
        rw [hr_eq, euc4ToEuc2Prod_handleToEuc4]; exact hr_lo
      exact dualCapPullback4D_core_collar_avoids_merid side hε0 hη0 hηε hΛd0 hΛd1 (by nlinarith) hcol_gt
        (hWtor_inj hW_mem (hExt_in_Wband _ hM_dom).1 hEq)
  -- Step 7: Unique transverse hit `u_hit` between `D_self.disc.core` and `D_merid.disc.core`:
  have hεΛs : ε < Λ_s / 2 := by nlinarith
  have hu_hit_pos : 0 < 1 - ε / Λ_s := by
    have : ε / Λ_s < 1 / 2 := by rw [div_lt_iff₀ hΛs0]; linarith
    linarith
  have hu_hit_lt1 : 1 - ε / Λ_s < 1 := by
    have : 0 < ε / Λ_s := div_pos hε0 hΛs0; linarith
  have hu_hit_col : 1 - δ_s_use < 1 - ε / Λ_s := by
    have : ε / Λ_s < δ_s_use := by rw [div_lt_iff₀ hΛs0]; linarith
    linarith
  let u_hit : ClosedD2 := ⟨(1 - ε / Λ_s) • torusAntiE0, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_hit_pos, norm_torusAntiE0, mul_one]; exact hu_hit_lt1.le)⟩
  have hu_hit_norm : ‖(u_hit : Euc2)‖ = 1 - ε / Λ_s := by
    change ‖(1 - ε / Λ_s) • torusAntiE0‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_hit_pos, norm_torusAntiE0, mul_one]
  have hu_hit_open : (u_hit : Euc2) ∈ OpenD2 := by rw [mem_ball_zero_iff, hu_hit_norm]; exact hu_hit_lt1
  have hModHit := extMerid_unique_transverse_self side hε0 hη0 hηε hεhi hΛs0 hΛs1 hεΛs
  have hHit_iff : ∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    intro u q
    let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p_q : StandardHandle := (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hM_eq : D_merid.disc.core q = Φ.map (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))) := by
      change E_merid (handleToEuc4 p_q) = _; rw [hEmerid_eq p_q]
      change Φ.map (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p_q))) = _
      congr 2; simp [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hM_dom : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0)) ∈ extTorusDom := by
      have h1 := (hMerid_chord _ (hHandle_Umerid ⟨p_q, mem_univ _, rfl⟩)).2
      simpa [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    constructor
    · intro hEq
      by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_s_use
      · exfalso; rw [hM_eq] at hEq
        exact (hPhi_Vband _ hM_dom).1.1.1.2 ⟨u, hu, hEq⟩
      · push Not at hu
        have hu_lo : 1 / 2 < ‖(u : Euc2)‖ := by linarith
        have hu_col4 : 1 - δ_s / 4 ≤ ‖(u : Euc2)‖ := by linarith
        have hW_mem : extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p_u)) ∈ W_tor :=
          hExtBasis_in_Wtor side hΛs0 hΛs1 p_u hu_lo (by nlinarith)
        have hself_eq : D_self.disc.core u = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p_u))) :=
          hself_col p_u hu_col4
        rw [hself_eq, hM_eq] at hEq
        have hmod := hWtor_inj hW_mem (hExt_in_Wband _ hM_dom).1 hEq
        have ⟨hu', hq'⟩ := (hModHit.1 u q hu_lo).mp (by simpa [p_u, handleToEuc4] using hmod)
        exact ⟨Subtype.ext hu', Subtype.ext hq'⟩
    · rintro ⟨rfl, rfl⟩
      have hu_lo : 1 / 2 < ‖(u_hit : Euc2)‖ := by rw [hu_hit_norm]; linarith
      have hu_col4 : 1 - δ_s / 4 ≤ ‖(u_hit : Euc2)‖ := by rw [hu_hit_norm]; linarith
      have hself_eq : D_self.disc.core u_hit =
          S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)))) :=
        hself_col (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hu_col4
      rw [hself_eq, hM_eq]
      exact congrArg (S.torusMap j) ((hModHit.1 u_hit ⟨0, mem_closedBall_self zero_le_one⟩ hu_lo).mpr ⟨rfl, rfl⟩)
  have hHit_transv : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 := by
    let f_self : Euc2 → Euc4 := fun u => extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, 0)))
    let f_merid : Euc2 → Euc4 := fun q => extTorusMap4D side ε η 0 (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)))
    have hself_ev : discCoreMap4D D_self.disc =ᶠ[𝓝 u_hit.1] (S.torusMap j ∘ f_self) := by
      have hO : IsOpen {u : Euc2 | 1 - δ_s / 4 < ‖u‖ ∧ ‖u‖ < 1} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      filter_upwards [hO.mem_nhds ⟨by rw [hu_hit_norm]; linarith, by rw [hu_hit_norm]; exact hu_hit_lt1⟩] with u hu
      let pu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      change D_self.disc.extMap (handleToEuc4 pu) = S.torusMap j (f_self u)
      rw [D_self.disc.extMap_eq, hself_col pu hu.1.le]; rfl
    have hmerid_ev : discCoreMap4D D_merid.disc =ᶠ[𝓝 (0 : Euc2)] (S.torusMap j ∘ f_merid) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc2) zero_lt_one] with q hq
      let pq : StandardHandle := (⟨q, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hq).le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      change E_merid (handleToEuc4 pq) = S.torusMap j (f_merid q)
      rw [hEmerid_eq pq]; change Φ.map (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 pq))) = _
      change S.torusMap j (extTorusMap4D side ε η 0 (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 pq)))) = _
      congr 3; simp only [affDisc4D, pq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add]
    intro hEq
    set y0 := discCoreMap4D D_self.disc u_hit.1
    set e := chartAt Euc4 y0
    have hy0_eq : y0 = S.torusMap j (f_self u_hit.1) := hself_ev.self_of_nhds
    have hy0_tor_mem : f_self u_hit.1 ∈ S.torusOpenDom j := by
      apply hWtor_dom
      exact hExtBasis_in_Wtor side hΛs0 hΛs1 (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
        (by rw [hu_hit_norm]; linarith) (by rw [hu_hit_norm]; nlinarith)
    have hTcd : ContDiffAt ℝ ∞ (e ∘ S.torusMap j) (f_self u_hit.1) := by
      have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (S.torusMap j (f_self u_hit.1)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (by rw [← hy0_eq]; exact mem_chart_source Euc4 y0)
      exact contMDiffAt_iff_contDiffAt.mp (he.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hy0_tor_mem)))
    have hTbij : Function.Bijective (fderiv ℝ (e ∘ S.torusMap j) (f_self u_hit.1)) := by
      have h := S.bij_fderiv_torusMap j (f_self u_hit.1) hy0_tor_mem
      simpa [e, hy0_eq] using h
    have hfs_diff : DifferentiableAt ℝ f_self u_hit.1 := by
      have hcol_dom : collarLinMap Λ_s (euc2ProdToEuc4 (u_hit.1, 0)) ∈ extBasisDom := by
        have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 (u_hit.1, 0)))).1‖ = 1 - ε := by
          rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm] using hu_hit_pos)
            (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm]; field_simp [hΛs0.ne']; linarith)]
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm]; field_simp [hΛs0.ne']; ring
        refine ⟨by rw [hcol_norm]; linarith, by rw [hcol_norm]; linarith,
          by rw [collarLinMap_snd]; simp [euc4ToEuc2Prod_euc2ProdToEuc4],
          by rw [collarLinMap_snd]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hu_hit_fst_pos : (0 : ℝ) < ‖euc4FstCLM (euc2ProdToEuc4 (u_hit.1, 0))‖ := by
        change 0 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_hit.1, 0))).1‖
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu_hit_norm]; exact hu_hit_pos
      let L0_s : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hcol_at : ContDiffAt ℝ ∞ (collarLinMap Λ_s ∘ L0_s) u_hit.1 :=
        ((collarLinMap_contDiffOn Λ_s).contDiffAt
          ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hu_hit_fst_pos)).comp u_hit.1
          L0_s.contDiff.contDiffAt
      exact (((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hcol_dom)).comp
        u_hit.1 hcol_at).differentiableAt (by simp)
    have hfm_diff : DifferentiableAt ℝ f_merid 0 := by
      have haff : ContDiff ℝ ∞ (fun q : Euc2 => euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)) :=
        euc2ProdToEuc4CLM.contDiff.comp ((((1 / 64 : ℝ) • ContinuousLinearMap.id ℝ Euc2).contDiff).prodMk contDiff_const)
      have hch_at : ContDiffAt ℝ ∞ (fun q : Euc2 => torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) 0 :=
        (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds
          (by simp [chordDomA3, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))).comp 0 haff.contDiffAt
      have hch0 : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (0 : Euc2), 0)) ∈ extTorusDom := by
        have h1 := (hMerid_chord _ (hHandle_Umerid ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_univ _, rfl⟩)).2
        simpa [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
      exact (((contDiffOn_extTorusMap4D side ε η 0).contDiffAt (isOpen_extTorusDom.mem_nhds hch0)).comp 0 hch_at).differentiableAt (by simp)
    have hfm_eq : f_merid 0 = f_self u_hit.1 :=
      ((hModHit.1 u_hit ⟨0, mem_closedBall_self zero_le_one⟩ (by rw [hu_hit_norm]; linarith)).mpr ⟨rfl, rfl⟩).symm
    have hfd1 : fderiv ℝ (e ∘ discCoreMap4D D_self.disc) u_hit.1 =
        (fderiv ℝ (e ∘ S.torusMap j) (f_self u_hit.1)).comp (fderiv ℝ f_self u_hit.1) := by
      rw [(hself_ev.fun_comp e).fderiv_eq]
      exact fderiv_comp u_hit.1 (hTcd.differentiableAt (by simp)) hfs_diff
    have hfd2 : fderiv ℝ (e ∘ discCoreMap4D D_merid.disc) 0 =
        (fderiv ℝ (e ∘ S.torusMap j) (f_self u_hit.1)).comp (fderiv ℝ f_merid 0) := by
      rw [(hmerid_ev.fun_comp e).fderiv_eq]
      have h := fderiv_comp (0 : Euc2) (hfm_eq.symm ▸ hTcd.differentiableAt (by simp)) hfm_diff
      rw [hfm_eq] at h
      exact h
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D_self.disc) u_hit.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D_merid.disc) 0).toLinearMap = ⊤
    rw [eq_top_iff]; intro v _
    obtain ⟨w, hw⟩ := hTbij.2 v
    have hw_mem : w ∈ LinearMap.range (fderiv ℝ f_self u_hit.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ f_merid 0).toLinearMap := by
      rw [hModHit.2]; trivial
    rcases Submodule.mem_sup.mp hw_mem with ⟨_, ⟨a, rfl⟩, _, ⟨b', rfl⟩, rfl⟩
    rw [← hw, map_add]
    exact Submodule.add_mem_sup ⟨a, by simp [hfd1]⟩ ⟨b', by simp [hfd2]⟩
  -- Step 8: `K_A.disc.core` = `(D_dual.disc.core) ∘ (c₀ • ·)` where `c₀ = -(1 - (ε + η) / Λ_d) < 0`!
  set c₀ : ℝ := -(1 - (ε + η) / Λ_d)
  have hc0_neg : c₀ < 0 := by
    have : (ε + η) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛd0]; nlinarith
    dsimp only [c₀]; linarith
  have hc0_abs_lt1 : |c₀| < 1 := by
    rw [abs_of_neg hc0_neg]; dsimp only [c₀]
    have : 0 < (ε + η) / Λ_d := div_pos (by linarith) hΛd0; linarith
  have hΨ_core : ∀ u : Euc2, Ψ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (c₀ • u, 0) := fun u => by
    unfold Ψ dualCapPullback4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only
    congr 1; apply Prod.ext
    · simp [c₀]
    · ext i; fin_cases i <;> simp
  let hScale : ClosedD2 → ClosedD2 := fun u =>
    ⟨c₀ • (u : Euc2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc2)])⟩
  have hhScale_inj : Function.Injective hScale := fun u₁ u₂ h =>
    Subtype.ext (smul_right_injective Euc2 hc0_neg.ne (congrArg Subtype.val h))
  have hKA_core_eq : ∀ u : ClosedD2, K_A.disc.core u = D_dual.disc.core (hScale u) := fun u => by
    change D_dual.disc.extMap (Ψ (euc2ProdToEuc4 (u.1, 0))) = D_dual.disc.framing (hScale u, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hΨ_core u.1, ← D_dual.disc.extMap_eq]; rfl
  have hKA_coreMap_eq : discCoreMap4D K_A.disc = discCoreMap4D D_dual.disc ∘ (fun u : Euc2 => c₀ • u) := by
    funext u; change D_dual.disc.extMap (Ψ (euc2ProdToEuc4 (u, 0))) = D_dual.disc.extMap (euc2ProdToEuc4 (c₀ • u, 0))
    rw [hΨ_core u]
  -- Package all conclusions of `exists_exterior_torus_stage_ST`:
  refine ⟨b_merid, P₂, D_merid, K_A, ε, η, rfl, hε0, hη0, hηε, hε_le16,
    fun z hz => ⟨z, hz, rfl⟩, fun _ => rfl, ?_, ?_, hMerid_inj_std, hMerid_open_disj_stage,
    hP2_disj_self, hMerid_disj_KA, ?_, ?_, hKA_open_disj_P2, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz_dom := genusOneModelStage_A3_subset_extTorusDom hz
    exact ⟨(hStage_Vband ⟨z, hz, rfl⟩).1.1.1.1,
      hPhi_not_S z ⟨hz_dom.1, show ‖torusThickInvV z‖ < 3 / 2 by linarith [show ‖torusThickInvV z‖ ≤ 1 from hz_dom.2]⟩⟩
  · rintro _ ⟨p, rfl⟩
    change E_merid (handleToEuc4 p) ∈ V_amb \ S.toThickened.thickening
    rw [hEmerid_eq p]
    have hmd := (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2
    exact ⟨(hPhi_Vband _ hmd).1.1.1.1, hPhi_not_S _ hmd⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle p
    exact ⟨q, by change D_dual.disc.framing q = D_dual.disc.extMap (Ψ (handleToEuc4 p)); rw [hq_eq, D_dual.disc.extMap_eq]⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq_eq, hq_open, _⟩ := hΨ_handle p
    exact ⟨q, hq_open hp, by change D_dual.disc.framing q = D_dual.disc.extMap (Ψ (handleToEuc4 p)); rw [hq_eq, D_dual.disc.extMap_eq]⟩
  · refine ⟨u_hit, hu_hit_open, hHit_iff, hHit_transv, fun orient => ?_⟩
    have hcore_eq : discCoreMap4D D_self.disc u_hit.1 = discCoreMap4D D_merid.disc 0 := by
      have hs : discCoreMap4D D_self.disc u_hit.1 = D_self.disc.core u_hit :=
        D_self.disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hm : discCoreMap4D D_merid.disc 0 = D_merid.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
        D_merid.disc.extMap_eq (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hs, hm]
      exact (hHit_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩
    rcases manifoldTransverseSign4D_eq_pm_one orient hcore_eq hHit_transv with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  · intro orient x y hxy hEq hD_tr
    have hD_eq : D_dual.disc.core (hScale x) = D_dual.disc.core (hScale y) := by
      rwa [← hKA_core_eq x, ← hKA_core_eq y]
    have hne_s : hScale x ≠ hScale y := fun h => hxy (hhScale_inj h)
    have hD_nz := hD_tr (hScale x) (hScale y) hne_s hD_eq
    let Lc : Euc2 →L[ℝ] Euc2 := c₀ • ContinuousLinearMap.id ℝ Euc2
    have hLin : (fun u : Euc2 => c₀ • u) = ⇑Lc := rfl
    have hdet : LinearMap.det (fderiv ℝ (fun u : Euc2 => c₀ • u) y.1).toLinearMap = c₀ ^ 2 := by
      rw [hLin, Lc.fderiv]
      change LinearMap.det (c₀ • LinearMap.id (R := ℝ) (M := Euc2)) = c₀ ^ 2
      rw [LinearMap.det_smul, Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
        Fintype.card_fin, LinearMap.det_id, mul_one]
    have hdet_pos : 0 < LinearMap.det (fderiv ℝ (fun u : Euc2 => c₀ • u) y.1).toLinearMap := by
      rw [hdet]; exact sq_pos_of_ne_zero hc0_neg.ne
    have hdet_x : 0 < LinearMap.det (fderiv ℝ (fun u : Euc2 => c₀ • u) x.1).toLinearMap := by
      rw [hLin, Lc.fderiv]
      change 0 < LinearMap.det (c₀ • LinearMap.id (R := ℝ) (M := Euc2))
      rw [LinearMap.det_smul, Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
        Fintype.card_fin, LinearMap.det_id, mul_one]
      exact sq_pos_of_ne_zero hc0_neg.ne
    have hcore_eq_xy : (discCoreMap4D D_dual.disc ∘ fun u => c₀ • u) x.1 = discCoreMap4D D_dual.disc (c₀ • y.1) := by
      have h1 : discCoreMap4D D_dual.disc (c₀ • x.1) = D_dual.disc.core (hScale x) :=
        D_dual.disc.extMap_eq (hScale x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 : discCoreMap4D D_dual.disc (c₀ • y.1) = D_dual.disc.core (hScale y) :=
        D_dual.disc.extMap_eq (hScale y, ⟨0, mem_closedBall_self zero_le_one⟩)
      change discCoreMap4D D_dual.disc (c₀ • x.1) = discCoreMap4D D_dual.disc (c₀ • y.1)
      rw [h1, h2]; exact hD_eq
    have hD_diff : ∀ u : Euc2, discCoreMap4D D_dual.disc u = discCoreMap4D D_dual.disc (c₀ • x.1) →
        DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_dual.disc (c₀ • x.1)) ∘ discCoreMap4D D_dual.disc) u := by
      intro u hu
      let e := chartAt Euc4 (discCoreMap4D D_dual.disc (c₀ • x.1))
      have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D D_dual.disc u) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (by rw [hu]; exact mem_chart_source Euc4 _)
      have hc : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_dual.disc) u :=
        D_dual.disc.contMDiff_extMap.contMDiffAt.comp u
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (he.comp u hc)).differentiableAt (by simp)
    rw [hKA_coreMap_eq]
    have h1 := manifoldTransverseSign4D_comp_diffeo_right orient (α := discCoreMap4D D_dual.disc ∘ fun u => c₀ • u)
      (β := discCoreMap4D D_dual.disc) (h := fun u => c₀ • u) (x := x.1) (y := y.1)
      (hD_diff (c₀ • y.1) hcore_eq_xy.symm) (Lc.differentiableAt) hdet_pos.ne'
    rw [h1, ite_eq_left hdet_pos, one_mul]
    rw [← manifoldTransverseSign4D_symm orient (discCoreMap4D D_dual.disc ∘ fun u => c₀ • u)
      (discCoreMap4D D_dual.disc) x.1 (c₀ • y.1) hcore_eq_xy]
    have hdiff_x : DifferentiableAt ℝ
        (chartAt Euc4 (discCoreMap4D D_dual.disc (c₀ • y.1)) ∘ discCoreMap4D D_dual.disc) (c₀ • x.1) := by
      have heq' : discCoreMap4D D_dual.disc (c₀ • y.1) = discCoreMap4D D_dual.disc (c₀ • x.1) := hcore_eq_xy.symm
      rw [heq']; exact hD_diff (c₀ • x.1) rfl
    have h2 := manifoldTransverseSign4D_comp_diffeo_right orient (α := discCoreMap4D D_dual.disc)
      (β := discCoreMap4D D_dual.disc) (h := fun u => c₀ • u) (x := c₀ • y.1) (y := x.1)
      hdiff_x (Lc.differentiableAt) hdet_x.ne'
    rw [h2, ite_eq_left hdet_x, one_mul,
      manifoldTransverseSign4D_symm orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc)
        (c₀ • x.1) (c₀ • y.1) hcore_eq_xy]
    exact hD_nz
  · intro hfin
    refine (hfin.preimage (f := fun p : ClosedD2 × ClosedD2 => (hScale p.1, hScale p.2))
      (fun a _ b _ h => Prod.ext (hhScale_inj (congrArg Prod.fst h)) (hhScale_inj (congrArg Prod.snd h)))).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    exact ⟨fun h => hxy (hhScale_inj h), by rwa [← hKA_core_eq x, ← hKA_core_eq y]⟩
  · intro htf x y z hxy hxz hyz hEq
    rw [hKA_core_eq x, hKA_core_eq y] at hEq
    rw [hKA_core_eq x, hKA_core_eq z]
    exact htf (hScale x) (hScale y) (hScale z)
      (fun h => hxy (hhScale_inj h)) (fun h => hxz (hhScale_inj h)) (fun h => hyz (hhScale_inj h)) hEq

end ExteriorTorusStage

#print axioms extTorusMap4D_bijective_fderiv
#print axioms exists_exterior_torus_stage_ST

end Poincare4DModern.Core

