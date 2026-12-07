import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D

/-!
# Direct-Seal Generalized Angle-Compressed Torus (`OAI_SwarmSep_DirectSeal_ExtShift4D`)

Provides the generalized angle-compressed exterior linking torus machinery used by
`OAI_SwarmSep_DirectSeal_ExtKB4D`:

- **Generalized Angle Compression (`scaleCompressAngle κ`, `circleScaleCompress κ`) &
  `extTorusMap4D_scale`**:
  Generalizes `halfCompressAngle` / `extTorusMap4D` to arbitrary compression ratio `κ ∈ (0, 1/2]`,
  fixing `{φ 0 > 0}` identically (hence leaving the puncture `{‖θ - e₀‖² + ‖φ - e₀‖² ≤ 1/16}`
  uncompressed!) while compressing `|torusUnitAngle φ| ≤ 1/2` by `κ`, producing an explicit
  `OpenChart4D_A4 M` (`extTorusOpenChart_scale_ST`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Generalized Angle Compression & `extTorusMap4D_scale` -/

section ScaleCompress

/-- Smooth strictly increasing angle compression on `ℝ`:
equals `κ * α` on `|α| ≤ 1/2` and `α` on `|α| ≥ 3/2`, with `deriv ≥ κ > 0` everywhere. -/
def scaleCompressAngle (κ α : ℝ) : ℝ :=
  κ * α * (1 + (κ⁻¹ - 1) * Real.smoothTransition ((α ^ 2 - 1 / 4) / 2))

lemma contDiff_scaleCompressAngle (κ : ℝ) : ContDiff ℝ ∞ (scaleCompressAngle κ) := by
  unfold scaleCompressAngle
  exact (contDiff_const.mul contDiff_id).mul
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const 2))))

lemma scaleCompressAngle_eq_mul {κ α : ℝ} (hα : |α| ≤ 1 / 2) :
    scaleCompressAngle κ α = κ * α := by
  have hsq : α ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
  have h0 : (α ^ 2 - 1 / 4) / 2 ≤ 0 := by linarith
  unfold scaleCompressAngle
  rw [Real.smoothTransition.zero_of_nonpos h0]; ring

lemma scaleCompressAngle_eq_self {κ α : ℝ} (hκ0 : 0 < κ) (hα : 3 / 2 ≤ |α|) :
    scaleCompressAngle κ α = α := by
  have hsq : 9 / 4 ≤ α ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
  have h1 : 1 ≤ (α ^ 2 - 1 / 4) / 2 := by linarith
  unfold scaleCompressAngle
  rw [Real.smoothTransition.one_of_one_le h1]
  field_simp [hκ0.ne']; ring

lemma deriv_scaleCompressAngle_ge {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (α : ℝ) :
    κ ≤ deriv (scaleCompressAngle κ) α := by
  set t := (α ^ 2 - 1 / 4) / 2
  have h1 : HasDerivAt (fun x : ℝ => κ * x) κ α := by
    simpa using (hasDerivAt_id α).const_mul κ
  have h2_in : HasDerivAt (fun x : ℝ => (x ^ 2 - 1 / 4) / 2) α α := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * α) α := by simpa using (hasDerivAt_pow 2 α)
    refine ((hsq.sub_const (1 / 4 : ℝ)).div_const 2).congr_deriv ?_; ring
  have h2_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero t).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => 1 + (κ⁻¹ - 1) * Real.smoothTransition ((x ^ 2 - 1 / 4) / 2))
      ((κ⁻¹ - 1) * (deriv Real.smoothTransition t * α)) α := by
    simpa using ((h2_st.comp α h2_in).const_mul (κ⁻¹ - 1)).const_add (1 : ℝ)
  have hprod : HasDerivAt (scaleCompressAngle κ)
      (κ * (1 + (κ⁻¹ - 1) * Real.smoothTransition t) +
        κ * α * ((κ⁻¹ - 1) * (deriv Real.smoothTransition t * α))) α :=
    h1.mul h2
  rw [hprod.deriv]
  have hκinv : 0 ≤ κ⁻¹ - 1 := by
    have : 1 ≤ κ⁻¹ := one_le_inv₀ hκ0 |>.mpr hκ1
    linarith
  have hst0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
  have hdt0 : 0 ≤ deriv Real.smoothTransition t := deriv_smoothTransition_nonneg t
  have hterm1 : 0 ≤ κ * ((κ⁻¹ - 1) * Real.smoothTransition t) := by positivity
  have hterm2 : 0 ≤ κ * α * ((κ⁻¹ - 1) * (deriv Real.smoothTransition t * α)) := by
    have : κ * α * ((κ⁻¹ - 1) * (deriv Real.smoothTransition t * α)) =
        κ * (κ⁻¹ - 1) * α ^ 2 * deriv Real.smoothTransition t := by ring
    rw [this]; positivity
  linarith

lemma strictMono_scaleCompressAngle {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    StrictMono (scaleCompressAngle κ) :=
  strictMono_of_deriv_pos fun α => by linarith [deriv_scaleCompressAngle_ge hκ0 hκ1 α]

lemma scaleCompressAngle_surjective {κ : ℝ} (hκ0 : 0 < κ) :
    Function.Surjective (scaleCompressAngle κ) := by
  intro y
  let M : ℝ := max (|y| + 2) 2
  have hM_ge : 3 / 2 ≤ M := by dsimp only [M]; linarith [le_max_right (|y| + 2) (2 : ℝ)]
  have hlo : scaleCompressAngle κ (-M) ≤ y := by
    rw [scaleCompressAngle_eq_self hκ0 (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hM_ge)]
    have : |y| + 2 ≤ M := le_max_left _ _
    linarith [(abs_le.mp (le_refl |y|)).1]
  have hhi : y ≤ scaleCompressAngle κ M := by
    rw [scaleCompressAngle_eq_self hκ0 (by rw [abs_of_nonneg (by linarith)]; exact hM_ge)]
    have : |y| + 2 ≤ M := le_max_left _ _
    linarith [(abs_le.mp (le_refl |y|)).2]
  rcases intermediate_value_Icc (a := -M) (b := M) (by linarith)
      (contDiff_scaleCompressAngle κ).continuous.continuousOn ⟨hlo, hhi⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Global `C^∞` inverse of `scaleCompressAngle κ`. -/
def scaleCompressAngleInv (κ : ℝ) : ℝ → ℝ :=
  Function.invFun (scaleCompressAngle κ)

lemma scaleCompressAngleInv_left {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (α : ℝ) :
    scaleCompressAngleInv κ (scaleCompressAngle κ α) = α :=
  Function.leftInverse_invFun (strictMono_scaleCompressAngle hκ0 hκ1).injective α

lemma scaleCompressAngleInv_right {κ : ℝ} (hκ0 : 0 < κ) (β : ℝ) :
    scaleCompressAngle κ (scaleCompressAngleInv κ β) = β :=
  Function.rightInverse_invFun (scaleCompressAngle_surjective hκ0) β

lemma scaleCompressAngleInv_eq_self {κ β : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 3 / 2 ≤ |β|) :
    scaleCompressAngleInv κ β = β := by
  conv_lhs => rw [← scaleCompressAngle_eq_self hκ0 hβ]
  exact scaleCompressAngleInv_left hκ0 hκ1 β

lemma contDiff_scaleCompressAngleInv {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ContDiff ℝ ∞ (scaleCompressAngleInv κ) := by
  rw [contDiff_iff_contDiffAt]
  intro β
  set α := scaleCompressAngleInv κ β
  have hαβ : scaleCompressAngle κ α = β := scaleCompressAngleInv_right hκ0 β
  have hd_pos : 0 < deriv (scaleCompressAngle κ) α := by linarith [deriv_scaleCompressAngle_ge hκ0 hκ1 α]
  have hstr : HasStrictDerivAt (scaleCompressAngle κ) (deriv (scaleCompressAngle κ) α) α :=
    ((contDiff_scaleCompressAngle κ).contDiffAt.hasStrictDerivAt (by simp))
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (deriv (scaleCompressAngle κ) α) hd_pos.ne')
  have hsf : HasStrictFDerivAt (scaleCompressAngle κ) (f' : ℝ →L[ℝ] ℝ) α := by
    have h1 := hstr.hasStrictFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv (scaleCompressAngle κ) α) =
        (f' : ℝ →L[ℝ] ℝ) := by ext; simp [f']
    rwa [heq] at h1
  let ph := hsf.toOpenPartialHomeomorph (scaleCompressAngle κ)
  have hα_src : α ∈ ph.source := hsf.mem_toOpenPartialHomeomorph_source
  have hβ_tgt : β ∈ ph.target := by rw [← hαβ]; exact ph.map_source hα_src
  have hcd_symm : ContDiffAt ℝ ∞ ph.symm β := by
    have h1 : ContDiffAt ℝ ∞ (hsf.localInverse (scaleCompressAngle κ) f' α) (scaleCompressAngle κ α) :=
      ContDiffAt.to_localInverse ((contDiff_scaleCompressAngle κ).contDiffAt) hsf.hasFDerivAt (by simp)
    exact hαβ ▸ h1
  have hev_inv : scaleCompressAngleInv κ =ᶠ[𝓝 β] ph.symm := by
    filter_upwards [ph.open_target.mem_nhds hβ_tgt] with y hy
    apply (strictMono_scaleCompressAngle hκ0 hκ1).injective
    rw [scaleCompressAngleInv_right hκ0]
    exact (ph.right_inv hy).symm
  exact hcd_symm.congr_of_eventuallyEq hev_inv

lemma abs_scaleCompressAngle_lt_pi {κ α : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hα : |α| < Real.pi) :
    |scaleCompressAngle κ α| < Real.pi := by
  have hpi : 3 / 2 < Real.pi := by linarith [Real.pi_gt_three]
  have h1 : scaleCompressAngle κ (-Real.pi) = -Real.pi :=
    scaleCompressAngle_eq_self hκ0 (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith)
  have h2 : scaleCompressAngle κ Real.pi = Real.pi :=
    scaleCompressAngle_eq_self hκ0 (by rw [abs_of_pos Real.pi_pos]; linarith)
  rw [abs_lt] at hα ⊢
  exact ⟨h1 ▸ strictMono_scaleCompressAngle hκ0 hκ1 hα.1,
    h2 ▸ strictMono_scaleCompressAngle hκ0 hκ1 hα.2⟩

/-- Smooth orientation-preserving circle diffeomorphism equal to `id` on `{φ 0 > 0}` and
compressing angles by `κ ∈ (0, 1]` on `|torusUnitAngle φ| ≤ 1/2`. -/
def circleScaleCompress (κ : ℝ) (φ : Euc2) : Euc2 :=
  if φ 0 < 1 / 2 then rotAngle2D (scaleCompressAngle κ (torusUnitAngle φ)) torusAntiE0 else φ

/-- Smooth inverse of `circleScaleCompress κ` on `S¹`. -/
def circleScaleCompressInv (κ : ℝ) (ψ : Euc2) : Euc2 :=
  if ψ 0 < 1 / 2 then rotAngle2D (scaleCompressAngleInv κ (torusUnitAngle ψ)) torusAntiE0 else ψ

lemma circleScaleCompress_eq_self {κ : ℝ} (hκ0 : 0 < κ) {φ : Euc2} (hφn : ‖φ‖ = 1) (hφ0 : 0 < φ 0) :
    circleScaleCompress κ φ = φ := by
  unfold circleScaleCompress
  split_ifs with hlt
  · have h32 := abs_torusUnitAngle_gt_of_coord0_pos hφn hφ0 (by linarith)
    rw [scaleCompressAngle_eq_self hκ0 h32.le, rotAngle2D_torusUnitAngle hφn (by linarith)]
  · rfl

lemma circleScaleCompressInv_eq_self {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {ψ : Euc2}
    (hψn : ‖ψ‖ = 1) (hψ0 : 0 < ψ 0) :
    circleScaleCompressInv κ ψ = ψ := by
  unfold circleScaleCompressInv
  split_ifs with hlt
  · have h32 := abs_torusUnitAngle_gt_of_coord0_pos hψn hψ0 (by linarith)
    rw [scaleCompressAngleInv_eq_self hκ0 hκ1 h32.le, rotAngle2D_torusUnitAngle hψn (by linarith)]
  · rfl

lemma norm_circleScaleCompress (κ : ℝ) {φ : Euc2} (hφn : ‖φ‖ = 1) :
    ‖circleScaleCompress κ φ‖ = 1 := by
  unfold circleScaleCompress; split_ifs
  · rw [norm_rotAngle2D, norm_torusAntiE0]
  · exact hφn

lemma circleScaleCompress_leftInv {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {φ : Euc2} (hφn : ‖φ‖ = 1) :
    circleScaleCompressInv κ (circleScaleCompress κ φ) = φ := by
  by_cases h0 : 0 < φ 0
  · rw [circleScaleCompress_eq_self hκ0 hφn h0, circleScaleCompressInv_eq_self hκ0 hκ1 hφn h0]
  · push Not at h0
    have hlt : φ 0 < 1 / 2 := by linarith
    have hlt1 : φ 0 < 1 := by linarith
    have hc : circleScaleCompress κ φ =
        rotAngle2D (scaleCompressAngle κ (torusUnitAngle φ)) torusAntiE0 := by
      unfold circleScaleCompress; exact ite_eq_left hlt
    have hα := torusUnitAngle_abs_lt_pi φ
    have hβ := abs_scaleCompressAngle_lt_pi hκ0 hκ1 hα
    have hcos_pos : 0 ≤ Real.cos (scaleCompressAngle κ (torusUnitAngle φ)) := by
      have hα_le : |torusUnitAngle φ| ≤ Real.pi / 2 := by
        have hrot := rotAngle2D_torusUnitAngle hφn hlt1
        have h0' := congrArg (fun u : Euc2 => u 0) hrot
        rw [rotAngle2D_torusAntiE0] at h0'
        change -Real.cos (torusUnitAngle φ) = φ 0 at h0'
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
      have hβ_le : |scaleCompressAngle κ (torusUnitAngle φ)| ≤ Real.pi / 2 := by
        have h1 : |scaleCompressAngle κ (torusUnitAngle φ)| ≤ |torusUnitAngle φ| := by
          unfold scaleCompressAngle
          have hst0 : 0 ≤ Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2) :=
            Real.smoothTransition.nonneg _
          have hst1 : Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2) ≤ 1 :=
            Real.smoothTransition.le_one _
          have hκinv : 0 ≤ κ⁻¹ - 1 := by
            have : 1 ≤ κ⁻¹ := one_le_inv₀ hκ0 |>.mpr hκ1
            linarith
          have hfac_nn : 0 ≤ κ * (1 + (κ⁻¹ - 1) * Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2)) := by
            positivity
          have hfac_le : κ * (1 + (κ⁻¹ - 1) * Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2)) ≤ 1 := by
            have hstep : (κ⁻¹ - 1) * Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2) ≤ (κ⁻¹ - 1) * 1 :=
              mul_le_mul_of_nonneg_left hst1 hκinv
            calc κ * (1 + (κ⁻¹ - 1) * Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2))
                ≤ κ * (1 + (κ⁻¹ - 1) * 1) := mul_le_mul_of_nonneg_left (by linarith) hκ0.le
              _ = 1 := by field_simp [hκ0.ne']; ring
          rw [show κ * torusUnitAngle φ * (1 + (κ⁻¹ - 1) * Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2)) =
              (κ * (1 + (κ⁻¹ - 1) * Real.smoothTransition (((torusUnitAngle φ) ^ 2 - 1 / 4) / 2))) * torusUnitAngle φ by ring,
            abs_mul, abs_of_nonneg hfac_nn]
          nlinarith [abs_nonneg (torusUnitAngle φ)]
        linarith
      exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hβ_le)
    have hψ0_le : (circleScaleCompress κ φ) 0 ≤ 0 := by
      rw [hc, rotAngle2D_torusAntiE0]; change -Real.cos _ ≤ 0; linarith
    rw [circleScaleCompressInv, ite_eq_left (show (circleScaleCompress κ φ) 0 < 1 / 2 by linarith),
      hc, torusUnitAngle_rotAngle2D hβ, scaleCompressAngleInv_left hκ0 hκ1,
      rotAngle2D_torusUnitAngle hφn hlt1]

lemma circleScaleCompress_rotAngle_mul {κ α : ℝ} (hα : |α| ≤ 1 / 2) :
    circleScaleCompress κ (rotAngle2D α torusAntiE0) = rotAngle2D (κ * α) torusAntiE0 := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi],
    by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩
  have hlt : (rotAngle2D α torusAntiE0) 0 < 1 / 2 := by
    rw [rotAngle2D_torusAntiE0]; change -Real.cos α < 1 / 2; linarith
  have hα_pi : |α| < Real.pi := by linarith [Real.two_le_pi]
  unfold circleScaleCompress
  rw [ite_eq_left hlt, torusUnitAngle_rotAngle2D hα_pi, scaleCompressAngle_eq_mul hα]

lemma contDiffAt_circleScaleCompress_comp {κ : ℝ} (hκ0 : 0 < κ) {f : Euc4 → Euc2} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hunit : ∀ᶠ w in 𝓝 z, ‖f w‖ = 1) :
    ContDiffAt ℝ ∞ (circleScaleCompress κ ∘ f) z := by
  have hrotA : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  by_cases h0 : (f z) 0 < 1 / 2
  · have hopen : IsOpen {u : Euc2 | u 0 < 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
    have hev : (circleScaleCompress κ ∘ f) =ᶠ[𝓝 z]
        fun w => rotAngle2D (scaleCompressAngle κ (torusUnitAngle (f w))) torusAntiE0 := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)] with w hw
      exact ite_eq_left hw
    have htu : ContDiffAt ℝ ∞ torusUnitAngle (f z) :=
      contDiffOn_torusUnitAngle.contDiffAt
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
          (show (f z) 0 < 1 by linarith))
    exact (hrotA.contDiffAt.comp _ ((contDiff_scaleCompressAngle κ).contDiffAt.comp _ (htu.comp z hf))).congr_of_eventuallyEq hev
  · push Not at h0
    have hopen : IsOpen {u : Euc2 | 0 < u 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hev : (circleScaleCompress κ ∘ f) =ᶠ[𝓝 z] f := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show 0 < (f z) 0 by linarith)), hunit] with w hw hun
      exact circleScaleCompress_eq_self hκ0 hun hw
    exact hf.congr_of_eventuallyEq hev

lemma contDiffAt_circleScaleCompressInv_comp {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {f : Euc4 → Euc2} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hunit : ∀ᶠ w in 𝓝 z, ‖f w‖ = 1) :
    ContDiffAt ℝ ∞ (circleScaleCompressInv κ ∘ f) z := by
  have hrotA : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  by_cases h0 : (f z) 0 < 1 / 2
  · have hopen : IsOpen {u : Euc2 | u 0 < 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
    have hev : (circleScaleCompressInv κ ∘ f) =ᶠ[𝓝 z]
        fun w => rotAngle2D (scaleCompressAngleInv κ (torusUnitAngle (f w))) torusAntiE0 := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)] with w hw
      exact ite_eq_left hw
    have htu : ContDiffAt ℝ ∞ torusUnitAngle (f z) :=
      contDiffOn_torusUnitAngle.contDiffAt
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
          (show (f z) 0 < 1 by linarith))
    exact (hrotA.contDiffAt.comp _ ((contDiff_scaleCompressAngleInv hκ0 hκ1).contDiffAt.comp _ (htu.comp z hf))).congr_of_eventuallyEq hev
  · push Not at h0
    have hopen : IsOpen {u : Euc2 | 0 < u 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hev : (circleScaleCompressInv κ ∘ f) =ᶠ[𝓝 z] f := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show 0 < (f z) 0 by linarith)), hunit] with w hw hun
      exact circleScaleCompressInv_eq_self hκ0 hκ1 hun hw
    exact hf.congr_of_eventuallyEq hev

/-- Generalized exterior linking torus embedding with compression ratio `κ ∈ (0, 1]`. -/
def extTorusMap4D_scale (side : Bool) (ε η θ_shift κ : ℝ) (z : Euc4) : Euc4 :=
  let θ_m := torusThickInvTheta z
  let φ_m := torusThickInvPhi z
  let v_m := torusThickInvV z
  let rad := 1 + ε + η * v_m 0
  let fixedAng := rotAngle2D (θ_shift - η * v_m 1) torusAntiE0
  let v_out := (if side then -rad else rad) • circleScaleCompress κ φ_m
  if side then torusThickMap (-θ_m) fixedAng v_out
  else torusThickMap fixedAng (-θ_m) v_out

/-- Explicit smooth inverse of `extTorusMap4D_scale`. -/
def extTorusMapInv4D_scale (side : Bool) (ε η θ_shift κ : ℝ) (y : Euc4) : Euc4 :=
  let fixedAng := if side then torusThickInvPhi y else torusThickInvTheta y
  let θ_m := -(if side then torusThickInvTheta y else torusThickInvPhi y)
  let v_out := torusThickInvV y
  let rad := ‖v_out‖
  let φ_m := circleScaleCompressInv κ ((if side then -rad⁻¹ else rad⁻¹) • v_out)
  let v_m : Euc2 := WithLp.toLp 2 ![(rad - 1 - ε) / η, (θ_shift - torusUnitAngle fixedAng) / η]
  torusThickMap θ_m φ_m v_m

private lemma extShift_wide_torus_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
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

lemma extTorusMap4D_scale_torusInv (side : Bool) {ε η θ_shift κ : ℝ}
    (_hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    extTorusMap4D_scale side ε η θ_shift κ z ∈ torusThickOpenDom ∧
    torusThickInvTheta (extTorusMap4D_scale side ε η θ_shift κ z) =
      (if side then -(torusThickInvTheta z)
        else rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0) ∧
    torusThickInvPhi (extTorusMap4D_scale side ε η θ_shift κ z) =
      (if side then rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0
        else -(torusThickInvTheta z)) ∧
    torusThickInvV (extTorusMap4D_scale side ε η θ_shift κ z) =
      (if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
        circleScaleCompress κ (torusThickInvPhi z) ∧
    ‖torusThickInvV (extTorusMap4D_scale side ε η θ_shift κ z)‖ = 1 + ε + η * (torusThickInvV z) 0 ∧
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
  have hchc1 : ‖circleScaleCompress κ (torusThickInvPhi z)‖ = 1 := norm_circleScaleCompress κ hφ1
  have hv_norm : ‖(if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
      circleScaleCompress κ (torusThickInvPhi z)‖ = 1 + ε + η * (torusThickInvV z) 0 := by
    rw [norm_smul, Real.norm_eq_abs, hchc1, mul_one]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_of_pos (show 0 < 1 + ε + η * (torusThickInvV z) 0 by linarith)]
    · simp only [↓reduceIte, abs_neg, abs_of_pos (show 0 < 1 + ε + η * (torusThickInvV z) 0 by linarith)]
  have hv_lt2 : ‖(if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
      circleScaleCompress κ (torusThickInvPhi z)‖ < 2 := by rw [hv_norm]; exact hrad_lt2
  have hinv : extTorusMap4D_scale side ε η θ_shift κ z ∈ torusThickOpenDom ∧
      torusThickInvTheta (extTorusMap4D_scale side ε η θ_shift κ z) =
        (if side then -(torusThickInvTheta z)
          else rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0) ∧
      torusThickInvPhi (extTorusMap4D_scale side ε η θ_shift κ z) =
        (if side then rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0
          else -(torusThickInvTheta z)) ∧
      torusThickInvV (extTorusMap4D_scale side ε η θ_shift κ z) =
        (if side then -(1 + ε + η * (torusThickInvV z) 0) else 1 + ε + η * (torusThickInvV z) 0) •
          circleScaleCompress κ (torusThickInvPhi z) := by
    unfold extTorusMap4D_scale; dsimp only
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact extShift_wide_torus_inv hfix1 hneg1 (by simpa using hv_lt2)
    · simp only [↓reduceIte]
      have h := extShift_wide_torus_inv (θ := -(torusThickInvTheta z))
        (φ := rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0)
        (v := -(1 + ε + η * (torusThickInvV z) 0) • circleScaleCompress κ (torusThickInvPhi z))
        hneg1 hfix1 (by simpa [neg_smul] using hv_lt2)
      simpa [neg_smul] using h
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, by rw [hinv.2.2.2, hv_norm], hrad_gt1, hrad_lt2⟩

lemma extTorusMap4D_scale_leftInv (side : Bool) {ε η θ_shift κ : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    extTorusMapInv4D_scale side ε η θ_shift κ (extTorusMap4D_scale side ε η θ_shift κ z) = z := by
  obtain ⟨_, hθ, hφ, hv, hvn, hrad1, _⟩ := extTorusMap4D_scale_torusInv side hε0 hη0 hηε hεhi hz
  obtain ⟨_, hφ1⟩ := torusThickInv_unit_on_dom hz.1
  have hv1 : |(torusThickInvV z) 1| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) 1).trans_lt hz.2
  have hang_lt : |θ_shift - η * (torusThickInvV z) 1| < Real.pi := by
    have h1 : |θ_shift - η * (torusThickInvV z) 1| ≤ |θ_shift| + |η * (torusThickInvV z) 1| := abs_sub _ _
    rw [abs_mul, abs_of_pos hη0] at h1; nlinarith
  have hfixed : (if side then torusThickInvPhi (extTorusMap4D_scale side ε η θ_shift κ z)
      else torusThickInvTheta (extTorusMap4D_scale side ε η θ_shift κ z)) =
      rotAngle2D (θ_shift - η * (torusThickInvV z) 1) torusAntiE0 := by
    rw [hθ, hφ]; cases side <;> rfl
  have hneg_th : -(if side then torusThickInvTheta (extTorusMap4D_scale side ε η θ_shift κ z)
      else torusThickInvPhi (extTorusMap4D_scale side ε η θ_shift κ z)) = torusThickInvTheta z := by
    rw [hθ, hφ]; cases side <;> simp
  have hrad_pos : 0 < 1 + ε + η * (torusThickInvV z) 0 := by linarith
  have hphi_rec : (if side then -‖torusThickInvV (extTorusMap4D_scale side ε η θ_shift κ z)‖⁻¹
        else ‖torusThickInvV (extTorusMap4D_scale side ε η θ_shift κ z)‖⁻¹) •
      torusThickInvV (extTorusMap4D_scale side ε η θ_shift κ z) =
      circleScaleCompress κ (torusThickInvPhi z) := by
    rw [hvn, hv, smul_smul]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_mul_cancel₀ hrad_pos.ne', one_smul]
    · simp only [↓reduceIte, neg_mul_neg, inv_mul_cancel₀ hrad_pos.ne', one_smul]
  unfold extTorusMapInv4D_scale; dsimp only
  rw [hfixed, hneg_th, hphi_rec, circleScaleCompress_leftInv hκ0 hκ1 hφ1, hvn,
    torusUnitAngle_rotAngle2D hang_lt]
  have hv_eq : (WithLp.toLp 2 ![((1 + ε + η * (torusThickInvV z) 0) - 1 - ε) / η,
      (θ_shift - (θ_shift - η * (torusThickInvV z) 1)) / η] : Euc2) = torusThickInvV z := by
    ext i; fin_cases i
    · change ((1 + ε + η * (torusThickInvV z) 0) - 1 - ε) / η = (torusThickInvV z) 0
      field_simp [hη0.ne']; ring
    · change (θ_shift - (θ_shift - η * (torusThickInvV z) 1)) / η = (torusThickInvV z) 1
      field_simp [hη0.ne']; ring
  rw [hv_eq, torusThickMap_torusThickInv hz.1]

lemma contDiffOn_extTorusMap4D_scale (side : Bool) {ε η θ_shift κ : ℝ} (hκ0 : 0 < κ) :
    ContDiffOn ℝ ∞ (extTorusMap4D_scale side ε η θ_shift κ) extTorusDom := by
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
  have hchc : ContDiffAt ℝ ∞ (fun w => circleScaleCompress κ (torusThickInvPhi w)) z :=
    contDiffAt_circleScaleCompress_comp hκ0 hφ (by
      filter_upwards [isOpen_torusThickOpenDom.mem_nhds hdom] with w hw
      exact (torusThickInv_unit_on_dom hw).2)
  have hvout : ContDiffAt ℝ ∞ (fun w =>
      (if side then -(1 + ε + η * (torusThickInvV w) 0) else 1 + ε + η * (torusThickInvV w) 0) •
        circleScaleCompress κ (torusThickInvPhi w)) z := by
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
  have hcd_all : ContDiffAt ℝ ∞ (extTorusMap4D_scale side ε η θ_shift κ) z := by
    have hEq : extTorusMap4D_scale side ε η θ_shift κ = fun w =>
        euc2ProdToEuc4
          ((1 + (1 / 4 : ℝ) * ((if side then -(1 + ε + η * (torusThickInvV w) 0) else 1 + ε + η * (torusThickInvV w) 0) •
              circleScaleCompress κ (torusThickInvPhi w)) 0) •
            (if side then -(torusThickInvTheta w) else rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0),
           (1 + (1 / 4 : ℝ) * ((if side then -(1 + ε + η * (torusThickInvV w) 0) else 1 + ε + η * (torusThickInvV w) 0) •
              circleScaleCompress κ (torusThickInvPhi w)) 1) •
            (if side then rotAngle2D (θ_shift - η * (torusThickInvV w) 1) torusAntiE0 else -(torusThickInvTheta w))) := by
      funext w; unfold extTorusMap4D_scale; dsimp only; cases side <;> rfl
    rw [hEq]
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((contDiffAt_const.add (contDiffAt_const.mul hvout0)).smul hth_out).prodMk
       ((contDiffAt_const.add (contDiffAt_const.mul hvout1)).smul hph_out))
  exact hcd_all.contDiffWithinAt

lemma contDiffAt_extTorusMapInv4D_scale (side : Bool) {ε η θ_shift κ : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    ContDiffAt ℝ ∞ (extTorusMapInv4D_scale side ε η θ_shift κ) (extTorusMap4D_scale side ε η θ_shift κ z) := by
  set y := extTorusMap4D_scale side ε η θ_shift κ z
  obtain ⟨hdom, hθy, hφy, _, hvn, hrad1, _⟩ := extTorusMap4D_scale_torusInv side hε0 hη0 hηε hεhi hz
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
      circleScaleCompressInv κ ((if side then -‖torusThickInvV q‖⁻¹ else ‖torusThickInvV q‖⁻¹) • torusThickInvV q)) y :=
    contDiffAt_circleScaleCompressInv_comp hκ0 hκ1 hunit_at hunit_ev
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
  have htu_at : ContDiffAt ℝ ∞ (fun q => torusUnitAngle (if side then torusThickInvPhi q else torusThickInvTheta q)) y :=
    ContDiffAt.comp y (f := fun q => if side then torusThickInvPhi q else torusThickInvTheta q) (g := torusUnitAngle)
      (contDiffOn_torusUnitAngle.contDiffAt
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds hfix0_lt))
      hfixed_at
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

lemma extTorusMap4D_scale_injOn (side : Bool) {ε η θ_shift κ : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    InjOn (extTorusMap4D_scale side ε η θ_shift κ) extTorusDom := fun x hx y hy h => by
  rw [← extTorusMap4D_scale_leftInv side hε0 hη0 hηε hεhi hθsh hκ0 hκ1 hx,
    ← extTorusMap4D_scale_leftInv side hε0 hη0 hηε hεhi hθsh hκ0 hκ1 hy, h]

lemma extTorusMap4D_scale_bijective_fderiv (side : Bool) {ε η θ_shift κ : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {z : Euc4} (hz : z ∈ extTorusDom) :
    Function.Bijective (fderiv ℝ (extTorusMap4D_scale side ε η θ_shift κ) z) := by
  have hF := ((contDiffOn_extTorusMap4D_scale side (ε := ε) (η := η) (θ_shift := θ_shift) hκ0).contDiffAt
    (isOpen_extTorusDom.mem_nhds hz)).differentiableAt (by simp)
  have hG := (contDiffAt_extTorusMapInv4D_scale side hε0 hη0 hηε hεhi hθsh hκ0 hκ1 hz).differentiableAt (by simp)
  have hLeft : (extTorusMapInv4D_scale side ε η θ_shift κ ∘ extTorusMap4D_scale side ε η θ_shift κ) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_extTorusDom.mem_nhds hz] with w hw
    exact extTorusMap4D_scale_leftInv side hε0 hη0 hηε hεhi hθsh hκ0 hκ1 hw
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ (extTorusMap4D_scale side ε η θ_shift κ) z) := fun u v huv => by
    have ha (x : Euc4) : fderiv ℝ (extTorusMapInv4D_scale side ε η θ_shift κ)
        (extTorusMap4D_scale side ε η θ_shift κ z)
        (fderiv ℝ (extTorusMap4D_scale side ε η θ_shift κ) z x) = x :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- Generalized `OpenChart4D_A4 M` for `S.torusMap j ∘ extTorusMap4D_scale side ε η θ_shift κ`. -/
def extTorusOpenChart_scale_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor) (hWtor_dom : W_tor ⊆ S.torusOpenDom j)
    (hWtor_inj : Set.InjOn (S.torusMap j) W_tor)
    {ε η θ_shift κ : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hθsh : |θ_shift| + 2 * η < Real.pi) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    OpenChart4D_A4 M where
  map := S.torusMap j ∘ extTorusMap4D_scale side ε η θ_shift κ
  dom := extTorusDom ∩ extTorusMap4D_scale side ε η θ_shift κ ⁻¹' W_tor
  isOpen_dom := (contDiffOn_extTorusMap4D_scale side hκ0).continuousOn.isOpen_inter_preimage
    isOpen_extTorusDom hWtor_open
  smooth_on := ((S.contMDiffOn_torusMap j).mono hWtor_dom).comp
    ((contDiffOn_extTorusMap4D_scale side hκ0).contMDiffOn.mono inter_subset_left) inter_subset_right
  regular := fun z hz => by
    let c := chartAt Euc4 (S.torusMap j (extTorusMap4D_scale side ε η θ_shift κ z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.torusMap j (extTorusMap4D_scale side ε η θ_shift κ z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (extTorusMap4D_scale side ε η θ_shift κ z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds (hWtor_dom hz.2))))
    have hMcd := (contDiffOn_extTorusMap4D_scale side (ε := ε) (η := η) (θ_shift := θ_shift) hκ0).contDiffAt
      (isOpen_extTorusDom.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ extTorusMap4D_scale side ε η θ_shift κ) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ (hWtor_dom hz.2)).comp
      (extTorusMap4D_scale_bijective_fderiv side hε0 hη0 hηε hεhi hθsh hκ0 hκ1 hz.1)
  injective := fun z₁ hz₁ z₂ hz₂ hEq =>
    extTorusMap4D_scale_injOn side hε0 hη0 hηε hεhi hθsh hκ0 hκ1 hz₁.1 hz₂.1 (hWtor_inj hz₁.2 hz₂.2 hEq)

end ScaleCompress

end Poincare4DModern.Core
