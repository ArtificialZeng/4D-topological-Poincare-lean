import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D

/-!
# SwBBPush Module 02: Real-Chart `signedWallFrame` Pullback at Actual Stage-1 B-Partner Hits & `V3B` Splicing

Addresses the external audit (`#252`): pulls the two-sided regular `signedWallFrame`
`(r, w, n₁, n₂) ↦ (r, θ₀ + e n₁, w * cos(θ + e n₂) / cos θ, sin(θ + e n₂))`
directly into the **REAL Stage-4 manifold chart** `(Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmMeridianBExt`
at an **ACTUAL Stage-1 `.parallelTorus` B-partner attaching circle** (`S1.isParTorus k j'`, `w₁ = -8 α`),
and establishes:
1. **`swBBPush_signedWallFrame_bij_fderiv` & `swBBPush_signedWallFrame_excess`**:
   global `C^∞` regularity, exact two-sided `Bijective (fderiv ℝ ...)` (no orientation flip on negative
   flank `w < 0`), `InjOn`, and exact fiber-invariant algebraic excess identity on `|θ + e n₂| < π/2`.
2. **`swBBPush_realWallChart_mem_v6KbB_iff` & `swBBPush_realWallChart_regular_and_injOn`**:
   on the open real-chart wall domain `U_real = {3/4 < p 0 < 5/4, |p 1| < 1, |p 2| < 2, |p 3| < 2}`,
   the real Stage-4 chart `swBBPushRealWallChart Qv l θ_base` is `ContMDiffOn ∞`, `InjOn`, has
   regular `Bijective` derivative in `(Qv.Q.cornerChart l).chart.e`, and satisfies the **EXACT `↔`
   membership characterization against REAL full-width `v6StepDKbB Qv`**:
   `swBBPushRealWallChart Qv l θ_base p ∈ v6StepDKbB Qv ↔ p 0 = 1 ∧ p 2 ^ 2 + p 3 ^ 2 ≤ 1`.
3. **`swBBPush_realBPartner_signedWallFrame_pullback`**:
   for ANY actual Stage-1 `.parallelTorus` B-partner `(k, j)` (`hpar : S1.isParTorus k (j.cast hG)`)
   and ANY attaching point `u : BoundaryS1`, the pulled-back wall map `swBBPushRealBPartnerWallMap`:
   - hits the **ACTUAL Stage-1 B-partner attaching core** `cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j) u`
     at `z = ![1, 0, 0, 0]` (`Sub25BInj_04B.sub25BInj_parBBridge_t1_eq_parB_attachCore`);
   - is `ContMDiffOn ∞`, `InjOn`, and has `Bijective` derivative in `(Qv.Q.cornerChart l).chart.e`
     on the full open patch `{3/4 < r < 5/4, |w| ≤ 5/4, |n₁| ≤ 1, |n₂| ≤ 1}` (both positive and negative flanks);
   - satisfies **FULL `ClosedD2` `hFiber_iff` against REAL full-width `v6StepDKbB Qv`**:
     `∀ n : ClosedD2, F ![r, w, n.1 0, n.1 1] ∈ v6StepDKbB Qv ↔ (r = 1 ∧ w ^ 2 + (8 * α) ^ 2 ≤ 1) ↔ F ![r, w, 0, 0] ∈ v6StepDKbB Qv`.
4. **`swBBPush_stagePaths_of_realBPartner_signedWallPatches`**:
   explicit splicing of finite disjoint local B-partner `signedWallFrame` patches inside `{‖u‖ < 3/4}`
   with exterior & `3/4 ≤ ‖u‖ < 1` outer-collar `v6StepDKbB Qv`-avoidance directly into compiled
   `CdxAstraV3B_01H1.cdxAstraV3B_stagePaths_of_local_wall_charts → CdxAstraV3BStagePaths st (v6StepDKbB Qv)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Two-Sided Regular `signedWallFrame` & Explicit `C^∞` Left Inverse -/

section SignedWallFrame

/-- Two-sided regular wall-preserving frame `(r, w, n₁, n₂) ↦ (r, θ₀ + e n₁, w cos(θ + e n₂)/cos θ, sin(θ + e n₂))`. -/
def swBBPushSignedWallFrame (θ θ₀ e : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, θ₀ + e * z 2,
    z 1 * (Real.cos (θ + e * z 3) / Real.cos θ),
    Real.sin (θ + e * z 3)]

/-- Explicit smooth inverse of `swBBPushSignedWallFrame` on `|θ + e z 3| < π / 2`. -/
def swBBPushSignedWallFrameInv (θ θ₀ e : ℝ) (p : Euc4) : Euc4 :=
  WithLp.toLp 2 ![p 0, p 2 * (Real.cos θ / Real.cos (Real.arcsin (p 3))),
    (p 1 - θ₀) / e, (Real.arcsin (p 3) - θ) / e]

lemma swBBPush_signedWallFrame_contDiff (θ θ₀ e : ℝ) :
    ContDiff ℝ ∞ (swBBPushSignedWallFrame θ θ₀ e) := by
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 =>
      ![z 0, θ₀ + e * z 2,
        z 1 * (Real.cos (θ + e * z 3) / Real.cos θ),
        Real.sin (θ + e * z 3)]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact contDiff_const.add
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
        ((Real.contDiff_cos.comp (contDiff_const.add
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))).div_const _)
    · exact Real.contDiff_sin.comp (contDiff_const.add
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Exact algebraic excess identity: fiberwise sign of `p 2 ^ 2 + p 3 ^ 2 - 1` is independent of `(z 2, z 3)`. -/
lemma swBBPush_signedWallFrame_excess {θ : ℝ} (hcos : Real.cos θ ≠ 0) (θ₀ e : ℝ) (z : Euc4) :
    let p := swBBPushSignedWallFrame θ θ₀ e z
    p 2 ^ 2 + p 3 ^ 2 - 1 =
      (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * (z 1 ^ 2 + Real.sin θ ^ 2 - 1) := by
  intro p
  have hcs1 : Real.cos (θ + e * z 3) ^ 2 + Real.sin (θ + e * z 3) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcs0 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hdiv : (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * Real.cos θ ^ 2 =
      Real.cos (θ + e * z 3) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hcos)]
  simp only [p, swBBPushSignedWallFrame, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hcs1 - (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * hcs0 + hdiv

lemma swBBPush_signedWallFrame_leftInv {θ θ₀ e : ℝ} (hcos : Real.cos θ ≠ 0) (he : e ≠ 0)
    {z : Euc4} (hlo : -(Real.pi / 2) < θ + e * z 3) (hhi : θ + e * z 3 < Real.pi / 2) :
    swBBPushSignedWallFrameInv θ θ₀ e (swBBPushSignedWallFrame θ θ₀ e z) = z := by
  have hcos' : Real.cos (θ + e * z 3) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  have harc : Real.arcsin (Real.sin (θ + e * z 3)) = θ + e * z 3 :=
    Real.arcsin_sin hlo.le hhi.le
  ext i
  fin_cases i
  · simp [swBBPushSignedWallFrameInv, swBBPushSignedWallFrame]
  · simp only [swBBPushSignedWallFrameInv, swBBPushSignedWallFrame, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, harc]
    field_simp [hcos, hcos']
  · simp only [swBBPushSignedWallFrameInv, swBBPushSignedWallFrame, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [he]; ring
  · simp only [swBBPushSignedWallFrameInv, swBBPushSignedWallFrame, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, harc]
    field_simp [he]; ring

lemma swBBPush_signedWallFrame_injOn {θ θ₀ e : ℝ} (hcos : Real.cos θ ≠ 0) (he : e ≠ 0) :
    Set.InjOn (swBBPushSignedWallFrame θ θ₀ e)
      {z : Euc4 | -(Real.pi / 2) < θ + e * z 3 ∧ θ + e * z 3 < Real.pi / 2} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 := swBBPush_signedWallFrame_leftInv hcos he hz₁.1 hz₁.2
  have h2 := swBBPush_signedWallFrame_leftInv hcos he hz₂.1 hz₂.2
  rw [← h1, ← h2, hEq]

lemma swBBPush_signedWallFrame_bij_fderiv {θ θ₀ e : ℝ} (hcos : Real.cos θ ≠ 0) (he : e ≠ 0)
    {z : Euc4} (hlo : -(Real.pi / 2) < θ + e * z 3) (hhi : θ + e * z 3 < Real.pi / 2) :
    Function.Bijective (fderiv ℝ (swBBPushSignedWallFrame θ θ₀ e) z) := by
  let F := swBBPushSignedWallFrame θ θ₀ e
  let G := swBBPushSignedWallFrameInv θ θ₀ e
  let U : Set Euc4 := {y : Euc4 | -(Real.pi / 2) < θ + e * y 3 ∧ θ + e * y 3 < Real.pi / 2}
  have hU_open : IsOpen U := by
    have hc : Continuous (fun y : Euc4 => θ + e * y 3) :=
      continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hEv : (G ∘ F) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU_open.mem_nhds ⟨hlo, hhi⟩) fun y hy =>
      swBBPush_signedWallFrame_leftInv hcos he hy.1 hy.2
  have hF_diff : DifferentiableAt ℝ F z :=
    (swBBPush_signedWallFrame_contDiff θ θ₀ e).differentiable (by simp) z
  have hG_diff : DifferentiableAt ℝ G (F z) := by
    have hsin_lt : Real.sin (θ + e * z 3) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨hlo.le, hhi.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hhi
    have hsin_gt : -1 < Real.sin (θ + e * z 3) := by
      have : -1 = Real.sin (-(Real.pi / 2)) := by rw [Real.sin_neg, Real.sin_pi_div_two]
      rw [this]
      exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hlo.le, hhi.le⟩ hlo
    have hFz3 : (F z) 3 = Real.sin (θ + e * z 3) := by
      simp [F, swBBPushSignedWallFrame]
    have harc_diff : DifferentiableAt ℝ (fun p : Euc4 => Real.arcsin (p 3)) (F z) :=
      (Real.hasDerivAt_arcsin (by rw [hFz3]; linarith) (by rw [hFz3]; linarith)).differentiableAt.comp
        (F z) (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).differentiableAt
    have hcos_ne : Real.cos (Real.arcsin ((F z) 3)) ≠ 0 := by
      rw [hFz3, Real.arcsin_sin hlo.le hhi.le]
      exact (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
    have hpi : DifferentiableAt ℝ (fun p : Euc4 =>
        ![p 0, p 2 * (Real.cos θ / Real.cos (Real.arcsin (p 3))),
          (p 1 - θ₀) / e, (Real.arcsin (p 3) - θ) / e]) (F z) := by
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt.mul
          (differentiableAt_const _ |>.div ((Real.differentiableAt_cos).comp _ harc_diff) hcos_ne)
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt.sub
          (differentiableAt_const _)).div_const e
      · exact (harc_diff.sub (differentiableAt_const _)).div_const e
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.differentiableAt.comp (F z) hpi
  have hcomp : (fderiv ℝ G (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hG_diff hF_diff, hEv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ h => by
    have := congrArg (fun w => (fderiv ℝ G (F z)) w) h
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (this.trans h2)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end SignedWallFrame

/-! ## Section 2: Real Stage-4 Wall Chart (`scaledEmbed ∘ swarmMeridianBExt`) & Exact `v6StepDKbB` IFF -/

section RealWallChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Open wall-chart coordinate domain `U_real = {3/4 < p 0 < 5/4, |p 1| < 1, |p 2| < 2, |p 3| < 2}`. -/
def swBBPushRealWallDom : Set Euc4 :=
  {p : Euc4 | 3 / 4 < p 0 ∧ p 0 < 5 / 4 ∧ |p 1| < 1 ∧ |p 2| < 2 ∧ |p 3| < 2}

/-- Model-level real wall chart into `Euc4` via `swarmMeridianBExt` in polar-by-transverse coordinates. -/
def swBBPushRealWallChartModel (θ_base : Euc 2) (p : Euc4) : Euc4 :=
  swarmMeridianBExt (euc2ProdToEuc4 (p 0 • rotAngle2D (p 1) θ_base, WithLp.toLp 2 ![p 2, p 3]))

/-- Real Stage-4 manifold wall chart `(Qv.Q.cornerChart l).chart.scaledEmbed ∘ swBBPushRealWallChartModel`. -/
def swBBPushRealWallChart (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    (θ_base : Euc 2) (p : Euc4) : M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed (swBBPushRealWallChartModel θ_base p)

private lemma swBBPush_cos_sub_sin_gt_half_quarter {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma swBBPush_strictMonoOn_cos_add_sin_quarter :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t)).deriv]
  linarith [swBBPush_cos_sub_sin_gt_half_quarter (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)]

private lemma swBBPush_rotAngle2D_shift_injOn_quarter {s t : ℝ} (hs : |s| ≤ 1 / 4) (ht : |t| ≤ 1 / 4)
    (hEq : rotAngle2D (swarmShiftAngle s) torusBaseE0 =
      rotAngle2D (swarmShiftAngle t) torusBaseE0) : s = t := by
  have hsin : Real.sin (swarmShiftAngle s) = Real.sin (swarmShiftAngle t) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hEq
  have hpi := Real.two_le_pi
  have hmem (x : ℝ) (hx : |x| ≤ 1 / 4) :
      swarmShiftAngle x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    unfold swarmShiftAngle
    have hxs := Real.abs_sin_le_abs.trans hx
    have hx1 := abs_le.mp hx
    have hxs1 := abs_le.mp hxs
    exact ⟨by linarith, by linarith⟩
  exact strictMono_swarmShiftAngle.injective
    (Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht) hsin)

private lemma swBBPush_rotAngle2D_injOn_unit {θ_base : Euc 2} (hθ : ‖θ_base‖ = 1)
    {φ₁ φ₂ : ℝ} (h1 : |φ₁| < 1) (h2 : |φ₂| < 1)
    (hEq : rotAngle2D φ₁ θ_base = rotAngle2D φ₂ θ_base) : φ₁ = φ₂ := by
  have hrot : rotAngle2D (φ₁ - φ₂) θ_base = θ_base := by
    have h := congrArg (rotAngle2D (-φ₂)) hEq
    rw [rotAngle2D_add, rotAngle2D_add, neg_add_cancel, rotAngle2D_zero] at h
    simpa [sub_eq_add_neg, add_comm] using h
  have hinner : ⟪rotAngle2D (φ₁ - φ₂) θ_base, θ_base⟫_ℝ = Real.cos (φ₁ - φ₂) * ‖θ_base‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [rotAngle2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial, Real.norm_eq_abs, sq_abs]
    ring
  have hself : ⟪θ_base, θ_base⟫_ℝ = ‖θ_base‖ ^ 2 := real_inner_self_eq_norm_sq θ_base
  have hcos1 : Real.cos (φ₁ - φ₂) = 1 := by
    rw [hrot, hself, hθ] at hinner; linarith
  have habs_lt : |φ₁ - φ₂| < 2 := by
    have h1' := abs_le.mp h1.le
    have h2' := abs_le.mp h2.le
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp h1, abs_lt.mp h2]
  have hpi := Real.two_le_pi
  have hcos_abs : Real.cos |φ₁ - φ₂| = Real.cos 0 := by rw [Real.cos_abs, Real.cos_zero, hcos1]
  have habs0 : |φ₁ - φ₂| = 0 :=
    Real.strictAntiOn_cos.injOn ⟨abs_nonneg _, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩ hcos_abs
  linarith [abs_eq_zero.mp habs0]

private lemma swBBPush_contDiff_rotAngle2D (θ_base : Euc 2) :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t θ_base) := by
  have hEq : (fun t : ℝ => rotAngle2D t θ_base) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos t * θ_base 0 - Real.sin t * θ_base 1,
          Real.sin t * θ_base 0 + Real.cos t * θ_base 1] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
  · exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)

lemma swBBPush_contDiff_realWallChartModel (θ_base : Euc 2) :
    ContDiff ℝ ∞ (swBBPushRealWallChartModel θ_base) := by
  unfold swBBPushRealWallChartModel
  have hu : ContDiff ℝ ∞ (fun p : Euc4 => p 0 • rotAngle2D (p 1) θ_base) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.smul
      ((swBBPush_contDiff_rotAngle2D θ_base).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  have hw : ContDiff ℝ ∞ (fun p : Euc4 => (WithLp.toLp 2 ![p 2, p 3] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact contDiff_swarmMeridianBExt.comp (euc2ProdToEuc4CLM.contDiff.comp (hu.prodMk hw))

lemma swBBPush_realWallChartModel_mem_ball2 {θ_base : Euc 2} (hθ : ‖θ_base‖ = 1)
    {p : Euc4} (hp : p ∈ swBBPushRealWallDom) :
    swBBPushRealWallChartModel θ_base p ∈ Metric.ball (0 : Euc4) 2 := by
  rcases hp with ⟨hp0_lo, hp0_hi, _, _, _⟩
  rw [mem_ball_zero_iff]
  let r₁ := 1 - (Real.cos (p 3 / 8) + Real.sin (p 3 / 8)) / 64
  let r₂ := 1 - (Real.cos (p 3 / 8) - Real.sin (p 3 / 8)) / 64
  have hc := abs_le.mp (Real.abs_cos_le_one (p 3 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one (p 3 / 8))
  have hr1_nn : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr1_le : r₁ ≤ 33 / 32 := by dsimp [r₁]; linarith
  have hr2_nn : 0 ≤ r₂ := by dsimp [r₂]; linarith
  have hr2_le : r₂ ≤ 33 / 32 := by dsimp [r₂]; linarith
  have hnorm_fst : ‖r₁ • rotAngle2D (swarmShiftAngle (p 2 / 8)) torusBaseE0‖ = r₁ := by
    rw [norm_smul, Real.norm_of_nonneg hr1_nn, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hnorm_snd : ‖r₂ • swarmDiskShift2D (-(p 0 • rotAngle2D (p 1) θ_base))‖ = r₂ * p 0 := by
    rw [norm_smul, Real.norm_of_nonneg hr2_nn, norm_swarmDiskShift2D, norm_neg,
      norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hθ, mul_one]
  have hsq : ‖swBBPushRealWallChartModel θ_base p‖ ^ 2 = r₁ ^ 2 + (r₂ * p 0) ^ 2 := by
    have hsplit : ∀ (a b : Euc 2), ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := fun a b => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc2ProdToEuc4]; ring
    change ‖euc2ProdToEuc4 (r₁ • rotAngle2D (swarmShiftAngle (p 2 / 8)) torusBaseE0,
      r₂ • swarmDiskShift2D (-(p 0 • rotAngle2D (p 1) θ_base)))‖ ^ 2 = _
    rw [hsplit, hnorm_fst, hnorm_snd]
  have hlt4 : r₁ ^ 2 + (r₂ * p 0) ^ 2 < 4 := by
    have h1 : r₁ ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith
    have h2 : r₂ * p 0 < (33 / 32 : ℝ) * (5 / 4) := by nlinarith
    have h3 : (r₂ * p 0) ^ 2 < ((33 / 32 : ℝ) * (5 / 4)) ^ 2 := by nlinarith
    linarith
  nlinarith [norm_nonneg (swBBPushRealWallChartModel θ_base p)]

lemma swBBPush_realWallChartModel_injOn {θ_base : Euc 2} (hθ : ‖θ_base‖ = 1) :
    Set.InjOn (swBBPushRealWallChartModel θ_base) swBBPushRealWallDom := by
  intro p hp q hq hEq
  rcases hp with ⟨hp0_lo, _, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0_lo, _, hq1, hq2, hq3⟩
  have hdiv4 (x : ℝ) (hx : |x| < 2) : |x / 8| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1p (x : ℝ) : 0 < 1 - (Real.cos (x / 8) + Real.sin (x / 8)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (x / 8))).2, (abs_le.mp (Real.abs_sin_le_one (x / 8))).2]
  have hr2p (x : ℝ) : 0 < 1 - (Real.cos (x / 8) - Real.sin (x / 8)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (x / 8))).2, (abs_le.mp (Real.abs_sin_le_one (x / 8))).1]
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  simp only [swBBPushRealWallChartModel, swarmMeridianBExt, euc4FstCLM, euc4SndCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have hn1 := congrArg norm h1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr1p (p 3)).le, Real.norm_of_nonneg (hr1p (q 3)).le,
    norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hn1
  have hp3q3 : p 3 = q 3 := by
    have hdiv := swBBPush_strictMonoOn_cos_add_sin_quarter.injOn
      (abs_le.mp (hdiv4 (p 3) hp3)) (abs_le.mp (hdiv4 (q 3) hq3)) (by linarith)
    linarith
  rw [hp3q3] at h1
  have hp2q2 : p 2 = q 2 := by
    have hdiv := swBBPush_rotAngle2D_shift_injOn_quarter (hdiv4 (p 2) hp2) (hdiv4 (q 2) hq2)
      (smul_right_injective (Euc 2) (hr1p (q 3)).ne' h1)
    linarith
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [swBBPushRealWallChartModel, swarmMeridianBExt, euc4FstCLM, euc4SndCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    hp3q3] at h2
  have hu_eq : p 0 • rotAngle2D (p 1) θ_base = q 0 • rotAngle2D (q 1) θ_base :=
    neg_inj.mp (swarmDiskShift2D_bijective.1 (smul_right_injective (Euc 2) (hr2p (q 3)).ne' h2))
  have hp0q0 : p 0 = q 0 := by
    have hnu := congrArg norm hu_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
      norm_rotAngle2D, norm_rotAngle2D, hθ, mul_one, mul_one] at hnu
    exact hnu
  rw [hp0q0] at hu_eq
  have hp1q1 : p 1 = q 1 :=
    swBBPush_rotAngle2D_injOn_unit hθ hp1 hq1 (smul_right_injective (Euc 2) (by linarith) hu_eq)
  ext i; fin_cases i <;> assumption

private def swBBPushRotPerp (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-u 1, u 0]

private lemma swBBPush_hasDerivAt_rotAngle2D (θ_base : Euc 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotAngle2D s θ_base) (swBBPushRotPerp (rotAngle2D t θ_base)) t := by
  have hEq : (fun s : ℝ => rotAngle2D s θ_base) = fun s =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos s * θ_base 0 - Real.sin s * θ_base 1,
          Real.sin s * θ_base 0 + Real.cos s * θ_base 1] := by
    funext s; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  have hpi : HasDerivAt (fun s : ℝ =>
      ![Real.cos s * θ_base 0 - Real.sin s * θ_base 1,
        Real.sin s * θ_base 0 + Real.cos s * θ_base 1])
      ![-(Real.sin t * θ_base 0 + Real.cos t * θ_base 1),
        Real.cos t * θ_base 0 - Real.sin t * θ_base 1] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _)).congr_deriv (by ring)
  have hres := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi)
  refine hres.congr_deriv ?_
  ext i; fin_cases i <;> simp [swBBPushRotPerp, rotAngle2D]

/-- Regularity (`Bijective fderiv`) of `swBBPushRealWallChartModel` everywhere on `swBBPushRealWallDom`. -/
lemma swBBPush_realWallChartModel_bij_fderiv {θ_base : Euc 2} (hθ : ‖θ_base‖ = 1)
    {p : Euc4} (hp : p ∈ swBBPushRealWallDom) :
    Function.Bijective (fderiv ℝ (swBBPushRealWallChartModel θ_base) p) := by
  rcases hp with ⟨hp0_lo, _, _, _, hp3⟩
  let u : Euc 2 := p 0 • rotAngle2D (p 1) θ_base
  let e_u : Euc 2 := rotAngle2D (p 1) θ_base
  let e_w : Euc 2 := rotAngle2D (swarmShiftAngle (p 2 / 8)) torusBaseE0
  let r₁_fn : ℝ → ℝ := fun s => 1 - (Real.cos (s / 8) + Real.sin (s / 8)) / 64
  let r₂_fn : ℝ → ℝ := fun s => 1 - (Real.cos (s / 8) - Real.sin (s / 8)) / 64
  have hF_diff : DifferentiableAt ℝ (swBBPushRealWallChartModel θ_base) p :=
    (swBBPush_contDiff_realWallChartModel θ_base).differentiable (by simp) p
  have hneg_u_norm : ‖-u‖ = p 0 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hθ, mul_one]
  have hneg_u_ne : (-u) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hneg_u_norm; linarith
  have hdisk_eq : swarmDiskShift2D =ᶠ[𝓝 (-u)] swarmAngleShift2D := by
    have hopen : IsOpen {y : Euc 2 | (1 / 2 : ℝ) < ‖y‖ ^ 2} :=
      isOpen_lt continuous_const (continuous_norm.pow 2)
    have hmem : (1 / 2 : ℝ) < ‖-u‖ ^ 2 := by rw [hneg_u_norm]; nlinarith
    exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun y hy =>
      swarmDiskShift2D_eq_angleShift hy.le
  have hdisk_fderiv : HasFDerivAt swarmDiskShift2D (fderiv ℝ swarmAngleShift2D (-u)) (-u) := by
    have hda : DifferentiableAt ℝ swarmDiskShift2D (-u) :=
      contDiff_swarmDiskShift2D.differentiable (by simp) (-u)
    rw [← hdisk_eq.fderiv_eq]
    exact hda.hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (swBBPushRealWallChartModel θ_base) p) := by
    intro v₁ v₂ hEq
    set v : Euc4 := v₁ - v₂
    have hv0 : (fderiv ℝ (swBBPushRealWallChartModel θ_base) p) v = 0 := by
      dsimp only [v]; rw [map_sub, hEq, sub_self]
    let γ : ℝ → Euc4 := fun t => p + t • v
    have hγ_d : HasDerivAt γ v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hγ0 : γ 0 = p := by simp [γ]
    have hFγ : HasDerivAt (fun t => swBBPushRealWallChartModel θ_base (γ t)) 0 (0 : ℝ) := by
      have h := hF_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rwa [hγ0] : HasDerivAt γ v 0)
      exact h.congr_deriv (by rw [hγ0]; exact hv0)
    have hcoord (i : Fin 4) : HasDerivAt (fun t : ℝ => γ t i) (v i) (0 : ℝ) := by
      have hEqc : (fun t : ℝ => γ t i) = fun t => p i + t * v i := by funext t; simp [γ]
      rw [hEqc]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    have hr1_d : HasDerivAt (fun t => r₁_fn (γ t 3))
        ((-(Real.cos (p 3 / 8) - Real.sin (p 3 / 8)) / 512) * v 3) (0 : ℝ) := by
      have hdiv : HasDerivAt (fun s : ℝ => s / 8) (1 / 8) (p 3) := (hasDerivAt_id (p 3)).div_const 8
      have hcs := ((Real.hasDerivAt_cos (p 3 / 8)).add (Real.hasDerivAt_sin (p 3 / 8))).comp (p 3) hdiv
      have hr : HasDerivAt r₁_fn (-(Real.cos (p 3 / 8) - Real.sin (p 3 / 8)) / 512) (p 3) :=
        ((hcs.div_const 64).const_sub 1).congr_deriv (by ring)
      exact (hr.comp (0 : ℝ) (by simpa [hγ0] using hcoord 3)).congr_deriv (by ring)
    have hr2_d : HasDerivAt (fun t => r₂_fn (γ t 3))
        (((Real.sin (p 3 / 8) + Real.cos (p 3 / 8)) / 512) * v 3) (0 : ℝ) := by
      have hdiv : HasDerivAt (fun s : ℝ => s / 8) (1 / 8) (p 3) := (hasDerivAt_id (p 3)).div_const 8
      have hcs := ((Real.hasDerivAt_cos (p 3 / 8)).sub (Real.hasDerivAt_sin (p 3 / 8))).comp (p 3) hdiv
      have hr : HasDerivAt r₂_fn ((Real.sin (p 3 / 8) + Real.cos (p 3 / 8)) / 512) (p 3) :=
        ((hcs.div_const 64).const_sub 1).congr_deriv (by ring)
      exact (hr.comp (0 : ℝ) (by simpa [hγ0] using hcoord 3)).congr_deriv (by ring)
    have hshift_d : HasDerivAt (fun t => swarmShiftAngle (γ t 2 / 8))
        (((1 - (7 / 8 : ℝ) * Real.cos (p 2 / 8)) / 8) * v 2) (0 : ℝ) := by
      have hdiv : HasDerivAt (fun s : ℝ => s / 8) (1 / 8) (p 2) := (hasDerivAt_id (p 2)).div_const 8
      have hs : HasDerivAt (fun s : ℝ => swarmShiftAngle (s / 8))
          ((1 - (7 / 8 : ℝ) * Real.cos (p 2 / 8)) / 8) (p 2) :=
        ((hasDerivAt_swarmShiftAngle (p 2 / 8)).comp (p 2) hdiv).congr_deriv (by ring)
      exact (hs.comp (0 : ℝ) (by simpa [hγ0] using hcoord 2)).congr_deriv (by ring)
    have hew_d : HasDerivAt (fun t => rotAngle2D (swarmShiftAngle (γ t 2 / 8)) torusBaseE0)
        ((((1 - (7 / 8 : ℝ) * Real.cos (p 2 / 8)) / 8) * v 2) • swBBPushRotPerp e_w) (0 : ℝ) := by
      have h := (swBBPush_hasDerivAt_rotAngle2D torusBaseE0 (swarmShiftAngle (p 2 / 8))).comp (0 : ℝ)
        (by simpa [hγ0] using hshift_d)
      exact h.congr_deriv (by rw [smul_comm])
    have hfst_d := hr1_d.fun_smul hew_d
    have hfst_z : HasDerivAt (fun t => euc4FstCLM (swBBPushRealWallChartModel θ_base (γ t))) 0 (0 : ℝ) :=
      (euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).congr_deriv (map_zero _)
    have hfst_eq : (fun t => euc4FstCLM (swBBPushRealWallChartModel θ_base (γ t))) =
        fun t => r₁_fn (γ t 3) • rotAngle2D (swarmShiftAngle (γ t 2 / 8)) torusBaseE0 := by
      funext t; simp [swBBPushRealWallChartModel, swarmMeridianBExt, r₁_fn, euc4FstCLM,
        euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← hfst_eq] at hfst_d
    have hcomp1 : ((-(Real.cos (p 3 / 8) - Real.sin (p 3 / 8)) / 512) * v 3) • e_w +
        (r₁_fn (p 3) * (((1 - (7 / 8 : ℝ) * Real.cos (p 2 / 8)) / 8) * v 2)) • swBBPushRotPerp e_w = 0 := by
      have h := hfst_d.unique hfst_z
      simpa [hγ0, e_w, smul_smul] using h
    have horth (x : Euc 2) : ⟪swBBPushRotPerp x, x⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [swBBPushRotPerp]; ring
    have hew_norm : ‖e_w‖ = 1 := by simp [e_w, norm_rotAngle2D, norm_torusBaseE0]
    have hp3_q : |p 3 / 8| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hv3 : v 3 = 0 := by
      have hi := congrArg (fun x => ⟪x, e_w⟫_ℝ) hcomp1
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        horth, hew_norm, inner_zero_left] at hi
      have hd_ne : -(Real.cos (p 3 / 8) - Real.sin (p 3 / 8)) / 512 ≠ 0 := by
        linarith [swBBPush_cos_sub_sin_gt_half_quarter hp3_q]
      simp only [conj_trivial, mul_zero, add_zero, one_pow, mul_one] at hi
      exact (mul_eq_zero.mp hi).resolve_left hd_ne
    have hv2 : v 2 = 0 := by
      rw [hv3, mul_zero, zero_smul, zero_add] at hcomp1
      have hr1_pos : 0 < r₁_fn (p 3) := by
        dsimp [r₁_fn]
        linarith [(abs_le.mp (Real.abs_cos_le_one (p 3 / 8))).2, (abs_le.mp (Real.abs_sin_le_one (p 3 / 8))).2]
      have hsh_pos : 0 < (1 - (7 / 8 : ℝ) * Real.cos (p 2 / 8)) / 8 := by
        linarith [(abs_le.mp (Real.abs_cos_le_one (p 2 / 8))).2]
      have hperp_ne : swBBPushRotPerp e_w ≠ 0 := by
        intro h0
        have : ‖swBBPushRotPerp e_w‖ = 1 := by
          have : ‖swBBPushRotPerp e_w‖ ^ 2 = ‖e_w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [swBBPushRotPerp]; ring
          nlinarith [norm_nonneg (swBBPushRotPerp e_w), hew_norm]
        rw [h0, norm_zero] at this; norm_num at this
      have hcoeff := (smul_eq_zero.mp hcomp1).resolve_right hperp_ne
      have h2 := (mul_eq_zero.mp hcoeff).resolve_left hr1_pos.ne'
      exact (mul_eq_zero.mp h2).resolve_left hsh_pos.ne'
    have hu_rot_d : HasDerivAt (fun t => rotAngle2D (γ t 1) θ_base) (v 1 • swBBPushRotPerp e_u) (0 : ℝ) := by
      have h := (swBBPush_hasDerivAt_rotAngle2D θ_base (p 1)).comp (0 : ℝ) (by simpa [hγ0] using hcoord 1)
      exact h.congr_deriv (by rw [smul_comm])
    have hneg_u_d : HasDerivAt (fun t => -(γ t 0 • rotAngle2D (γ t 1) θ_base))
        (-(v 0 • e_u + (p 0 * v 1) • swBBPushRotPerp e_u)) (0 : ℝ) := by
      have h := ((hcoord 0).fun_smul hu_rot_d).neg
      exact h.congr_deriv (by simp [hγ0, e_u, smul_smul])
    have hdisk_d : HasDerivAt (fun t => swarmDiskShift2D (-(γ t 0 • rotAngle2D (γ t 1) θ_base)))
        ((fderiv ℝ swarmAngleShift2D (-u)) (-(v 0 • e_u + (p 0 * v 1) • swBBPushRotPerp e_u))) (0 : ℝ) := by
      have h0 : -(γ 0 0 • rotAngle2D (γ 0 1) θ_base) = -u := by simp [hγ0, u]
      have h := hdisk_fderiv.comp_hasDerivAt (0 : ℝ) (by rwa [h0] : HasDerivAt _ _ 0)
      exact h
    have hsnd_d := hr2_d.fun_smul hdisk_d
    have hsnd_z : HasDerivAt (fun t => euc4SndCLM (swBBPushRealWallChartModel θ_base (γ t))) 0 (0 : ℝ) :=
      (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ).congr_deriv (map_zero _)
    have hsnd_eq : (fun t => euc4SndCLM (swBBPushRealWallChartModel θ_base (γ t))) =
        fun t => r₂_fn (γ t 3) • swarmDiskShift2D (-(γ t 0 • rotAngle2D (γ t 1) θ_base)) := by
      funext t; simp [swBBPushRealWallChartModel, swarmMeridianBExt, r₂_fn, euc4FstCLM,
        euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← hsnd_eq] at hsnd_d
    have hcomp2 : r₂_fn (p 3) • (fderiv ℝ swarmAngleShift2D (-u))
        (-(v 0 • e_u + (p 0 * v 1) • swBBPushRotPerp e_u)) = 0 := by
      have h := hsnd_d.unique hsnd_z
      simpa [hγ0, hv3] using h
    have hr2_pos : 0 < r₂_fn (p 3) := by
      dsimp [r₂_fn]
      linarith [(abs_le.mp (Real.abs_cos_le_one (p 3 / 8))).2, (abs_le.mp (Real.abs_sin_le_one (p 3 / 8))).1]
    have hlin0 : v 0 • e_u + (p 0 * v 1) • swBBPushRotPerp e_u = 0 := by
      have h1 := (smul_eq_zero.mp hcomp2).resolve_left hr2_pos.ne'
      have h2 := (swarmAngleShift2D_bijective_fderiv hneg_u_ne).1 (h1.trans (map_zero _).symm)
      exact neg_eq_zero.mp h2
    have heu_norm : ‖e_u‖ = 1 := by simp [e_u, norm_rotAngle2D, hθ]
    have hv0_eq : v 0 = 0 := by
      have hi := congrArg (fun x => ⟪x, e_u⟫_ℝ) hlin0
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        horth, heu_norm, inner_zero_left] at hi
      simpa using hi
    have hv1_eq : v 1 = 0 := by
      rw [hv0_eq, zero_smul, zero_add] at hlin0
      have hperp_ne : swBBPushRotPerp e_u ≠ 0 := by
        intro h0
        have : ‖swBBPushRotPerp e_u‖ = 1 := by
          have : ‖swBBPushRotPerp e_u‖ ^ 2 = ‖e_u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [swBBPushRotPerp]; ring
          nlinarith [norm_nonneg (swBBPushRotPerp e_u), heu_norm]
        rw [h0, norm_zero] at this; norm_num at this
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hlin0).resolve_right hperp_ne)).resolve_left (by linarith)
    apply sub_eq_zero.mp
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **EXACT REAL-CHART `v6StepDKbB` MEMBERSHIP IFF**:
On `swBBPushRealWallDom`, `swBBPushRealWallChart Qv l θ_base p ∈ v6StepDKbB Qv ↔ p 0 = 1 ∧ p 2 ^ 2 + p 3 ^ 2 ≤ 1`. -/
theorem swBBPush_realWallChart_mem_v6KbB_iff
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) {θ_base : Euc 2} (hθ : ‖θ_base‖ = 1)
    {p : Euc4} (hp : p ∈ swBBPushRealWallDom) :
    swBBPushRealWallChart Qv l θ_base p ∈ v6StepDKbB Qv ↔ p 0 = 1 ∧ p 2 ^ 2 + p 3 ^ 2 ≤ 1 := by
  have hp_ball2 := swBBPush_realWallChartModel_mem_ball2 hθ hp
  have hp4 : swBBPushRealWallChartModel θ_base p ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hp_ball2)
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨m, q, hq⟩
    have hq_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map q =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q.1) := by
      rw [hLift.basisB_map_eq m q]; exact congrArg _ (swarmModelMeridianB.agrees_boundary q).symm
    have hq4 : swarmModelMeridianB.framing q.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩))
    have hml : m = l := by
      by_contra hne
      have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨_, hp4, rfl⟩
      have h2 : swBBPushRealWallChart Qv l θ_base p ∈ (Qv.Q.cornerChart m).chart.imgBall := by
        rw [← hq, hq_eq]
        exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨_, hq4, rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hne)) h1 h2
    subst hml
    have hEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      hp4 hq4 (hq.symm.trans hq_eq)
    rcases hp with ⟨hp0_lo, _, _, hp2, hp3⟩
    have hdiv4 (x : ℝ) (hx : |x| < 2) : |x / 8| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hqw (i : Fin 2) : |(q.1.2 : Euc 2) i / 8| ≤ 1 / 4 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) i).trans
        (mem_closedBall_zero_iff.mp q.1.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hr1p (x : ℝ) : 0 < 1 - (Real.cos (x / 8) + Real.sin (x / 8)) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one (x / 8))).2, (abs_le.mp (Real.abs_sin_le_one (x / 8))).2]
    have hr2p (x : ℝ) : 0 < 1 - (Real.cos (x / 8) - Real.sin (x / 8)) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one (x / 8))).2, (abs_le.mp (Real.abs_sin_le_one (x / 8))).1]
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    simp only [swBBPushRealWallChartModel, swarmModelMeridianB, swarmMeridianBExt, handleToEuc4,
      euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hn1 := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr1p (p 3)).le,
      Real.norm_of_nonneg (hr1p ((q.1.2 : Euc 2) 1)).le,
      norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hn1
    have hp3_eq : p 3 = (q.1.2 : Euc 2) 1 := by
      have hdiv := swBBPush_strictMonoOn_cos_add_sin_quarter.injOn
        (abs_le.mp (hdiv4 (p 3) hp3)) (abs_le.mp (hqw 1)) (by linarith)
      linarith
    rw [hp3_eq] at h1
    have hp2_eq : p 2 = (q.1.2 : Euc 2) 0 := by
      have hdiv := swBBPush_rotAngle2D_shift_injOn_quarter (hdiv4 (p 2) hp2) (hqw 0)
        (smul_right_injective (Euc 2) (hr1p ((q.1.2 : Euc 2) 1)).ne' h1)
      linarith
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    simp only [swBBPushRealWallChartModel, swarmModelMeridianB, swarmMeridianBExt, handleToEuc4,
      euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      hp3_eq] at h2
    have hnu := congrArg norm (smul_right_injective (Euc 2) (hr2p ((q.1.2 : Euc 2) 1)).ne' h2)
    rw [norm_swarmDiskShift2D, norm_swarmDiskShift2D, norm_neg, norm_neg, norm_smul,
      Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hθ, mul_one,
      mem_sphere_zero_iff_norm.mp q.2] at hnu
    have hq_sq : p 2 ^ 2 + p 3 ^ 2 ≤ 1 := by
      rw [hp2_eq, hp3_eq]
      have hn : ‖(q.1.2 : Euc 2)‖ ^ 2 ≤ 1 := by
        have := mem_closedBall_zero_iff.mp q.1.2.2
        nlinarith [norm_nonneg (q.1.2 : Euc 2)]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa only [Real.norm_eq_abs, sq_abs] using hn
    exact ⟨hnu, hq_sq⟩
  · rintro ⟨hp0, hsq⟩
    let u_pt : BoundaryS1 := ⟨rotAngle2D (p 1) θ_base, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hθ]⟩
    let w_pt : ClosedD2 := ⟨WithLp.toLp 2 ![p 2, p 3], by
      rw [mem_closedBall_zero_iff]
      have hnsq : ‖(WithLp.toLp 2 ![p 2, p 3] : Euc 2)‖ ^ 2 = p 2 ^ 2 + p 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![p 2, p 3] : Euc 2)]⟩
    let q : attachingRegion := ⟨(boundaryS1ToD2 u_pt, w_pt), u_pt.2⟩
    refine Set.mem_iUnion.mpr ⟨l, q, ?_⟩
    rw [hLift.basisB_map_eq l q, (swarmModelMeridianB.agrees_boundary q).symm]
    change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmMeridianBExt (handleToEuc4 q.1)) =
      swBBPushRealWallChart Qv l θ_base p
    unfold swBBPushRealWallChart swBBPushRealWallChartModel
    congr 1; congr 1
    simp only [handleToEuc4, q, boundaryS1ToD2, u_pt, w_pt, hp0, one_smul]

end RealWallChart

/-! ## Section 3: Actual Stage-1 B-Partner Pullback of `signedWallFrame` -/

section RealBPartnerPullback

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Pulled-back two-sided regular wall map at an actual Stage-1 `.parallelTorus` B-partner `(k, j)`
and attaching circle point `u : BoundaryS1`. -/
def swBBPushRealBPartnerWallMap
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {hG : (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (hpar : S1.isParTorus k (j.cast hG)) (u : BoundaryS1) (e : ℝ) (z : Euc4) : M :=
  let j' := j.cast hG
  let l := S1.parTorusLabel k j' hpar
  let α := S1.parTorusAlpha k j' hpar
  let θ_hit := Real.arcsin (-(8 * α))
  let θ_base := swarmPuncDiskDiffeo2D.toEquiv u.1
  swBBPushRealWallChart Qv l θ_base (swBBPushSignedWallFrame θ_hit 0 e z)

/-- Open 4D parameter patch `{3/4 < r < 5/4, |w| < 5/4, |n₁| < 5/4, |n₂| < 5/4}` containing the
full `ClosedD2` normal fiber `‖(n₁, n₂)‖ ≤ 1`. -/
def swBBPushBPartnerPatchDom : Set Euc4 :=
  {z : Euc4 | 3 / 4 < z 0 ∧ z 0 < 5 / 4 ∧ |z 1| < 5 / 4 ∧ |z 2| < 5 / 4 ∧ |z 3| < 5 / 4}

private lemma swBBPush_arcsin_bounds_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.arcsin x| ≤ Real.pi / 6 ∧ (3 / 4 : ℝ) < Real.cos (Real.arcsin x) := by
  have hx1 := abs_le.mp hx
  have hsin_pi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have h1 : Real.arcsin x ≤ Real.pi / 6 := by
    calc Real.arcsin x ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin hx1.2
      _ = Real.pi / 6 := by rw [← hsin_pi6, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have h2 : -(Real.pi / 6) ≤ Real.arcsin x := by
    calc -(Real.pi / 6) = Real.arcsin (-(1 / 2)) := by
          rw [Real.arcsin_neg, ← hsin_pi6, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      _ ≤ Real.arcsin x := Real.arcsin_le_arcsin hx1.1
  have hcos : Real.cos (Real.arcsin x) = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have hsq : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [hx, abs_nonneg x]
  have hgt : (3 / 4 : ℝ) < Real.sqrt (1 - x ^ 2) := by
    have hlt : (3 / 4 : ℝ) ^ 2 < 1 - x ^ 2 := by linarith
    calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 - x ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hlt
  exact ⟨abs_le.mpr ⟨h2, h1⟩, hcos.symm ▸ hgt⟩

/-- **MAIN AUDIT THEOREM (`#252`)**:
At ANY actual Stage-1 `.parallelTorus` B-partner `(k, j)` and ANY attaching point `u : BoundaryS1`,
with ANY normal scale `0 < e ≤ 1/8`, the pulled-back wall map `F := swBBPushRealBPartnerWallMap`:
1. Hits the **ACTUAL Stage-1 B-partner attaching circle** at `z = ![1, 0, 0, 0]`;
2. Is `ContMDiffOn ∞`, `InjOn`, and has **regular `Bijective` derivative in `(Qv.Q.cornerChart l).chart.e`**
   across ALL of `swBBPushBPartnerPatchDom` (covering both `w > 0` and `w < 0` flanks AND full `ClosedD2`);
3. Satisfies **FULL `ClosedD2` `hFiber_iff` against REAL full-width `v6StepDKbB Qv`**:
   for all `r ∈ (3/4, 5/4)`, `|w| < 5/4`, and `n : ClosedD2`:
   `F ![r, w, n.1 0, n.1 1] ∈ v6StepDKbB Qv ↔ (r = 1 ∧ w ^ 2 + (8 * α) ^ 2 ≤ 1) ↔ F ![r, w, 0, 0] ∈ v6StepDKbB Qv`. -/
theorem swBBPush_realBPartner_signedWallFrame_pullback
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {hG : (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (hpar : S1.isParTorus k (j.cast hG)) (u : BoundaryS1)
    {e : ℝ} (he0 : 0 < e) (he8 : e ≤ 1 / 8) :
    let j' := j.cast hG
    let l := S1.parTorusLabel k j' hpar
    let α := S1.parTorusAlpha k j' hpar
    let F := swBBPushRealBPartnerWallMap Qv S1 k j hpar u e
    -- (1) Hits the ACTUAL Stage-1 B-partner attaching core at `(r, w, n₁, n₂) = (1, 0, 0, 0)`:
    F (WithLp.toLp 2 ![1, 0, 0, 0]) = cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j) u ∧
    -- (2) `C^∞`, `InjOn`, and two-sided regular (`Bijective` chart derivative) on `swBBPushBPartnerPatchDom`:
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F swBBPushBPartnerPatchDom ∧
    Set.InjOn F swBBPushBPartnerPatchDom ∧
    (∀ z ∈ swBBPushBPartnerPatchDom,
      Function.Bijective (fderiv ℝ ((Qv.Q.cornerChart l).chart.e ∘ F) z)) ∧
    -- (3) Exact full-`ClosedD2` `hFiber_iff` against REAL full-width `v6StepDKbB Qv`:
    (∀ r w : ℝ, 3 / 4 < r → r < 5 / 4 → |w| < 5 / 4 → ∀ n : ClosedD2,
      (F (WithLp.toLp 2 ![r, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔ r = 1 ∧ w ^ 2 + (8 * α) ^ 2 ≤ 1) ∧
      (F (WithLp.toLp 2 ![r, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
        F (WithLp.toLp 2 ![r, w, 0, 0]) ∈ v6StepDKbB Qv)) := by
  intro j' l α F
  have hα : |α| ≤ 1 / 16 := (S1.parTorus_bounds k j' hpar).1
  have h8α : |-(8 * α)| ≤ 1 / 2 := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  set θ_hit : ℝ := Real.arcsin (-(8 * α))
  set θ_base : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv u.1
  have hθ_base : ‖θ_base‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp u.2
  obtain ⟨hθ_abs, hcos_gt⟩ := swBBPush_arcsin_bounds_of_abs_le_half h8α
  have hcos_pos : 0 < Real.cos θ_hit := by linarith
  have hsin_hit : Real.sin θ_hit = -(8 * α) :=
    Real.sin_arcsin (by linarith [(abs_le.mp h8α).1]) (by linarith [(abs_le.mp h8α).2])
  have hpi := Real.two_le_pi
  have hang_in (z : Euc4) (hz : z ∈ swBBPushBPartnerPatchDom) :
      -(Real.pi / 2) < θ_hit + e * z 3 ∧ θ_hit + e * z 3 < Real.pi / 2 := by
    have hz3 := abs_lt.mp hz.2.2.2.2
    have hθ_b := abs_le.mp hθ_abs
    have hez : |e * z 3| < 5 / 32 := by
      rw [abs_mul, abs_of_pos he0]; nlinarith [hz.2.2.2.2]
    have hez' := abs_lt.mp hez
    exact ⟨by linarith, by linarith⟩
  have hmaps (z : Euc4) (hz : z ∈ swBBPushBPartnerPatchDom) :
      swBBPushSignedWallFrame θ_hit 0 e z ∈ swBBPushRealWallDom := by
    rcases hz with ⟨hz0_lo, hz0_hi, hz1, hz2, hz3⟩
    refine ⟨hz0_lo, hz0_hi, ?_, ?_, ?_⟩
    · simp only [swBBPushSignedWallFrame, WithLp.ofLp_toLp, Matrix.cons_val_one, zero_add]
      rw [abs_mul, abs_of_pos he0]; nlinarith
    · simp only [swBBPushSignedWallFrame, WithLp.ofLp_toLp, Matrix.cons_val]
      rw [abs_mul, abs_div, abs_of_pos hcos_pos]
      have hcn : |Real.cos (θ_hit + e * z 3)| ≤ 1 := Real.abs_cos_le_one _
      have hdiv_le : |Real.cos (θ_hit + e * z 3)| / Real.cos θ_hit ≤ 4 / 3 := by
        rw [div_le_iff₀ hcos_pos]; linarith
      nlinarith [abs_nonneg (z 1), div_nonneg (abs_nonneg (Real.cos (θ_hit + e * z 3))) hcos_pos.le]
    · simp only [swBBPushSignedWallFrame, WithLp.ofLp_toLp, Matrix.cons_val]
      linarith [Real.abs_sin_le_one (θ_hit + e * z 3)]
  have hball4 (z : Euc4) (hz : z ∈ swBBPushBPartnerPatchDom) :
      swBBPushRealWallChartModel θ_base (swBBPushSignedWallFrame θ_hit 0 e z) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (swBBPush_realWallChartModel_mem_ball2 hθ_base (hmaps z hz)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hits ACTUAL Stage-1 B-partner attaching core
    have hattach := sub25BInj_parBBridge_t1_eq_parB_attachCore S1 k j hpar u
    rw [hattach]
    unfold sub25BInjParBBridgePt
    rw [hLift.basisB_map_eq l, (swarmModelMeridianB.agrees_boundary _).symm]
    change (Qv.Q.cornerChart l).chart.scaledEmbed (swBBPushRealWallChartModel θ_base
        (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![1, 0, 0, 0]))) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmMeridianBExt (handleToEuc4
        (sub25BInjParBBridgeAttPt hα ⟨θ_base, mem_sphere_zero_iff_norm.mpr hθ_base⟩ ⟨zero_le_one, le_rfl⟩).1))
    congr 1; congr 1
    unfold swBBPushRealWallChartModel swBBPushSignedWallFrame handleToEuc4
      sub25BInjParBBridgeAttPt boundaryS1ToD2
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, zero_mul, one_smul, rotAngle2D_zero, hsin_hit, mul_one]
  · -- (2a) `ContMDiffOn ∞`
    have hcomp_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
        swBBPushRealWallChartModel θ_base (swBBPushSignedWallFrame θ_hit 0 e z)) :=
      (swBBPush_contDiff_realWallChartModel θ_base).comp (swBBPush_signedWallFrame_contDiff θ_hit 0 e)
    exact ((Qv.Q.cornerChart l).chart.scaledEmbed_contMDiffOn (Qv.Q.cornerChart l).scale_four.le).comp
      hcomp_cd.contMDiff.contMDiffOn hball4
  · -- (2b) `InjOn`
    intro z₁ hz₁ z₂ hz₂ hEq
    have hEq_mod := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      (hball4 z₁ hz₁) (hball4 z₂ hz₂) hEq
    have hEq_sw := swBBPush_realWallChartModel_injOn hθ_base (hmaps z₁ hz₁) (hmaps z₂ hz₂) hEq_mod
    exact swBBPush_signedWallFrame_injOn hcos_pos.ne' he0.ne' (hang_in z₁ hz₁) (hang_in z₂ hz₂) hEq_sw
  · -- (2c) Two-sided regular (`Bijective` chart derivative)
    intro z hz
    let C := (Qv.Q.cornerChart l).chart
    have hopen : IsOpen swBBPushBPartnerPatchDom := by
      unfold swBBPushBPartnerPatchDom
      refine (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter ?_
      refine (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter ?_
      refine (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter ?_
      refine (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter ?_
      exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const
    have hEv : (C.e ∘ F) =ᶠ[𝓝 z]
        (fun y => C.scaledAffine (swBBPushRealWallChartModel θ_base (swBBPushSignedWallFrame θ_hit 0 e y))) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun y hy => by
        have ht : C.scaledAffine (swBBPushRealWallChartModel θ_base (swBBPushSignedWallFrame θ_hit 0 e y)) ∈ C.e.target :=
          C.closedBall_subset_target (C.scaledAffine_mem_closedBall (Qv.Q.cornerChart l).scale_four.le (hball4 y hy))
        simp [Function.comp, F, swBBPushRealBPartnerWallMap, swBBPushRealWallChart, SmoothChart4D.scaledEmbed,
          C.e.right_inv ht]
    rw [hEv.fderiv_eq]
    have h1_diff : DifferentiableAt ℝ (swBBPushSignedWallFrame θ_hit 0 e) z :=
      (swBBPush_signedWallFrame_contDiff θ_hit 0 e).differentiable (by simp) z
    have h2_diff : DifferentiableAt ℝ (swBBPushRealWallChartModel θ_base) (swBBPushSignedWallFrame θ_hit 0 e z) :=
      (swBBPush_contDiff_realWallChartModel θ_base).differentiable (by simp) _
    have haff_fd : HasFDerivAt C.scaledAffine (C.scale • ContinuousLinearMap.id ℝ Euc4)
        (swBBPushRealWallChartModel θ_base (swBBPushSignedWallFrame θ_hit 0 e z)) := by
      have : C.scaledAffine = fun x : Euc4 => C.center + C.scale • x := rfl
      rw [this]
      exact (hasFDerivAt_const C.center _).add ((hasFDerivAt_id _).const_smul C.scale)
    have hcomp1 : DifferentiableAt ℝ (swBBPushRealWallChartModel θ_base ∘ swBBPushSignedWallFrame θ_hit 0 e) z :=
      h2_diff.comp z h1_diff
    rw [fderiv_comp z haff_fd.differentiableAt hcomp1, haff_fd.fderiv,
      fderiv_comp z h2_diff h1_diff]
    have hbij1 := swBBPush_signedWallFrame_bij_fderiv hcos_pos.ne' he0.ne' (hang_in z hz).1 (hang_in z hz).2
    have hbij2 := swBBPush_realWallChartModel_bij_fderiv hθ_base (hmaps z hz)
    have hbij_scale : Function.Bijective (C.scale • ContinuousLinearMap.id ℝ Euc4) := by
      constructor
      · intro x y h; exact smul_right_injective Euc4 C.scale_pos.ne' h
      · intro y; exact ⟨C.scale⁻¹ • y, by simp [smul_smul, mul_inv_cancel₀ C.scale_pos.ne']⟩
    exact hbij_scale.comp (hbij2.comp hbij1)
  · -- (3) Exact full-`ClosedD2` `hFiber_iff` against REAL full-width `v6StepDKbB Qv`
    intro r w hr_lo hr_hi hw n
    have hmem_iff (v : ClosedD2) :
        F (WithLp.toLp 2 ![r, w, v.1 0, v.1 1]) ∈ v6StepDKbB Qv ↔
          r = 1 ∧ w ^ 2 + (8 * α) ^ 2 ≤ 1 := by
      have hv0 : |v.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)
      have hv1 : |v.1 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
      have hz_dom : (WithLp.toLp 2 ![r, w, v.1 0, v.1 1] : Euc4) ∈ swBBPushBPartnerPatchDom :=
        ⟨hr_lo, hr_hi, hw, by simpa using lt_of_le_of_lt hv0 (by norm_num),
          by simpa using lt_of_le_of_lt hv1 (by norm_num)⟩
      have hreal := swBBPush_realWallChart_mem_v6KbB_iff Qv hLift hCorner_pw l hθ_base (hmaps _ hz_dom)
      have hex := swBBPush_signedWallFrame_excess hcos_pos.ne' 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])
      have hang := hang_in _ hz_dom
      have hcos_z_pos : 0 < Real.cos (θ_hit + e * v.1 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by simpa using hang.1, by simpa using hang.2⟩
      have hfac_pos : 0 < (Real.cos (θ_hit + e * v.1 1) / Real.cos θ_hit) ^ 2 :=
        sq_pos_of_pos (div_pos hcos_z_pos hcos_pos)
      change swBBPushRealWallChart Qv l θ_base
          (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])) ∈ v6StepDKbB Qv ↔ _
      rw [hreal]
      have hp0 : (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])) 0 = r := by
        simp [swBBPushSignedWallFrame]
      rw [hp0]
      constructor
      · rintro ⟨hr1, hle⟩
        refine ⟨hr1, ?_⟩
        have hnonpos : (Real.cos (θ_hit + e * v.1 1) / Real.cos θ_hit) ^ 2 *
            (w ^ 2 + Real.sin θ_hit ^ 2 - 1) ≤ 0 := by
          have : (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])) 2 ^ 2 +
              (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])) 3 ^ 2 - 1 ≤ 0 := by
            linarith
          simpa [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val] using hex ▸ this
        have hbase : w ^ 2 + Real.sin θ_hit ^ 2 - 1 ≤ 0 :=
          nonpos_of_mul_nonpos_right hnonpos hfac_pos
        rw [hsin_hit] at hbase; linarith [neg_sq (8 * α)]
      · rintro ⟨hr1, hle⟩
        refine ⟨hr1, ?_⟩
        have hbase : w ^ 2 + Real.sin θ_hit ^ 2 - 1 ≤ 0 := by
          rw [hsin_hit, neg_sq]; linarith
        have hprod : (Real.cos (θ_hit + e * v.1 1) / Real.cos θ_hit) ^ 2 *
            (w ^ 2 + Real.sin θ_hit ^ 2 - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hbase
        have hsub : (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])) 2 ^ 2 +
            (swBBPushSignedWallFrame θ_hit 0 e (WithLp.toLp 2 ![r, w, v.1 0, v.1 1])) 3 ^ 2 - 1 ≤ 0 := by
          simpa [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val] using hex.symm ▸ hprod
        linarith
    have h0 : (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1 0 = 0 ∧
        (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1 1 = 0 := ⟨rfl, rfl⟩
    have hzero := hmem_iff ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h0.1, h0.2] at hzero
    exact ⟨hmem_iff n, (hmem_iff n).trans hzero.symm⟩

end RealBPartnerPullback

/-! ## Section 4: Explicit Local-Chart & `3/4 ≤ ‖u‖ < 1` Outer-Collar Splicing into `CdxAstraV3BStagePaths` -/

section V3BSplicing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Elementary 2D path-connectedness of `Metric.ball c D` minus a vertical closed segment
`{u | u 0 = c 0 ∧ |u 1 - c 1| ≤ a}` (`0 ≤ a < D`). -/
theorem swBBPush_ball_minus_verticalSegment_joinedIn
    (c : Euc 2) {a D : ℝ} (ha : 0 ≤ a) (hD : a < D) :
    ∀ x ∈ Metric.ball c D \ {u : Euc 2 | u 0 = c 0 ∧ |u 1 - c 1| ≤ a},
    ∀ y ∈ Metric.ball c D \ {u : Euc 2 | u 0 = c 0 ∧ |u 1 - c 1| ≤ a},
    JoinedIn (Metric.ball c D \ {u : Euc 2 | u 0 = c 0 ∧ |u 1 - c 1| ≤ a}) x y := by
  let S : Set (Euc 2) := {u : Euc 2 | u 0 = c 0 ∧ |u 1 - c 1| ≤ a}
  let U : Set (Euc 2) := Metric.ball c D \ S
  let p_top : Euc 2 := c + WithLp.toLp 2 ![(0 : ℝ), (a + D) / 2]
  have hp_top_ball : p_top ∈ Metric.ball c D := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p_top - c = WithLp.toLp 2 ![(0 : ℝ), (a + D) / 2] := add_sub_cancel_left c _
    rw [hsub]
    have hnsq : ‖(WithLp.toLp 2 ![(0 : ℝ), (a + D) / 2] : Euc 2)‖ ^ 2 = ((a + D) / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
        zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (a + D) / 2] : Euc 2)]
  have hp_top_nS : p_top ∉ S := by
    rintro ⟨_, hle⟩
    have h1 : p_top 1 - c 1 = (a + D) / 2 := by simp [p_top]
    rw [h1, abs_of_pos (by linarith)] at hle; linarith
  have hseg_join : ∀ (u v : Euc 2), u ∈ Metric.ball c D → v ∈ Metric.ball c D →
      (∀ t : unitInterval, ((1 - (t : ℝ)) • u + (t : ℝ) • v) ∉ S) → JoinedIn U u v := by
    intro u v hu hv hnot
    refine ⟨{
      toFun := fun t => (1 - (t : ℝ)) • u + (t : ℝ) • v
      continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    exact ⟨(convex_ball c D) hu hv (sub_nonneg.mpr t.2.2) t.2.1 (by ring), hnot t⟩
  have hjoin_top : ∀ x ∈ U, JoinedIn U x p_top := by
    intro x hx
    by_cases hx0 : x 0 ≠ c 0
    · refine hseg_join x p_top hx.1 hp_top_ball fun t ht => ?_
      by_cases ht1 : (t : ℝ) = 1
      · simp [ht1] at ht; exact hp_top_nS ht
      · have h0 := ht.1
        have hp0 : p_top 0 = c 0 := by simp [p_top]
        have hval : ((1 - (t : ℝ)) • x + (t : ℝ) • p_top) 0 = (1 - (t : ℝ)) * x 0 + (t : ℝ) * c 0 := by
          simp [hp0]
        rw [hval] at h0
        have hmul : (1 - (t : ℝ)) * (x 0 - c 0) = 0 := by linarith
        exact hx0 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm ht1))))
    · push_neg at hx0
      have hx1_gt : a < |x 1 - c 1| := by
        by_contra hle; push_neg at hle; exact hx.2 ⟨hx0, hle⟩
      rcases lt_or_gt_of_ne (show x 1 - c 1 ≠ 0 by
        intro h0; rw [h0, abs_zero] at hx1_gt; linarith) with hneg | hpos
      · -- `x 1 - c 1 < -a`: step horizontally to `q_R = c + (D / 2, 0)`, then to `p_top`
        let q_R : Euc 2 := c + WithLp.toLp 2 ![D / 2, (0 : ℝ)]
        have hqR_ball : q_R ∈ Metric.ball c D := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hnsq : ‖(WithLp.toLp 2 ![D / 2, (0 : ℝ)] : Euc 2)‖ ^ 2 = (D / 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
              zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![D / 2, (0 : ℝ)] : Euc 2)]
        have h1 : JoinedIn U x q_R := hseg_join x q_R hx.1 hqR_ball fun t ht => by
          by_cases ht0 : (t : ℝ) = 0
          · simp [ht0] at ht; exact hx.2 ht
          · have h0 := ht.1
            have hq0 : q_R 0 = c 0 + D / 2 := by simp [q_R]
            have hval : ((1 - (t : ℝ)) • x + (t : ℝ) • q_R) 0 = c 0 + (t : ℝ) * (D / 2) := by
              simp [hx0, hq0]; ring
            rw [hval] at h0
            have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
            nlinarith
        have h2 : JoinedIn U q_R p_top := hseg_join q_R p_top hqR_ball hp_top_ball fun t ht => by
          by_cases ht1 : (t : ℝ) = 1
          · simp [ht1] at ht; exact hp_top_nS ht
          · have h0 := ht.1
            have hq0 : q_R 0 = c 0 + D / 2 := by simp [q_R]
            have hp0 : p_top 0 = c 0 := by simp [p_top]
            have hval : ((1 - (t : ℝ)) • q_R + (t : ℝ) • p_top) 0 = c 0 + (1 - (t : ℝ)) * (D / 2) := by
              simp [hq0, hp0]; ring
            rw [hval] at h0
            have hpos1 : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
            nlinarith
        exact h1.trans h2
      · -- `a < x 1 - c 1`: straight segment to `p_top` stays strictly above `c 1 + a`
        rw [abs_of_pos hpos] at hx1_gt
        refine hseg_join x p_top hx.1 hp_top_ball fun t ht => ?_
        have hle := (abs_le.mp ht.2).2
        have hp1 : p_top 1 = c 1 + (a + D) / 2 := by simp [p_top]
        have hval : ((1 - (t : ℝ)) • x + (t : ℝ) • p_top) 1 - c 1 =
            (1 - (t : ℝ)) * (x 1 - c 1) + (t : ℝ) * ((a + D) / 2) := by
          simp [hp1]; ring
        rw [hval] at hle
        nlinarith [t.2.1, t.2.2]
  intro x hx y hy
  exact (hjoin_top x hx).trans (hjoin_top y hy).symm

/-- **EXPLICIT SPLICING INTO COMPILED `CdxAstraV3BStagePaths st (v6StepDKbB Qv)` (`#252`)**:
Given ANY Stage-2/3 model surface `st : SmoothModelSurfaceStage4D b` whose base agrees on finitely
many disjoint interior patches `ball (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus ∩ {‖u‖ < 3/4}`
with pulled-back actual Stage-1 B-partner `signedWallFrame` maps, clears `v6StepDKbB Qv` outside
`⋃ i, ball (c i) (D i)` (which automatically includes the entire `3/4 ≤ ‖u‖ < 1` outer collar!),
and clears `v6StepDKbB Qv` on every torus `st.torusMap j₂ '' modelPuncturedTorus4D`, we obtain
literal **`CdxAstraV3BStagePaths st (v6StepDKbB Qv)`** (all 4 `V3B` fields against REAL full-width
`v6StepDKbB Qv`, via compiled `CdxAstraV3B_01H1.cdxAstraV3B_stagePaths_of_local_wall_charts`)! -/
theorem swBBPush_stagePaths_of_realBPartner_signedWallPatches
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {L : Set M} {b : FramedDiskBoundary M L}
    (st : SmoothModelSurfaceStage4D b)
    {n : ℕ}
    (c : Fin n → Euc 2) (d D s_r s_w e : Fin n → ℝ)
    (k_p : Fin n → Qv.Q.S.κ)
    (j_p : ∀ i : Fin n, Fin (S1.T (k_p i)).stage.toThickened.genus)
    (hG_p : ∀ i : Fin n, (S1.T (k_p i)).stage.toThickened.genus = (S1.C (k_p i)).g)
    (hpar_p : ∀ i : Fin n, S1.isParTorus (k_p i) ((j_p i).cast (hG_p i)))
    (u_att : Fin n → BoundaryS1)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hsr0 : ∀ i, 0 < s_r i) (hsrD : ∀ i, s_r i * D i < 1 / 4)
    (hsw0 : ∀ i, 0 < s_w i) (hswD : ∀ i, s_w i * D i < 5 / 4)
    (hwall_fit : ∀ i,
      Real.sqrt (1 - (8 * S1.parTorusAlpha (k_p i) ((j_p i).cast (hG_p i)) (hpar_p i)) ^ 2) / s_w i ≤ d i)
    (he0 : ∀ i, 0 < e i) (he8 : ∀ i, e i ≤ 1 / 8)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hRoom_inner : ∀ i, ∀ u ∈ closedBall (c i) (d i), ‖u‖ < (3 / 4 : ℝ))
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (D j)))
    (hTor : ∀ j₂, Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (hLocal_eq : ∀ i, ∀ u ∈ ball (c i) (D i), ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) =
        swBBPushRealBPartnerWallMap Qv S1 (k_p i) (j_p i) (hpar_p i) (u_att i) (e i)
          (WithLp.toLp 2 ![1 + s_r i * (u 0 - c i 0), s_w i * (u 1 - c i 1), v.1 0, v.1 1]))
    (hExt_clear : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      (∀ i, u ∉ ball (c i) (D i)) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  let a : Fin n → ℝ := fun i =>
    Real.sqrt (1 - (8 * S1.parTorusAlpha (k_p i) ((j_p i).cast (hG_p i)) (hpar_p i)) ^ 2) / s_w i
  let W : Fin n → Set (Euc 2) := fun i => {u : Euc 2 | u 0 = c i 0 ∧ |u 1 - c i 1| ≤ a i}
  have ha_nn (i : Fin n) : 0 ≤ a i := div_nonneg (Real.sqrt_nonneg _) (hsw0 i).le
  have ha_lt_D (i : Fin n) : a i < D i := lt_of_le_of_lt (hwall_fit i) (hD i)
  have hwall_sub (i : Fin n) : W i ⊆ closedBall (c i) (d i) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    have hnsq : ‖u - c i‖ ^ 2 = (u 1 - c i 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hu.1, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.norm_eq_abs, sq_abs]
    have hle : |u 1 - c i 1| ≤ d i := hu.2.trans (hwall_fit i)
    have hsq : (u 1 - c i 1) ^ 2 ≤ d i ^ 2 := by rw [← sq_abs]; nlinarith [hle, abs_nonneg (u 1 - c i 1)]
    nlinarith [norm_nonneg (u - c i), hd i]
  refine cdxAstraV3B_stagePaths_of_local_wall_charts st c d D W hd hD hRoom
    (fun i j hij => (hsep i j hij).mono_right (closedBall_subset_closedBall (hD j).le))
    hwall_sub (fun i u hu => hRoom_inner i u (hwall_sub i hu))
    (fun i => swBBPush_ball_minus_verticalSegment_joinedIn (c i) (ha_nn i) (ha_lt_D i))
    hTor ?_
  intro u hu hPunc v
  by_cases hex : ∃ i, u ∈ ball (c i) (D i)
  · rcases hex with ⟨i, hi⟩
    rw [hLocal_eq i u hi v]
    have hdist : ‖u - c i‖ < D i := by rwa [mem_ball, dist_eq_norm] at hi
    have h0_le : |u 0 - c i 0| < D i :=
      lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c i) 0) hdist
    have h1_le : |u 1 - c i 1| < D i :=
      lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c i) 1) hdist
    have hr_lo : 3 / 4 < 1 + s_r i * (u 0 - c i 0) := by
      have : |s_r i * (u 0 - c i 0)| < 1 / 4 := by
        rw [abs_mul, abs_of_pos (hsr0 i)]; nlinarith [hsrD i]
      linarith [(abs_lt.mp this).1]
    have hr_hi : 1 + s_r i * (u 0 - c i 0) < 5 / 4 := by
      have : |s_r i * (u 0 - c i 0)| < 1 / 4 := by
        rw [abs_mul, abs_of_pos (hsr0 i)]; nlinarith [hsrD i]
      linarith [(abs_lt.mp this).2]
    have hw_lt : |s_w i * (u 1 - c i 1)| < 5 / 4 := by
      rw [abs_mul, abs_of_pos (hsw0 i)]; nlinarith [hswD i]
    have hpull := (swBBPush_realBPartner_signedWallFrame_pullback Qv hLift hCorner_pw S1
      (k_p i) (j_p i) (hpar_p i) (u_att i) (he0 i) (he8 i)).2.2.2.2
      (1 + s_r i * (u 0 - c i 0)) (s_w i * (u 1 - c i 1)) hr_lo hr_hi hw_lt v
    rw [hpull.1]
    set αi := S1.parTorusAlpha (k_p i) ((j_p i).cast (hG_p i)) (hpar_p i)
    have hαi : |αi| ≤ 1 / 16 := (S1.parTorus_bounds (k_p i) ((j_p i).cast (hG_p i)) (hpar_p i)).1
    have h1sub_nn : 0 ≤ 1 - (8 * αi) ^ 2 := by
      have h8 : |8 * αi| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have : (8 * αi) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [h8, abs_nonneg (8 * αi)]
      linarith
    have hWi_iff : (1 + s_r i * (u 0 - c i 0) = 1 ∧ (s_w i * (u 1 - c i 1)) ^ 2 + (8 * αi) ^ 2 ≤ 1) ↔
        u ∈ W i := by
      constructor
      · rintro ⟨hr1, hsq⟩
        have hu0 : u 0 = c i 0 := by
          have : s_r i * (u 0 - c i 0) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (hsr0 i).ne')
        have habs : |u 1 - c i 1| ≤ a i := by
          rw [le_div_iff₀ (hsw0 i)]
          have hmul : (|u 1 - c i 1| * s_w i) ^ 2 ≤ 1 - (8 * αi) ^ 2 := by
            have : (|u 1 - c i 1| * s_w i) ^ 2 = (s_w i * (u 1 - c i 1)) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
            linarith
          calc |u 1 - c i 1| * s_w i
              = Real.sqrt ((|u 1 - c i 1| * s_w i) ^ 2) :=
                (Real.sqrt_sq (mul_nonneg (abs_nonneg _) (hsw0 i).le)).symm
            _ ≤ Real.sqrt (1 - (8 * αi) ^ 2) := Real.sqrt_le_sqrt hmul
        exact ⟨hu0, habs⟩
      · rintro ⟨hu0, habs⟩
        refine ⟨by rw [hu0, sub_self, mul_zero, add_zero], ?_⟩
        have hmul : |u 1 - c i 1| * s_w i ≤ Real.sqrt (1 - (8 * αi) ^ 2) :=
          (le_div_iff₀ (hsw0 i)).mp habs
        have hsq : (|u 1 - c i 1| * s_w i) ^ 2 ≤ 1 - (8 * αi) ^ 2 := by
          have hnn := mul_nonneg (abs_nonneg (u 1 - c i 1)) (hsw0 i).le
          calc (|u 1 - c i 1| * s_w i) ^ 2
              ≤ (Real.sqrt (1 - (8 * αi) ^ 2)) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - (8 * αi) ^ 2)]
            _ = 1 - (8 * αi) ^ 2 := Real.sq_sqrt h1sub_nn
        have hEq : (s_w i * (u 1 - c i 1)) ^ 2 = (|u 1 - c i 1| * s_w i) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        linarith
    rw [hWi_iff]
    constructor
    · intro hui; exact mem_iUnion.mpr ⟨i, hui⟩
    · intro huU
      rcases mem_iUnion.mp huU with ⟨j, hj⟩
      by_cases hij : i = j
      · exact hij ▸ hj
      · exfalso
        exact Set.disjoint_left.mp (hsep i j hij) (ball_subset_closedBall hi)
          (closedBall_subset_closedBall (hD j).le (hwall_sub j hj))
  · push_neg at hex
    constructor
    · intro hmem; exact False.elim (hExt_clear u hu hPunc hex v hmem)
    · intro huU
      rcases mem_iUnion.mp huU with ⟨i, hi⟩
      exact False.elim (hex i (closedBall_subset_ball (hD i) (hwall_sub i hi)))

end V3BSplicing

#print axioms swBBPush_signedWallFrame_bij_fderiv
#print axioms swBBPush_realWallChart_mem_v6KbB_iff
#print axioms swBBPush_realBPartner_signedWallFrame_pullback
#print axioms swBBPush_ball_minus_verticalSegment_joinedIn
#print axioms swBBPush_stagePaths_of_realBPartner_signedWallPatches

end Poincare4DModern.Core
