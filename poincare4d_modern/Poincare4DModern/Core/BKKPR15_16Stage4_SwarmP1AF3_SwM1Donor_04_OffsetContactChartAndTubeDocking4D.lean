/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_04A_OffsetCollarClearance4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_09_RealChartBHitFiberIffAndCollarSplice4D
import Batteries.Tactic.OpenPrivate

/-!
# Frontier #3 Path Alpha — `SwM1Donor_04`: Smooth Pre-Tip 4D Docking Tube from `SwAlphaBody_05/06` onto `GPT-V3B-39` Offset Wall Charts
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_04_OffsetContactChartAndTubeDocking4D`)

Compact (`≤22 KB`) Link A pre-tip docking bridge built strictly on compiled `.olean`s
(`SwM1Donor_04A`, `Sub24Seal_06`, `SwRootWire_06`, `SwAlphaBody_05`, `ChildALead_09`):

1. **`swM1Donor04DockModel`** & **`swM1Donor04DockChart`** + **`swM1Donor04_dockChart_regular_and_injOn`**:
   Explicit closed-form `C^∞`, `Bijective fderiv` (via exact `(swarmPolar2D × swarmPolar2D) ∘ dockG`
   lower-triangular factorization, zero opposite-label collision for EITHER `sgn ∈ {true, false}`!),
   globally `Set.InjOn` 4D docking chart moving smoothly from `w₁ = -8 α_start` to `w₁ = -8 α_end`
   inside `(Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmMeridianBExt` along a strictly-`w₀ > 0`
   sine detour arc.
2. **`swM1Donor04_preTip_docking_tube_param`**:
   Before `s = 1` on any `SwAlphaBody_05`/`SwAlphaBody_06` straight chord on B-partner `y`, picks
   `s_dock ∈ (0, 1)` (`r_dock ∈ (max (1/2) (G.r_col y), 1)`) and builds a `C^∞`, `Bijective fderiv`,
   globally `Set.InjOn` open 4D docking tube `F_dock` on `U_dock` joining
   `(G.C y).disc.core u_dock` at `![0, 0, 0, 0]` to the wall-pre-side offset contact chart center
   `swCaseAAltRealWallChart Qv l_y (arcsin(-8 α_end)) θ₀ e ![r_dock, w_end, 0, 0]` (for ANY `e`!)
   at `![1, 0, 0, 0]`, while strictly avoiding `v6StepDKbB Qv`, own B-attachment `s2bParBdry y`,
   `s2bZopen Qv S1`, `s2bZcore sep y`, and ALL other cap cores `G.C w_idx` (`w_idx ≠ y`), and
   remaining inside `range (outCaps.toF3S2.clean.capB l_y).disc.framing`.
3. **Two Unconditional Corollaries (zero extra hypotheses!)**:
   - **`swM1Donor04_preTip_docking_to_halfOffset_uncond`**: literal `GPT-V3B-39` half-offset
     `α' = α_y / 2` (`θ = arcsin(-4 α_y)`), docking at `w_end = 1 / 8` (strictly inside
     `{w² + sin² θ < 1}`), paired with `swM1Donor04_halfOffset_contactChart_bundle`.
   - **`swM1Donor04_preTip_docking_to_cleanOffset_wZero_uncond`**: clean offset
     `α_end ∈ (α_y / 4, 3 * α_y / 4)` avoiding the finite Stage-1 B-offset set at `l_y`, docking at
     literal **`w_end = 0`** (`ru = r_dock, w = 0`), paired with `swM1Donor04_cleanOffset_contactChart_bundle`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private swarmPolar2D contDiff_swarmPolar2D swarmPolar2D_bijective_fderiv swarmDiskAngle from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmShiftedClifford4D

/-! ## Section 1: Explicit `C^∞` Regular & Globally Injective 4D Docking Chart -/

section DockChartRegularity

/-- Explicit closed-form 4D docking model joining `(r₀ • e^{iθ₀}, ![0, -8 α_start])` at `t = 0` to
`(r₀ • e^{iθ₀}, ![w_end, -8 α_end])` at `t = 1` via a strictly-`w₀ > 0` sine detour arc. -/
def swM1Donor04DockModel (r₀ θ₀ α_start α_end δ_w w_end : ℝ) (z : Euc4) : Euc4 :=
  let u_vec : Euc 2 := (r₀ + z 2) • rotAngle2D (θ₀ + z 3) torusBaseE0
  let w_vec : Euc 2 := WithLp.toLp 2
    ![w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1,
      -(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0]
  swarmMeridianBExt (euc2ProdToEuc4 (u_vec, w_vec))

/-- Manifold lift of `swM1Donor04DockModel` through `(Qv.Q.cornerChart l).chart.scaledEmbed`. -/
def swM1Donor04DockChart
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    (r₀ θ₀ α_start α_end δ_w w_end : ℝ) (z : Euc4) : M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed (swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end z)

private def swM1Donor04P2 (p : Euc4) : Euc4 :=
  euc2ProdToEuc4 (swarmPolar2D (euc4FstCLM p), swarmPolar2D (euc4SndCLM p))

private lemma swM1Donor04P2_contDiff : ContDiff ℝ ∞ swM1Donor04P2 :=
  euc2ProdToEuc4CLM.contDiff.comp
    ((contDiff_swarmPolar2D.comp euc4FstCLM.contDiff).prodMk
      (contDiff_swarmPolar2D.comp euc4SndCLM.contDiff))

private lemma swM1Donor04P2_bij_fderiv {p : Euc4} (hp0 : 0 < p 0) (hp2 : 0 < p 2) :
    Function.Bijective (fderiv ℝ swM1Donor04P2 p) := by
  have h1 : HasFDerivAt (fun x : Euc4 => swarmPolar2D (euc4FstCLM x))
      ((fderiv ℝ swarmPolar2D (euc4FstCLM p)).comp euc4FstCLM) p :=
    (contDiff_swarmPolar2D.differentiable (by simp) _).hasFDerivAt.comp p euc4FstCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Euc4 => swarmPolar2D (euc4SndCLM x))
      ((fderiv ℝ swarmPolar2D (euc4SndCLM p)).comp euc4SndCLM) p :=
    (contDiff_swarmPolar2D.differentiable (by simp) _).hasFDerivAt.comp p euc4SndCLM.hasFDerivAt
  have hP : HasFDerivAt swM1Donor04P2
      (euc2ProdToEuc4CLM.comp (((fderiv ℝ swarmPolar2D (euc4FstCLM p)).comp euc4FstCLM).prod
        ((fderiv ℝ swarmPolar2D (euc4SndCLM p)).comp euc4SndCLM))) p :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp p (h1.prodMk h2)
  rw [hP.fderiv]
  have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
      (((fderiv ℝ swarmPolar2D (euc4FstCLM p)).comp euc4FstCLM).prod
        ((fderiv ℝ swarmPolar2D (euc4SndCLM p)).comp euc4SndCLM))) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv1 : fderiv ℝ swarmPolar2D (euc4FstCLM p) (euc4FstCLM v) = 0 := by
      have h0 := congrArg (fun z => (euc4ToEuc2Prod z).1) hv
      have hz : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, hz] using h0
    have hv2 : fderiv ℝ swarmPolar2D (euc4SndCLM p) (euc4SndCLM v) = 0 := by
      have h0 := congrArg (fun z => (euc4ToEuc2Prod z).2) hv
      have hz : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, hz] using h0
    have hf := (swarmPolar2D_bijective_fderiv (show 0 < (euc4FstCLM p) 0 from hp0)).1
      (hv1.trans (map_zero _).symm)
    have hs := (swarmPolar2D_bijective_fderiv (show 0 < (euc4SndCLM p) 0 from hp2)).1
      (hv2.trans (map_zero _).symm)
    have hpair : euc4ToEuc2Prod v = (0, 0) := Prod.ext hf hs
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, hpair]; ext i; fin_cases i <;> rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private def swM1Donor04DockG (r₀ θ₀ α_start α_end δ_w w_end : ℝ) (z : Euc4) : Euc4 :=
  let w0 : ℝ := w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1
  let w1 : ℝ := -(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0
  WithLp.toLp 2
    ![1 - (Real.cos (w1 / 8) + Real.sin (w1 / 8)) / 64,
      swarmShiftAngle (w0 / 8),
      (1 - (Real.cos (w1 / 8) - Real.sin (w1 / 8)) / 64) * (r₀ + z 2),
      swarmDiskAngle (r₀ + z 2) (θ₀ + Real.pi + z 3)]

private lemma swM1Donor04DockG_contDiff (r₀ θ₀ α_start α_end δ_w w_end : ℝ) :
    ContDiff ℝ ∞ (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end) := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => (w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1) / 8) :=
    (((contDiff_const.mul (hc 0)).add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hc 0))))).add
      (hc 1)).div_const 8
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => (-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0) / 8) :=
    ((contDiff_const.mul (contDiff_const.sub (hc 0))).add (contDiff_const.mul (hc 0))).div_const 8
  have hr : ContDiff ℝ ∞ (fun z : Euc4 => r₀ + z 2) := contDiff_const.add (hc 2)
  have hβ : ContDiff ℝ ∞ (fun z : Euc4 => θ₀ + Real.pi + z 3) := contDiff_const.add (hc 3)
  have hcut : ContDiff ℝ ∞ (fun z : Euc4 => swarmDiskCutoff ((r₀ + z 2) ^ 2)) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp (hr.pow 2)
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.sub (((Real.contDiff_cos.comp hw1).add (Real.contDiff_sin.comp hw1)).div_const 64)
  · exact contDiff_swarmShiftAngle.comp hw0
  · exact (contDiff_const.sub (((Real.contDiff_cos.comp hw1).sub (Real.contDiff_sin.comp hw1)).div_const 64)).mul hr
  · exact hβ.add (hcut.mul (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hβ))))

private lemma swM1Donor04Dock_factor (r₀ θ₀ α_start α_end δ_w w_end : ℝ) {z : Euc4} (hr : 0 < r₀ + z 2) :
    swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end z =
      swM1Donor04P2 (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end z) := by
  have hneg : -((r₀ + z 2) • rotAngle2D (θ₀ + z 3) torusBaseE0) =
      (r₀ + z 2) • rotAngle2D (θ₀ + Real.pi + z 3) torusBaseE0 := by
    have hadd : θ₀ + Real.pi + z 3 = (θ₀ + z 3) + Real.pi := by ring
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, hadd, Real.cos_add_pi, Real.sin_add_pi]
  unfold swM1Donor04DockModel swarmMeridianBExt swM1Donor04P2 swM1Donor04DockG swarmPolar2D
  apply congrArg euc2ProdToEuc4
  apply Prod.ext
  · simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  · simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    change (1 - (Real.cos ((-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0) / 8) -
          Real.sin ((-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0) / 8)) / 64) •
        swarmDiskShift2D (-((r₀ + z 2) • rotAngle2D (θ₀ + z 3) torusBaseE0)) =
      ((1 - (Real.cos ((-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0) / 8) -
          Real.sin ((-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0) / 8)) / 64) * (r₀ + z 2)) •
        rotAngle2D (swarmDiskAngle (r₀ + z 2) (θ₀ + Real.pi + z 3)) torusBaseE0
    rw [hneg, swarmDiskShift2D_smul_rotBase hr (θ₀ + Real.pi + z 3), smul_smul]

/-- **Regularity & Global Injectivity of `swM1Donor04DockChart`** on the open docking box `U`. -/
theorem swM1Donor04_dockChart_regular_and_injOn
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {r₀ θ₀ α_start α_end δ_w w_end δ : ℝ}
    (hr_lo : 1 / 2 < r₀)
    (hα_lt : α_end < α_start) (hα_hi : α_start ≤ 1 / 200) (hα_pos : 0 < α_end)
    (hδw : |δ_w| ≤ 1 / 8) (hwend : |w_end| ≤ 1 / 4)
    (hδ1 : δ ≤ 1 / 8) (hδr : r₀ + δ < 1) :
    let U : Set Euc4 := {z : Euc4 | z 0 ∈ Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
    let F := swM1Donor04DockChart Qv l r₀ θ₀ α_start α_end δ_w w_end
    IsOpen U ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F U := by
  intro U F
  have hpi := Real.pi_gt_three
  have hU_open : IsOpen U := by
    have hc (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_Ioo.preimage (hc 0)).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter
        ((isOpen_lt (hc 2).abs continuous_const).inter (isOpen_lt (hc 3).abs continuous_const)))
  let param : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((r₀ + z 2) • rotAngle2D (θ₀ + z 3) torusBaseE0,
      WithLp.toLp 2 ![w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1,
        -(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0])
  have hparam_cd : ContDiff ℝ ∞ param := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hrot : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (θ₀ + z 3) torusBaseE0) := by
      have hEq : (fun z : Euc4 => rotAngle2D (θ₀ + z 3) torusBaseE0) =
          fun z => WithLp.toLp 2 ![Real.cos (θ₀ + z 3), Real.sin (θ₀ + z 3)] := by
        funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      rw [hEq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact Real.contDiff_cos.comp (contDiff_const.add (hp 3))
          · exact Real.contDiff_sin.comp (contDiff_const.add (hp 3)))
    have hw : ContDiff ℝ ∞ (fun z : Euc4 =>
        (WithLp.toLp 2 ![w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1,
          -(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact ((contDiff_const.mul (hp 0)).add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hp 0))))).add (hp 1)
          · exact (contDiff_const.mul (contDiff_const.sub (hp 0))).add (contDiff_const.mul (hp 0)))
    exact euc2ProdToEuc4CLM.contDiff.comp (((contDiff_const.add (hp 2)).smul hrot).prodMk hw)
  have hparam_bnds (z : Euc4) (hz : z ∈ U) :
      0 < r₀ + z 2 ∧ r₀ + z 2 < 1 ∧ |(param z) 2| ≤ 1 ∧ |(param z) 3| ≤ 1 := by
    have hz0_abs : |z 0| ≤ 9 / 8 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    refine ⟨by linarith [(abs_lt.mp hz.2.2.1).1], by linarith [(abs_lt.mp hz.2.2.1).2], ?_, ?_⟩
    · change |w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1| ≤ 1
      have h1 : |w_end * z 0| ≤ 9 / 32 := by rw [abs_mul]; nlinarith [abs_nonneg w_end, abs_nonneg (z 0)]
      have h2 : |δ_w * Real.sin (Real.pi * z 0)| ≤ 1 / 8 := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hδw
      have h3 : |z 1| < 1 / 8 := hz.2.1.trans_le hδ1
      have := abs_add_le (w_end * z 0 + δ_w * Real.sin (Real.pi * z 0)) (z 1)
      have := abs_add_le (w_end * z 0) (δ_w * Real.sin (Real.pi * z 0))
      linarith
    · change |-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0| ≤ 1
      have hlin : -(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0 = -(8 * α_start) + 8 * (α_start - α_end) * z 0 := by ring
      rw [hlin]
      have : |-(8 * α_start) + 8 * (α_start - α_end) * z 0| ≤ 8 * α_start + 8 * (α_start - α_end) * |z 0| := by
        have h := abs_add_le (-(8 * α_start)) (8 * (α_start - α_end) * z 0)
        rw [abs_neg, abs_of_pos (by linarith : 0 < 8 * α_start), abs_mul,
          abs_of_pos (by linarith : 0 < 8 * (α_start - α_end))] at h
        exact h
      nlinarith
  have hmod_ball4 (z : Euc4) (hz : z ∈ U) :
      swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end z ∈ Metric.ball (0 : Euc4) 4 := by
    have hb := hparam_bnds z hz
    have hsq : ‖swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end z‖ ^ 2 =
        ‖euc4FstCLM (swarmMeridianBExt (param z))‖ ^ 2 + ‖euc4SndCLM (swarmMeridianBExt (param z))‖ ^ 2 := by
      change ‖swarmMeridianBExt (param z)‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]; ring
    have h1 : ‖euc4FstCLM (swarmMeridianBExt (param z))‖ ≤ 33 / 32 := by
      unfold swarmMeridianBExt
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_smul, norm_rotAngle2D]
      simp only [torusBaseE0, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, abs_one, abs_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, Real.sqrt_one, mul_one]
      have hc := abs_le.mp (Real.abs_cos_le_one ((euc4ToEuc2Prod (param z)).2 1 / 8))
      have hs := abs_le.mp (Real.abs_sin_le_one ((euc4ToEuc2Prod (param z)).2 1 / 8))
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : ‖euc4SndCLM (swarmMeridianBExt (param z))‖ ≤ 33 / 32 := by
      unfold swarmMeridianBExt
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_smul, norm_swarmDiskShift2D, norm_neg]
      have hc := abs_le.mp (Real.abs_cos_le_one ((euc4ToEuc2Prod (param z)).2 1 / 8))
      have hs := abs_le.mp (Real.abs_sin_le_one ((euc4ToEuc2Prod (param z)).2 1 / 8))
      rw [Real.norm_of_nonneg (by linarith)]
      have hfu : ‖(euc4ToEuc2Prod (param z)).1‖ ≤ 1 := by
        dsimp only [param]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_of_nonneg hb.1.le, norm_rotAngle2D]
        simp only [torusBaseE0, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, abs_one, abs_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
          add_zero, Real.sqrt_one, mul_one]
        exact hb.2.1.le
      nlinarith [norm_nonneg (euc4ToEuc2Prod (param z)).1]
    exact mem_ball_zero_iff.mpr <| by
      nlinarith [norm_nonneg (swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end z),
        norm_nonneg (euc4FstCLM (swarmMeridianBExt (param z))),
        norm_nonneg (euc4SndCLM (swarmMeridianBExt (param z)))]
  have hG_bij (z : Euc4) (hz : z ∈ U) :
      Function.Bijective (fderiv ℝ (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end) z) := by
    have hb := hparam_bnds z hz
    have hG_diff := (swM1Donor04DockG_contDiff r₀ θ₀ α_start α_end δ_w w_end).differentiable (by simp) z
    let w1 : ℝ := -(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0
    have hw1_abs : |w1 / 8| ≤ 1 / 8 := by
      have hw1_le : |w1| ≤ 1 := hb.2.2.2
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hcs_pos : (1 / 2 : ℝ) < Real.cos (w1 / 8) - Real.sin (w1 / 8) := by
      have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans hw1_abs)).2
      have hcos := Real.one_sub_sq_div_two_le_cos (x := w1 / 8)
      have hsq : (w1 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w1 / 8)]
      linarith
    have hinj : Function.Injective (fderiv ℝ (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end) z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hrow (i : Fin 4) : fderiv ℝ (fun q : Euc4 => (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end q) i) z v = 0 := by
        have hcomp := fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hG_diff
        change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end) z v = 0
        rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_zero]
      have hproj (k : Fin 4) (u : Euc4) : (EuclideanSpace.proj (𝕜 := ℝ) k : Euc4 →L[ℝ] ℝ) u = u k := rfl
      have hp (i : Fin 4) : HasFDerivAt (fun q : Euc4 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hdiv_fd : ∀ {f : Euc4 → ℝ} {L : Euc4 →L[ℝ] ℝ} (c : ℝ),
          HasFDerivAt f L z → HasFDerivAt (fun q => f q / c) (c⁻¹ • L) z := fun c hf => by
        simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹
      -- Row 0 ⇒ `v 0 = 0`
      have hw1_fd := hdiv_fd (8 : ℝ)
        ((((hasFDerivAt_const (1 : ℝ) z).fun_sub (hp 0)).const_mul (-(8 * α_start))).fun_add
          ((hp 0).const_mul (-(8 * α_end))))
      have hf0 := (hasFDerivAt_const (1 : ℝ) z).fun_sub
        (hdiv_fd (64 : ℝ) (((Real.hasDerivAt_cos (w1 / 8)).comp_hasFDerivAt z hw1_fd).fun_add
          ((Real.hasDerivAt_sin (w1 / 8)).comp_hasFDerivAt z hw1_fd)))
      have hv0 : v 0 = 0 := by
        have h0 := hrow 0
        have hfd0 : fderiv ℝ (fun q : Euc4 => (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end q) 0) z = _ := hf0.fderiv
        rw [hfd0] at h0
        simp only [sub_apply, smul_apply, add_apply, zero_apply, hproj, smul_eq_mul] at h0
        have hprod : (Real.cos (w1 / 8) - Real.sin (w1 / 8)) * ((α_start - α_end) * v 0) = 0 := by linarith
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by linarith))).resolve_left (by linarith)
      -- Row 1 ⇒ `v 1 = 0`
      let w0 : ℝ := w_end * z 0 + δ_w * Real.sin (Real.pi * z 0) + z 1
      have hw0_fd := hdiv_fd (8 : ℝ)
        ((((hp 0).const_mul w_end).fun_add
          (((Real.hasDerivAt_sin (Real.pi * z 0)).comp_hasFDerivAt z ((hp 0).const_mul Real.pi)).const_mul δ_w)).fun_add (hp 1))
      have hf1 := (hasDerivAt_swarmShiftAngle (w0 / 8)).comp_hasFDerivAt z hw0_fd
      have hv1 : v 1 = 0 := by
        have h1 := hrow 1
        have hfd1 : fderiv ℝ (fun q : Euc4 => (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end q) 1) z = _ := hf1.fderiv
        rw [hfd1] at h1
        simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, hproj,
          smul_eq_mul, hv0, mul_zero, zero_add, add_zero] at h1
        have hpos : (0 : ℝ) < 1 - (7 / 8 : ℝ) * Real.cos (w0 / 8) := by
          linarith [(abs_le.mp (Real.abs_cos_le_one (w0 / 8))).2]
        have hprod : (1 - (7 / 8 : ℝ) * Real.cos (w0 / 8)) * v 1 = 0 := by linarith
        exact (mul_eq_zero.mp hprod).resolve_left hpos.ne'
      -- Row 2 ⇒ `v 2 = 0`
      have hr2_fd := (hasFDerivAt_const (1 : ℝ) z).fun_sub
        (hdiv_fd (64 : ℝ) (((Real.hasDerivAt_cos (w1 / 8)).comp_hasFDerivAt z hw1_fd).fun_sub
          ((Real.hasDerivAt_sin (w1 / 8)).comp_hasFDerivAt z hw1_fd)))
      have hf2 := hr2_fd.fun_mul ((hasFDerivAt_const r₀ z).fun_add (hp 2))
      have hv2 : v 2 = 0 := by
        have h2 := hrow 2
        have hfd2 : fderiv ℝ (fun q : Euc4 => (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end q) 2) z = _ := hf2.fderiv
        rw [hfd2] at h2
        simp only [add_apply, sub_apply, smul_apply, zero_apply, hproj, smul_eq_mul,
          hv0, Function.comp_apply] at h2
        have hprod : (1 - (Real.cos (w1 / 8) - Real.sin (w1 / 8)) / 64) * v 2 = 0 := by linarith
        have hr2_pos : 0 < 1 - (Real.cos (w1 / 8) - Real.sin (w1 / 8)) / 64 := by
          linarith [(abs_le.mp (Real.abs_cos_le_one (w1 / 8))).2, (abs_le.mp (Real.abs_sin_le_one (w1 / 8))).1]
        exact (mul_eq_zero.mp hprod).resolve_left hr2_pos.ne'
      -- Row 3 ⇒ `v 3 = 0`
      have hβ_fd := (hasFDerivAt_const (θ₀ + Real.pi) z).fun_add (hp 3)
      have hcut_diff : DifferentiableAt ℝ (fun s : ℝ => swarmDiskCutoff (s ^ 2)) (r₀ + z 2) := by
        have hcd : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (4 * (s ^ 2 - 1 / 4))) :=
          Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))
        exact hcd.differentiable (by simp) (r₀ + z 2)
      have hcut_fd := hcut_diff.hasDerivAt.comp_hasFDerivAt z ((hasFDerivAt_const r₀ z).fun_add (hp 2))
      have hq_fd := (hasFDerivAt_const (1 / 16 : ℝ) z).fun_sub
        (((Real.hasDerivAt_sin (θ₀ + Real.pi + z 3)).comp_hasFDerivAt z hβ_fd).const_mul (7 / 8 : ℝ))
      have hf3 := hβ_fd.fun_add (hcut_fd.fun_mul hq_fd)
      have hv3 : v 3 = 0 := by
        have h3 := hrow 3
        have hfd3 : fderiv ℝ (fun q : Euc4 => (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end q) 3) z = _ := hf3.fderiv
        rw [hfd3] at h3
        simp only [add_apply, sub_apply, smul_apply, zero_apply, hproj, smul_eq_mul,
          hv2, Function.comp_apply] at h3
        have hfac : (1 - swarmDiskCutoff ((r₀ + z 2) ^ 2) * (7 / 8 : ℝ) *
            Real.cos (θ₀ + Real.pi + z 3)) * v 3 = 0 := by linarith
        obtain ⟨hc0, hc1⟩ := swarmDiskCutoff_mem_Icc ((r₀ + z 2) ^ 2)
        have hcos := abs_le.mp (Real.abs_cos_le_one (θ₀ + Real.pi + z 3))
        have hpos : 0 < 1 - swarmDiskCutoff ((r₀ + z 2) ^ 2) * (7 / 8 : ℝ) *
            Real.cos (θ₀ + Real.pi + z 3) := by nlinarith
        exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let C := (Qv.Q.cornerChart l).chart
  have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR
  have hF_phi : F = φ.map ∘ swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end := rfl
  have hmod_cd : ContDiff ℝ ∞ (swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end) :=
    contDiff_swarmMeridianBExt.comp hparam_cd
  refine ⟨hU_open, ?_, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
  · rw [hF_phi]; exact φ.smooth_on.comp hmod_cd.contMDiff.contMDiffOn hmod_ball4
  · rw [hF_phi]
    refine φ.comp_regular hmod_cd.contDiffAt (hmod_ball4 z hz) ?_
    have hev : swM1Donor04DockModel r₀ θ₀ α_start α_end δ_w w_end =ᶠ[𝓝 z]
        (swM1Donor04P2 ∘ swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end) := by
      filter_upwards [hU_open.mem_nhds hz] with q hq
      exact swM1Donor04Dock_factor r₀ θ₀ α_start α_end δ_w w_end (hparam_bnds q hq).1
    rw [hev.fderiv_eq, fderiv_comp z (swM1Donor04P2_contDiff.differentiable (by simp) _)
      ((swM1Donor04DockG_contDiff r₀ θ₀ α_start α_end δ_w w_end).differentiable (by simp) z)]
    let x1 : ℝ := (-(8 * α_start) * (1 - z 0) + -(8 * α_end) * z 0) / 8
    have hp0 : 0 < (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end z) 0 := by
      change 0 < 1 - (Real.cos x1 + Real.sin x1) / 64
      linarith [(abs_le.mp (Real.abs_cos_le_one x1)).2, (abs_le.mp (Real.abs_sin_le_one x1)).2]
    have hp2 : 0 < (swM1Donor04DockG r₀ θ₀ α_start α_end δ_w w_end z) 2 := by
      change 0 < (1 - (Real.cos x1 - Real.sin x1) / 64) * (r₀ + z 2)
      exact mul_pos (by linarith [(abs_le.mp (Real.abs_cos_le_one x1)).2, (abs_le.mp (Real.abs_sin_le_one x1)).1])
        (hparam_bnds z hz).1
    exact (swM1Donor04P2_bij_fderiv hp0 hp2).comp (hG_bij z hz)
  · have hmod := C.scaledEmbed_injOn hR.le
      (Metric.ball_subset_closedBall (hmod_ball4 z₁ hz₁))
      (Metric.ball_subset_closedBall (hmod_ball4 z₂ hz₂)) hEq
    have hb₁ := hparam_bnds z₁ hz₁
    have hb₂ := hparam_bnds z₂ hz₂
    have hp_eq : param z₁ = param z₂ :=
      childALead09_swarmMeridianBExt_injOn_box (hb₁.2.2.1.trans (by norm_num)) (hb₁.2.2.2.trans (by norm_num))
        (hb₂.2.2.1.trans (by norm_num)) (hb₂.2.2.2.trans (by norm_num)) hmod
    have hw1_eq : -(8 * α_start) * (1 - z₁ 0) + -(8 * α_end) * z₁ 0 =
        -(8 * α_start) * (1 - z₂ 0) + -(8 * α_end) * z₂ 0 := by
      simpa [param, euc2ProdToEuc4] using congrArg (fun q : Euc4 => q 3) hp_eq
    have hz0_eq : z₁ 0 = z₂ 0 := by nlinarith
    have hw0_eq : w_end * z₁ 0 + δ_w * Real.sin (Real.pi * z₁ 0) + z₁ 1 =
        w_end * z₂ 0 + δ_w * Real.sin (Real.pi * z₂ 0) + z₂ 1 := by
      simpa [param, euc2ProdToEuc4] using congrArg (fun q : Euc4 => q 2) hp_eq
    rw [hz0_eq] at hw0_eq
    have hz1_eq : z₁ 1 = z₂ 1 := add_left_cancel hw0_eq
    have hu_eq : (r₀ + z₁ 2) • rotAngle2D (θ₀ + z₁ 3) torusBaseE0 =
        (r₀ + z₂ 2) • rotAngle2D (θ₀ + z₂ 3) torusBaseE0 := by
      simpa [param, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).1) hp_eq
    have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hz2_eq : z₁ 2 = z₂ 2 := by
      have hn := congrArg norm hu_eq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb₁.1.le, Real.norm_of_nonneg hb₂.1.le,
        hrot1, hrot1, mul_one, mul_one] at hn
      linarith
    rw [hz2_eq] at hu_eq
    have hrot_eq := smul_right_injective (Euc 2) hb₂.1.ne' hu_eq
    have hdiff_small : |z₁ 3 - z₂ 3| < Real.pi / 2 := by
      have := abs_sub (z₁ 3) (z₂ 3); linarith [hz₁.2.2.2, hz₂.2.2.2]
    have hsin_diff : Real.sin (z₁ 3 - z₂ 3) = 0 := by
      have hc := congrArg (fun q : Euc 2 => q 0) hrot_eq
      have hs := congrArg (fun q : Euc 2 => q 1) hrot_eq
      simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, sub_zero, add_zero] at hc hs
      have hsub : z₁ 3 - z₂ 3 = (θ₀ + z₁ 3) - (θ₀ + z₂ 3) := by ring
      rw [hsub, Real.sin_sub, hs, hc]; ring
    have hz3_eq : z₁ 3 = z₂ 3 := sub_eq_zero.mp <| Real.strictMonoOn_sin.injOn
      ⟨(abs_lt.mp hdiff_small).1.le, (abs_lt.mp hdiff_small).2.le⟩ ⟨by linarith, by linarith⟩
      (hsin_diff.trans Real.sin_zero.symm)
    ext i; fin_cases i <;> assumption

end DockChartRegularity

/-! ## Section 2: Master Pre-Tip 4D Docking Bridge & Unconditional Half-Offset / `w = 0` Corollaries -/

section PreTipDockingTube

private lemma swM1Donor04_rotAngle2D_arg_eq_unit (v : Euc 2) (hv : ‖v‖ = 1) :
    rotAngle2D (Complex.arg (⟨v 0, v 1⟩ : ℂ)) torusBaseE0 = v := by
  have hsq : v 0 * v 0 + v 1 * v 1 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two, hv, one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
  have hzn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [hsq]
  have hne : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at hzn; norm_num at hzn
  ext i; fin_cases i
  · simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
    rw [Complex.cos_arg hne, hzn, div_one]; rfl
  · simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    rw [Complex.sin_arg, hzn, div_one]; rfl

private lemma swM1Donor04_rotAngle2D_rel_arcsin (v₀ : Euc 2) (hv₀ : ‖v₀‖ = 1)
    {v : Euc 2} (hv : 0 < ‖v‖)
    (hre : 0 < ((⟨v 0, v 1⟩ : ℂ) / (⟨v₀ 0, v₀ 1⟩ : ℂ)).re) :
    let θ_att := Complex.arg (⟨v₀ 0, v₀ 1⟩ : ℂ)
    let z_rel : ℂ := ⟨v 0, v 1⟩ / ⟨v₀ 0, v₀ 1⟩
    ‖v‖ • rotAngle2D (θ_att + Real.arcsin (z_rel.im / ‖v‖)) torusBaseE0 = v := by
  intro θ_att z_rel
  have hv0_sq : v₀ 0 * v₀ 0 + v₀ 1 * v₀ 1 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v₀; rw [Fin.sum_univ_two, hv₀, one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
  have hv_sq : v 0 * v 0 + v 1 * v 1 = ‖v‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
  let c₀ : ℂ := ⟨v₀ 0, v₀ 1⟩
  let c : ℂ := ⟨v 0, v 1⟩
  have hc0_n : ‖c₀‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [c₀, hv0_sq]
  have hc_n : ‖c‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [c, hv_sq, Real.sqrt_sq (norm_nonneg v)]
  have hc0_ne : c₀ ≠ 0 := fun h => by rw [h, norm_zero] at hc0_n; norm_num at hc0_n
  have hzr_n : ‖z_rel‖ = ‖v‖ := by rw [norm_div, hc_n, hc0_n, div_one]
  have hzr_sq : z_rel.re ^ 2 + z_rel.im ^ 2 = ‖v‖ ^ 2 := by
    have h := Complex.normSq_apply z_rel
    have hn : Complex.normSq z_rel = ‖v‖ ^ 2 := by
      rw [← hzr_n, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    nlinarith
  have him_le : |z_rel.im / ‖v‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hv, div_le_one hv]
    have : z_rel.im ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg z_rel.re]
    nlinarith [abs_nonneg z_rel.im, sq_abs z_rel.im]
  have hsin : Real.sin (Real.arcsin (z_rel.im / ‖v‖)) = z_rel.im / ‖v‖ :=
    Real.sin_arcsin (abs_le.mp him_le).1 (abs_le.mp him_le).2
  have hcos : Real.cos (Real.arcsin (z_rel.im / ‖v‖)) = z_rel.re / ‖v‖ := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (z_rel.im / ‖v‖) ^ 2 = (z_rel.re / ‖v‖) ^ 2 := by field_simp [hv.ne']; linarith
    rw [h1, Real.sqrt_sq (div_nonneg hre.le hv.le)]
  have hrot0 := swM1Donor04_rotAngle2D_arg_eq_unit v₀ hv₀
  have hcos0 : Real.cos θ_att = v₀ 0 := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun q : Euc 2 => q 0) hrot0
  have hsin0 : Real.sin θ_att = v₀ 1 := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun q : Euc 2 => q 1) hrot0
  have hmul : z_rel * c₀ = c := div_mul_cancel₀ c hc0_ne
  ext i; fin_cases i
  · change ‖v‖ * (Real.cos (θ_att + Real.arcsin (z_rel.im / ‖v‖)) * 1 -
        Real.sin (θ_att + Real.arcsin (z_rel.im / ‖v‖)) * 0) = v 0
    rw [mul_one, mul_zero, sub_zero, Real.cos_add, hcos0, hsin0, hcos, hsin]
    have hre_c : z_rel.re * v₀ 0 - z_rel.im * v₀ 1 = v 0 := by
      simpa [c, c₀, Complex.mul_re] using congrArg Complex.re hmul
    field_simp [hv.ne']; linarith
  · change ‖v‖ * (Real.sin (θ_att + Real.arcsin (z_rel.im / ‖v‖)) * 1 +
        Real.cos (θ_att + Real.arcsin (z_rel.im / ‖v‖)) * 0) = v 1
    rw [mul_one, mul_zero, add_zero, Real.sin_add, hcos0, hsin0, hcos, hsin]
    have him_c : z_rel.re * v₀ 1 + z_rel.im * v₀ 0 = v 1 := by
      simpa [c, c₀, Complex.mul_im] using congrArg Complex.im hmul
    field_simp [hv.ne']; linarith

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Master Pre-Tip 4D Docking Bridge (`swM1Donor04_preTip_docking_tube_param`)**:
Given an actual `SwAlphaBody_05`/`SwAlphaBody_06` straight chord on Stage-1 `.parallelTorus`
B-partner `y` and ANY offset target `(α_end, w_end)` (`0 < α_end < α_y`, `0 ≤ w_end ≤ 1/4`) whose
`r_u = 1` endpoint avoids other cap cores `G.C w_idx` (`w_idx ≠ y`), chooses `s_dock ∈ (0, 1)`
(`r_dock ∈ (max (1/2) (G.r_col y), 1)`) and builds a `C^∞`, `Bijective fderiv`, globally `Set.InjOn`
open 4D docking tube `F_dock` on `U_dock` joining `(G.C y).disc.core u_dock` to
`swCaseAAltRealWallChart Qv l_y (arcsin(-8 α_end)) θ₀ e ![r_dock, w_end, 0, 0]` (for ANY `e`!)
while strictly avoiding `v6StepDKbB Qv`, own B-attachment, `s2bZopen Qv S1`, `s2bZcore sep y`, and
ALL `G.C w_idx` (`w_idx ≠ y`) inside `range (outCaps.toF3S2.clean.capB l_y).disc.framing`. -/
theorem swM1Donor04_preTip_docking_tube_param
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (hpar : S1.isParTorus k_y (j_y.cast (sep.hG_eq k_y)))
    (_hy_eq : (Sel.partner p.1 p.2).1 = ⟨k_y, ⟨.inr j_y, hpar⟩⟩)
    (l_y : Qv.Q.S.κ) (sgn : Bool) {α_y ρ_y : ℝ}
    {hα : |α_y| ≤ 1 / 16} {hρ0 : 0 < ρ_y} {hρ32 : ρ_y ≤ 1 / 32} {hA hB}
    (hk : S1.kind k_y (j_y.cast (sep.hG_eq k_y)) = .parallelTorus l_y sgn α_y ρ_y hα hρ0 hρ32 hA hB)
    {d : Euc 2} {t_max : ℝ} {w_att : BoundaryS1}
    (hw_att : w_att.1 = (Sel.partner p.1 p.2).2.1 + t_max • d)
    (htip_clean : ∀ w_idx, w_idx ≠ ⟨k_y, ⟨.inr j_y, hpar⟩⟩ →
      (G.C ⟨k_y, ⟨.inr j_y, hpar⟩⟩).disc.core (boundaryS1ToD2 w_att) ∉ Set.range (G.C w_idx).disc.core)
    {α_end w_end : ℝ} (hαe_pos : 0 < α_end) (hαe_lt : α_end < α_y)
    (hwe_nn : 0 ≤ w_end) (hwe_le : w_end ≤ 1 / 4)
    (hend_clean : w_end ≠ 0 ∨
      ∀ w_idx, w_idx ≠ ⟨k_y, ⟨.inr j_y, hpar⟩⟩ →
        (Qv.Q.cornerChart l_y).chart.scaledEmbed
          (swarmMeridianBExt (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv w_att.1,
            WithLp.toLp 2 ![w_end, -(8 * α_end)]))) ∉ Set.range (G.C w_idx).disc.core) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k_y, ⟨.inr j_y, hpar⟩⟩
    let v₀ : ClosedD2 := (Sel.partner p.1 p.2).2
    ∃ (s_dock r_dock θ₀ δ : ℝ) (hu_dock : ‖v₀.1 + (s_dock * t_max) • d‖ < 1),
      0 < s_dock ∧ s_dock < 1 ∧
      max (1 / 2) (G.r_col y) < r_dock ∧ r_dock < 1 ∧
      r_dock = ‖v₀.1 + (s_dock * t_max) • d‖ ∧
      0 < δ ∧ δ ≤ 1 / 8 ∧
      let U_dock : Set Euc4 := {z : Euc4 | z 0 ∈ Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
      let F_dock : Euc4 → M := swM1Donor04DockChart Qv l_y r_dock θ₀ α_y α_end (1 / 8) w_end
      IsOpen U_dock ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_dock U_dock ∧
      (∀ z ∈ U_dock, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_dock z) ∘ F_dock) z)) ∧
      Set.InjOn F_dock U_dock ∧
      F_dock (WithLp.toLp 2 ![0, 0, 0, 0]) =
        (G.C y).disc.core ⟨v₀.1 + (s_dock * t_max) • d, mem_closedBall_zero_iff.mpr hu_dock.le⟩ ∧
      (∀ e : ℝ, F_dock (WithLp.toLp 2 ![1, 0, 0, 0]) =
        swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α_end))) θ₀ e (WithLp.toLp 2 ![r_dock, w_end, 0, 0])) ∧
      (∀ z ∈ U_dock,
        F_dock z ∉ v6StepDKbB Qv ∧
        F_dock z ∉ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map ∧
        F_dock z ∉ s2bZopen Qv S1 ∧
        F_dock z ∉ s2bZcore sep y ∧
        F_dock z ∈ Set.range (outCaps.toF3S2.clean.capB l_y).disc.framing ∧
        ∀ w_idx, w_idx ≠ y → F_dock z ∉ Set.range (G.C w_idx).disc.core) := by
  classical
  intro y v₀
  have hv₀_lt : ‖v₀.1‖ < 1 := by
    have h1 := Sel.partner_lt_rcol p.1 p.2
    have h2 := (G.hr_col (Sel.partner p.1 p.2).1).2
    exact h1.trans h2
  have hchord_lt : ∀ s : ℝ, 0 ≤ s → s < 1 → ‖v₀.1 + (s * t_max) • d‖ < 1 := fun s hs0 hs1 => by
    have haff : v₀.1 + (s * t_max) • d = (1 - s) • v₀.1 + s • w_att.1 := by
      rw [hw_att, smul_add, smul_smul]; module
    rw [haff]
    have hle := norm_add_le ((1 - s) • v₀.1) (s • w_att.1)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le),
      Real.norm_of_nonneg hs0, mem_sphere_zero_iff_norm.mp w_att.2, mul_one] at hle
    nlinarith [mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hv₀_lt)]
  have hb := hClear.1 ⟨k_y, j_y.cast (sep.hG_eq k_y), hpar⟩
  obtain ⟨hl_eq, _, hα_eq, _⟩ := S1.parTorus_eq_of_kind k_y (j_y.cast (sep.hG_eq k_y)) hk hpar
  have hαpos : 0 < α_y := hα_eq ▸ hb.1
  have hα200 : α_y ≤ 1 / 200 := hα_eq ▸ hb.2.1
  let u'_att : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv w_att.1
  have hu'_att_norm : ‖u'_att‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp w_att.2
  let θ_att : ℝ := Complex.arg (⟨u'_att 0, u'_att 1⟩ : ℂ)
  have hrot_att : rotAngle2D θ_att torusBaseE0 = u'_att :=
    swM1Donor04_rotAngle2D_arg_eq_unit u'_att hu'_att_norm
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ,
    Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Z_other : Set M := ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y},
    Set.range (G.C w.1).disc.core
  have hZM1_cl : IsClosed Z_M1 := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hA : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) :=
      ((s2b_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed
    have hB : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
      ((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
    have hEq : Z_M1 = (⋃ m, Set.range (sep.M_A1 m).disc.core) ∪ (⋃ m, Set.range (sep.M_B1 m).disc.core) ∪
        (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      ext x; constructor
      · intro hx; rcases Set.mem_iUnion.mp hx with ⟨m, hA' | hD⟩
        · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨m, hA'⟩))
        · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hD
          rcases hD with hNS | ⟨u, _, rfl⟩
          · exact Or.inr (Set.mem_iUnion.mpr ⟨m, hNS⟩)
          · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, u, rfl⟩))
      · rintro ((hA' | hB') | hNS)
        · rcases Set.mem_iUnion.mp hA' with ⟨m, hm⟩; exact Set.mem_iUnion.mpr ⟨m, Or.inl hm⟩
        · rcases Set.mem_iUnion.mp hB' with ⟨m, u, rfl⟩
          exact Set.mem_iUnion.mpr ⟨m, Or.inr (by
            by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
            · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
              exact Or.inr ⟨u, hu, rfl⟩
            · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
              refine Or.inl (Or.inr ⟨swarmModelMeridianB.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu, rfl⟩, rfl⟩, ?_⟩)
              exact (sep.validMB1.hCollar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hu)).symm)⟩
        · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          refine Set.mem_iUnion.mpr ⟨m, Or.inr ?_⟩
          rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
          exact Or.inl hm
    rw [hEq]
    exact (hA.union hB).union (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hZother_cl : IsClosed Z_other := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact ((G.lf.comp_injective Subtype.val_injective).subset fun w => (G.C w.1).disc.range_core_subset).isClosed_iUnion
      fun w => (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  -- Helper identifying `(G.C y).disc.core u` on `G.r_col y ≤ ‖u‖`.
  have hCore_collar : ∀ (u : ClosedD2), G.r_col y ≤ ‖(u : Euc 2)‖ →
      (G.C y).disc.core u = (Qv.Q.cornerChart l_y).chart.scaledEmbed
        (swarmMeridianBExt (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv u.1,
          WithLp.toLp 2 ![(0 : ℝ), -(8 * α_y)]))) := fun u hu => by
    let pv : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := (G.hr_col y).1.trans hu
    have h1 : (G.C y).disc.core u =
        ((outCaps.toF3S2.clean.capB (S1.parTorusLabel k_y (j_y.cast (sep.hG_eq k_y)) hpar)).swarmParSubCap
          (S1.parTorusSgn k_y (j_y.cast (sep.hG_eq k_y)) hpar)
          (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds k_y (j_y.cast (sep.hG_eq k_y)) hpar).1)
          (S1.parTorus_bounds k_y (j_y.cast (sep.hG_eq k_y)) hpar).2.1
          (S1.parTorus_bounds k_y (j_y.cast (sep.hG_eq k_y)) hpar).2.2).disc.framing pv := by
      change (G.C y).disc.framing pv = _
      rw [G.collar y pv hu]
      exact (sep.hCpar_collar k_y j_y hpar pv hu_half).2
    rw [h1]
    obtain ⟨u', w', hu', hw', hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem
      (outCaps.toF3S2.clean.capB (S1.parTorusLabel k_y (j_y.cast (sep.hG_eq k_y)) hpar))
      (S1.parTorusSgn k_y (j_y.cast (sep.hG_eq k_y)) hpar)
      (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds k_y (j_y.cast (sep.hG_eq k_y)) hpar).1)
      (S1.parTorus_bounds k_y (j_y.cast (sep.hG_eq k_y)) hpar).2.1
      (S1.parTorus_bounds k_y (j_y.cast (sep.hG_eq k_y)) hpar).2.2 pv
    rw [hF, outCaps.toF3S2.clean.capB_outer_eq _ (u', w') (by change 1 / 2 ≤ ‖(u' : Euc 2)‖; rw [hn]; exact hu_half)]
    have hsc : (Qv.Q.cornerChart (S1.parTorusLabel k_y (j_y.cast (sep.hG_eq k_y)) hpar)).chart.scaledEmbed
        (swarmModelMeridianB.framing (u', w')) =
        (Qv.Q.cornerChart l_y).chart.scaledEmbed (swarmModelMeridianB.framing (u', w')) := by rw [hl_eq]
    rw [hsc]
    congr 1; change swarmMeridianBExt (handleToEuc4 (u', w')) = _
    congr 1; unfold handleToEuc4; congr 1; apply Prod.ext
    · exact hu'
    · ext i; fin_cases i
      · rw [hw']; simp [pv]
      · rw [hw']; simp [pv, hα_eq]
  -- Wall-level compact arc `t ∈ [0, 1]` at `(r₀ = 1, θ_att)` avoids `Z_M1 ∪ Z_other`.
  let F_wall : Euc4 → M := swM1Donor04DockChart Qv l_y 1 θ_att α_y α_end (1 / 8) w_end
  let K_seg : Set Euc4 := (fun t : ℝ => (WithLp.toLp 2 ![t, 0, 0, 0] : Euc4)) '' Icc 0 1
  have hK_cpt : IsCompact K_seg := isCompact_Icc.image <|
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hTip_eq : F_wall (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C y).disc.core (boundaryS1ToD2 w_att) := by
    rw [hCore_collar (boundaryS1ToD2 w_att) (by
      change G.r_col y ≤ ‖w_att.1‖; rw [mem_sphere_zero_iff_norm.mp w_att.2]; exact (G.hr_col y).2.le)]
    dsimp only [F_wall, swM1Donor04DockChart, swM1Donor04DockModel]
    congr 2; congr 1; apply Prod.ext
    · simp [hrot_att, u'_att, boundaryS1ToD2]
    · ext i; fin_cases i <;> simp
  have hK_clear : ∀ z ∈ K_seg, F_wall z ∉ Z_M1 ∪ Z_other := by
    rintro _ ⟨t, ht, rfl⟩
    let w_t : Euc 2 := WithLp.toLp 2 ![w_end * t + (1 / 8 : ℝ) * Real.sin (Real.pi * t),
      -(8 * α_y) * (1 - t) + -(8 * α_end) * t]
    have hFw_eq : F_wall (WithLp.toLp 2 ![t, 0, 0, 0]) =
        (Qv.Q.cornerChart l_y).chart.scaledEmbed (swarmMeridianBExt (euc2ProdToEuc4 (u'_att, w_t))) := by
      dsimp only [F_wall, swM1Donor04DockChart, swM1Donor04DockModel, w_t]
      congr 2; congr 1; apply Prod.ext
      · simp [hrot_att]
      · ext i; fin_cases i <;> simp
    have hw_norm : ‖w_t‖ ≤ 1 / 2 := by
      have h0 : |w_t 0| ≤ 3 / 8 := by
        change |w_end * t + (1 / 8 : ℝ) * Real.sin (Real.pi * t)| ≤ 3 / 8
        have h1 : |w_end * t| ≤ 1 / 4 := by rw [abs_mul, abs_of_nonneg hwe_nn, abs_of_nonneg ht.1]; nlinarith [ht.2]
        have h2 : |(1 / 8 : ℝ) * Real.sin (Real.pi * t)| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
        linarith [abs_add_le (w_end * t) ((1 / 8 : ℝ) * Real.sin (Real.pi * t))]
      have h1 : |w_t 1| ≤ 1 / 25 := by
        change |-(8 * α_y) * (1 - t) + -(8 * α_end) * t| ≤ 1 / 25
        rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
      have hsq : ‖w_t‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (w_t 0), abs_nonneg (w_t 1)]
      nlinarith [norm_nonneg w_t]
    obtain ⟨hNM1, hNw0, _⟩ := swM1Donor04_negMeridianB_wall_clear_M1_and_caps (sep := sep)
      hFull G l_y hu'_att_norm hw_norm
      (by change -(1 / 2 : ℝ) ≤ -(8 * α_y) * (1 - t) + -(8 * α_end) * t; nlinarith [ht.1, ht.2])
      (by change -(8 * α_y) * (1 - t) + -(8 * α_end) * t < 0; nlinarith [ht.1, ht.2])
    rintro (hM | hO)
    · rw [hFw_eq] at hM; exact hNM1 hM
    · rcases Set.mem_iUnion.mp hO with ⟨⟨w_idx, hwne⟩, hwmem⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hTip_eq] at hwmem; exact htip_clean w_idx hwne hwmem
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rcases hend_clean with hwe0 | hcl
          · rw [hFw_eq] at hwmem
            exact hNw0 (by
              change w_end * 1 + (1 / 8 : ℝ) * Real.sin (Real.pi * 1) ≠ 0
              rw [mul_one, mul_one, Real.sin_pi, mul_zero, add_zero]; exact hwe0) w_idx hwmem
          · rw [hFw_eq] at hwmem
            have hwt1 : w_t = WithLp.toLp 2 ![w_end, -(8 * α_end)] := by
              ext i; fin_cases i
              · simp [w_t, Real.sin_pi]
              · simp [w_t]
            rw [hwt1] at hwmem; exact hcl w_idx hwne hwmem
        · rw [hFw_eq] at hwmem
          have hsin_pos : 0 < Real.sin (Real.pi * t) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
          exact hNw0 (by
            change w_end * t + (1 / 8 : ℝ) * Real.sin (Real.pi * t) ≠ 0
            linarith [mul_nonneg hwe_nn ht0.le]) w_idx hwmem
  -- Open thickening `Metric.thickening δ₀ K_seg ⊆ W_open ∩ F_wall ⁻¹' (Z_M1 ∪ Z_other)ᶜ`.
  let W_open : Set Euc4 := {z : Euc4 | |z 2| < 1 / 2}
  have hW_open : IsOpen W_open :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const
  have hFwall_cont : ContinuousOn F_wall W_open := by
    have hmod_cont : Continuous (swM1Donor04DockModel 1 θ_att α_y α_end (1 / 8) w_end) := by
      have hp (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have hrot : Continuous (fun z : Euc4 => rotAngle2D (θ_att + z 3) torusBaseE0) := by
        have hEq : (fun z : Euc4 => rotAngle2D (θ_att + z 3) torusBaseE0) =
            fun z => WithLp.toLp 2 ![Real.cos (θ_att + z 3), Real.sin (θ_att + z 3)] := by
          funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
        rw [hEq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos.comp (continuous_const.add (hp 3)); exact Real.continuous_sin.comp (continuous_const.add (hp 3)))
      have hw_c : Continuous (fun z : Euc4 =>
          (WithLp.toLp 2 ![w_end * z 0 + (1 / 8 : ℝ) * Real.sin (Real.pi * z 0) + z 1,
            -(8 * α_y) * (1 - z 0) + -(8 * α_end) * z 0] : Euc 2)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by
            fin_cases i
            · exact ((continuous_const.mul (hp 0)).add (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (hp 0))))).add (hp 1)
            · exact (continuous_const.mul (continuous_const.sub (hp 0))).add (continuous_const.mul (hp 0)))
      exact contDiff_swarmMeridianBExt.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (((continuous_const.add (hp 2)).smul hrot).prodMk hw_c))
    refine ((Qv.Q.cornerChart l_y).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l_y).scale_four.le).comp
      hmod_cont.continuousOn fun z hz => childALead09_swarmMeridianBExt_mem_closedBall4 ?_
    simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, norm_rotAngle2D]
    simp only [torusBaseE0, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_one, abs_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, Real.sqrt_one, mul_one]
    have hz2 : |z 2| < 1 / 2 := hz
    have := abs_add_le (1 : ℝ) (z 2); rw [abs_one] at this; linarith
  let V_open : Set Euc4 := W_open ∩ F_wall ⁻¹' (Z_M1 ∪ Z_other)ᶜ
  have hV_open : IsOpen V_open := hFwall_cont.isOpen_inter_preimage hW_open (hZM1_cl.union hZother_cl).isOpen_compl
  have hK_sub_V : K_seg ⊆ V_open := fun z hz => by
    refine ⟨?_, hK_clear z hz⟩
    rcases hz with ⟨t, _, rfl⟩
    change |(0 : ℝ)| < 1 / 2; norm_num
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK_cpt.exists_thickening_subset_open hV_open hK_sub_V
  -- Choose `s_dock ∈ (0, 1)` close to `1` so radius & relative angle lie well inside `δ₀ / 8`.
  let u_s : ℝ → Euc 2 := fun s => swarmPuncDiskDiffeo2D.toEquiv (v₀.1 + (s * t_max) • d)
  let r_fun : ℝ → ℝ := fun s => ‖u_s s‖
  let c_att : ℂ := ⟨u'_att 0, u'_att 1⟩
  let z_rel : ℝ → ℂ := fun s => (⟨(u_s s) 0, (u_s s) 1⟩ : ℂ) / c_att
  let dθ_fun : ℝ → ℝ := fun s => Real.arcsin ((z_rel s).im / r_fun s)
  have hu_s_cont : Continuous u_s :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous.comp
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
  have hr_cont : Continuous r_fun := hu_s_cont.norm
  have hzr_cont : Continuous z_rel := by
    have hEq : z_rel = fun s => (((u_s s) 0 : ℂ) + ((u_s s) 1 : ℂ) * Complex.I) / c_att := funext fun s => by
      dsimp only [z_rel]; congr 1; apply Complex.ext <;> simp
    rw [hEq]
    exact ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu_s_cont)).add
      ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu_s_cont)).mul
        continuous_const)).div_const c_att
  have hu_s1 : u_s 1 = u'_att := by simp [u_s, u'_att, hw_att, v₀]
  have hr1 : r_fun 1 = 1 := by simp [r_fun, hu_s1, hu'_att_norm]
  have hc_att_ne : c_att ≠ 0 := by
    have hsq : u'_att 0 * u'_att 0 + u'_att 1 * u'_att 1 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u'_att; rw [Fin.sum_univ_two, hu'_att_norm, one_pow] at h
      simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
    intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
    simp [c_att] at h0 h1; nlinarith
  have hzr1 : z_rel 1 = 1 := by
    change (⟨(u_s 1) 0, (u_s 1) 1⟩ : ℂ) / c_att = 1
    rw [hu_s1]; exact div_self hc_att_ne
  have hdθ_at1 : ContinuousAt dθ_fun 1 :=
    (Real.continuous_arcsin.continuousAt).comp
      ((Complex.continuous_im.comp hzr_cont).continuousAt.div hr_cont.continuousAt (by rw [hr1]; norm_num))
  have hdθ1 : dθ_fun 1 = 0 := by simp [dθ_fun, hzr1, hr1]
  have hr_thr : max (max (1 / 2) (G.r_col y)) (1 - δ₀ / 8) < r_fun 1 := by
    rw [hr1]; exact max_lt (max_lt (by norm_num) (G.hr_col y).2) (by linarith)
  have hev_all : ∀ᶠ s in 𝓝 (1 : ℝ),
      max (max (1 / 2) (G.r_col y)) (1 - δ₀ / 8) < r_fun s ∧
      0 < (z_rel s).re ∧ |dθ_fun s| < δ₀ / 8 := by
    have h1 := (hr_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr_thr))
    have h2 := ((Complex.continuous_re.comp hzr_cont).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show (0 : ℝ) < (z_rel 1).re by simp [hzr1])))
    have h3 := (hdθ_at1.abs.preimage_mem_nhds (Iio_mem_nhds (show |dθ_fun 1| < δ₀ / 8 by rw [hdθ1, abs_zero]; linarith)))
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3 using ⟨hs1, hs2, hs3⟩
  obtain ⟨η_s, hη_pos, hη_spec⟩ := Metric.eventually_nhds_iff.mp hev_all
  let s_dock : ℝ := max (1 / 2) (1 - η_s / 2)
  have hs_pos : 0 < s_dock := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs_lt1 : s_dock < 1 := max_lt (by norm_num) (by linarith)
  have hs_close : dist s_dock 1 < η_s := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (1 / 2 : ℝ) (1 - η_s / 2)]
  obtain ⟨hr_lo_all, hre_pos, hdθ_lt⟩ := hη_spec hs_close
  let r_dock : ℝ := r_fun s_dock
  have hr_eq_norm : r_dock = ‖v₀.1 + (s_dock * t_max) • d‖ := norm_swarmPuncDiskDiffeo2D _
  have hu_dock : ‖v₀.1 + (s_dock * t_max) • d‖ < 1 := hchord_lt s_dock hs_pos.le hs_lt1
  have hr_lt1 : r_dock < 1 := hr_eq_norm ▸ hu_dock
  have hr_max : max (1 / 2) (G.r_col y) < r_dock := lt_of_le_of_lt (le_max_left _ _) hr_lo_all
  have hr_half : 1 / 2 < r_dock := lt_of_le_of_lt (le_max_left _ _) hr_max
  have hr_close : 1 - δ₀ / 8 < r_dock := lt_of_le_of_lt (le_max_right _ _) hr_lo_all
  let Δθ : ℝ := dθ_fun s_dock
  let θ₀ : ℝ := θ_att + Δθ
  have hrot_dock : r_dock • rotAngle2D θ₀ torusBaseE0 = u_s s_dock :=
    swM1Donor04_rotAngle2D_rel_arcsin u'_att hu'_att_norm (by linarith) hre_pos
  let δ : ℝ := min (δ₀ / 8) (min ((1 - r_dock) / 2) (min ((r_dock - 1 / 2) / 2) (min (1 / 8) (α_end / (2 * α_y)))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by norm_num) (div_pos hαe_pos (by linarith)))))
  have hδ_δ0 : δ ≤ δ₀ / 8 := min_le_left _ _
  have hδ_rhi : δ ≤ (1 - r_dock) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rlo : δ ≤ (r_dock - 1 / 2) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_18 : δ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_α : δ ≤ α_end / (2 * α_y) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hU_open, hF_cd, hF_bij, hF_inj⟩ :=
    swM1Donor04_dockChart_regular_and_injOn Qv l_y hr_half hαe_lt hα200 hαe_pos
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)])
      (by rw [abs_of_nonneg hwe_nn]; exact hwe_le) hδ_18 (by linarith)
  refine ⟨s_dock, r_dock, θ₀, δ, hu_dock, hs_pos, hs_lt1, hr_max, hr_lt1, hr_eq_norm,
    hδ_pos, hδ_18, hU_open, hF_cd, hF_bij, hF_inj, ?_, ?_, ?_⟩
  · rw [hCore_collar ⟨v₀.1 + (s_dock * t_max) • d, mem_closedBall_zero_iff.mpr hu_dock.le⟩
      (by change G.r_col y ≤ ‖v₀.1 + (s_dock * t_max) • d‖; linarith [le_max_right (1 / 2 : ℝ) (G.r_col y)])]
    dsimp only [swM1Donor04DockChart, swM1Donor04DockModel]
    congr 2; congr 1; apply Prod.ext
    · change (r_dock + 0) • rotAngle2D (θ₀ + 0) torusBaseE0 = u_s s_dock
      rw [add_zero, add_zero, hrot_dock]
    · ext i; fin_cases i <;> simp
  · intro e
    dsimp only [swM1Donor04DockChart, swM1Donor04DockModel, swCaseAAltRealWallChart, swCaseAAltRealWallModel]
    congr 2; congr 1; apply Prod.ext
    · simp
    · have hsin : Real.sin (Real.arcsin (-(8 * α_end))) = -(8 * α_end) :=
        Real.sin_arcsin (by linarith) (by linarith)
      have hcos_ne : Real.cos (Real.arcsin (-(8 * α_end))) ≠ 0 := by
        have hsin_sq : Real.sin (Real.arcsin (-(8 * α_end))) ^ 2 = (-(8 * α_end)) ^ 2 := by rw [hsin]
        have hsq : Real.cos (Real.arcsin (-(8 * α_end))) ^ 2 = 1 - (-(8 * α_end)) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (Real.arcsin (-(8 * α_end))), hsin_sq]
        intro h0; rw [h0] at hsq; nlinarith
      ext i; fin_cases i
      · change w_end * 1 + (1 / 8 : ℝ) * Real.sin (Real.pi * 1) + 0 =
          w_end * (Real.cos (Real.arcsin (-(8 * α_end)) + e * 0) / Real.cos (Real.arcsin (-(8 * α_end))))
        rw [mul_one, mul_one, Real.sin_pi, mul_zero, add_zero, add_zero, mul_zero, add_zero, div_self hcos_ne, mul_one]
      · change -(8 * α_y) * (1 - 1) + -(8 * α_end) * 1 = Real.sin (Real.arcsin (-(8 * α_end)) + e * 0)
        rw [sub_self, mul_zero, zero_add, mul_one, mul_zero, add_zero, hsin]
  · intro z hz
    -- Shift to `F_wall z'` inside `Metric.thickening δ₀ K_seg ⊆ V_open`.
    let z' : Euc4 := WithLp.toLp 2 ![z 0, z 1, (r_dock - 1) + z 2, Δθ + z 3]
    have hFz_eq : swM1Donor04DockChart Qv l_y r_dock θ₀ α_y α_end (1 / 8) w_end z = F_wall z' := by
      dsimp only [F_wall, swM1Donor04DockChart, swM1Donor04DockModel, z']
      congr 2; congr 1; apply Prod.ext
      · change (r_dock + z 2) • rotAngle2D (θ₀ + z 3) torusBaseE0 =
          (1 + ((r_dock - 1) + z 2)) • rotAngle2D (θ_att + (Δθ + z 3)) torusBaseE0
        congr 1
        · ring
        · congr 1; dsimp [θ₀]; ring
      · simp
    let t_cl : ℝ := min 1 (max 0 (z 0))
    have ht_mem : t_cl ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hdist_lt : dist z' (WithLp.toLp 2 ![t_cl, 0, 0, 0]) < δ₀ := by
      have hd0 : |z 0 - t_cl| < δ := by
        rw [abs_lt]; constructor
        · dsimp [t_cl]; rcases le_total (z 0) 0 with h | h
          · rw [max_eq_left h, min_eq_right zero_le_one]; linarith [hz.1.1]
          · rw [max_eq_right h]; rcases le_total 1 (z 0) with h1 | h1
            · rw [min_eq_left h1]; linarith
            · rw [min_eq_right h1]; linarith
        · dsimp [t_cl]; rcases le_total (z 0) 0 with h | h
          · rw [max_eq_left h, min_eq_right zero_le_one]; linarith
          · rw [max_eq_right h]; rcases le_total 1 (z 0) with h1 | h1
            · rw [min_eq_left h1]; linarith [hz.1.2]
            · rw [min_eq_right h1]; linarith
      have hd1 : |z 1| < δ := hz.2.1
      have hd2 : |(r_dock - 1) + z 2| < δ₀ / 4 := by
        have h1 : |r_dock - 1| < δ₀ / 8 := by rw [abs_of_neg (by linarith)]; linarith
        linarith [abs_add_le (r_dock - 1) (z 2), hz.2.2.1]
      have hd3 : |Δθ + z 3| < δ₀ / 4 := by
        linarith [abs_add_le Δθ (z 3), hdθ_lt, hz.2.2.2]
      rw [dist_eq_norm]
      have hsq : ‖z' - WithLp.toLp 2 ![t_cl, 0, 0, 0]‖ ^ 2 < δ₀ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs]
        change |z 0 - t_cl| ^ 2 + |z 1 - 0| ^ 2 + |((r_dock - 1) + z 2) - 0| ^ 2 + |(Δθ + z 3) - 0| ^ 2 < δ₀ ^ 2
        rw [sub_zero, sub_zero, sub_zero]
        have h0s : |z 0 - t_cl| ^ 2 < (δ₀ / 8) ^ 2 := by nlinarith [abs_nonneg (z 0 - t_cl)]
        have h1s : |z 1| ^ 2 < (δ₀ / 8) ^ 2 := by nlinarith [abs_nonneg (z 1)]
        have h2s : |(r_dock - 1) + z 2| ^ 2 < (δ₀ / 4) ^ 2 := by nlinarith [abs_nonneg ((r_dock - 1) + z 2)]
        have h3s : |Δθ + z 3| ^ 2 < (δ₀ / 4) ^ 2 := by nlinarith [abs_nonneg (Δθ + z 3)]
        nlinarith
      nlinarith [norm_nonneg (z' - WithLp.toLp 2 ![t_cl, 0, 0, 0])]
    have hz'_V : z' ∈ V_open := hδ₀_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨t_cl, ht_mem, rfl⟩, hdist_lt⟩)
    have hNot_M1_other : swM1Donor04DockChart Qv l_y r_dock θ₀ α_y α_end (1 / 8) w_end z ∉ Z_M1 ∪ Z_other := by
      rw [hFz_eq]; exact hz'_V.2
    -- Open-collar clearance via `swM1Donor04_negMeridianB_openCollar_clear`.
    let u_z : Euc 2 := (r_dock + z 2) • rotAngle2D (θ₀ + z 3) torusBaseE0
    let w_z : Euc 2 := WithLp.toLp 2 ![w_end * z 0 + (1 / 8 : ℝ) * Real.sin (Real.pi * z 0) + z 1,
      -(8 * α_y) * (1 - z 0) + -(8 * α_end) * z 0]
    have hu_n : ‖u_z‖ = r_dock + z 2 := by
      dsimp only [u_z]; rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_lt.mp hz.2.2.1).1]), norm_rotAngle2D]
      simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hu_lo : 1 / 2 ≤ ‖u_z‖ := by rw [hu_n]; linarith [(abs_lt.mp hz.2.2.1).1]
    have hu_lt : ‖u_z‖ < 1 := by rw [hu_n]; linarith [(abs_lt.mp hz.2.2.1).2]
    have hw_le : ‖w_z‖ ≤ 1 := by
      have hz0_abs : |z 0| ≤ 9 / 8 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have h0 : |w_z 0| ≤ 3 / 4 := by
        change |w_end * z 0 + (1 / 8 : ℝ) * Real.sin (Real.pi * z 0) + z 1| ≤ 3 / 4
        have h1 : |w_end * z 0| ≤ 9 / 32 := by rw [abs_mul, abs_of_nonneg hwe_nn]; nlinarith [abs_nonneg (z 0)]
        have h2 : |(1 / 8 : ℝ) * Real.sin (Real.pi * z 0)| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
        have := abs_add_le (w_end * z 0 + (1 / 8 : ℝ) * Real.sin (Real.pi * z 0)) (z 1)
        have := abs_add_le (w_end * z 0) ((1 / 8 : ℝ) * Real.sin (Real.pi * z 0))
        linarith [hz.2.1]
      have h1 : |w_z 1| ≤ 1 / 4 := by
        change |-(8 * α_y) * (1 - z 0) + -(8 * α_end) * z 0| ≤ 1 / 4
        rw [abs_le]; constructor <;> nlinarith [hz.1.1, hz.1.2]
      have hsq : ‖w_z‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (w_z 0), abs_nonneg (w_z 1)]
      nlinarith [norm_nonneg w_z]
    have hw1_neg : w_z 1 < 0 := by
      change -(8 * α_y) * (1 - z 0) + -(8 * α_end) * z 0 < 0
      have hδ_mul : 2 * α_y * δ ≤ α_end := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * α_y)).mp hδ_α |> fun h => by linarith
      have h1 : -(8 * α_y) * (1 - z 0) + -(8 * α_end) * z 0 = -(8 * α_end) - 8 * (α_y - α_end) * (1 - z 0) := by ring
      rw [h1]
      have h2 : -(8 * α_y) * δ ≤ 8 * (α_y - α_end) * (1 - z 0) := by nlinarith [hz.1.2]
      linarith
    obtain ⟨hNbB, hNZo, hNExt, hInCapB⟩ :=
      swM1Donor04_negMeridianB_openCollar_clear (outCaps := outCaps) hFull hClear hCar_sub k_y l_y hu_lo hu_lt hw_le hw1_neg
    refine ⟨hNbB, ?_, hNZo, ?_, hInCapB, fun w_idx hwne hm => hNot_M1_other (Or.inr (Set.mem_iUnion.mpr ⟨⟨w_idx, hwne⟩, hm⟩))⟩
    · rintro ⟨p_att, hp_att⟩
      let q_att := swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half hα) hρ0 hρ32 p_att
      have hcast : (j_y.cast (sep.hG_eq k_y)).cast (S1.stage1_basis_props k_y).1.symm = j_y := Fin.ext rfl
      have hAtt : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map p_att =
          (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map q_att := by
        change ((S1.T k_y).stage.toThickened.basisB j_y).map p_att = _
        rw [← hcast, (S1.stage1_basis_props k_y).2.2.2 (j_y.cast (sep.hG_eq k_y)) p_att, hB p_att,
          ((Qv.capSmooth l_y (extra05_capBIdx Qv l_y)).swarmParSubCap sgn
            (extra05E_abs_neg_eight_le_half hα) hρ0 hρ32).disc.agrees_boundary p_att]; rfl
      exact hNbB (Set.mem_iUnion.mpr ⟨l_y, q_att, hAtt.symm.trans hp_att⟩)
    · rintro (hExt | hM1)
      · exact hNExt hExt
      · exact hNot_M1_other (Or.inl hM1)

/-- **Unconditional Corollary A (Literal `GPT-V3B-39` Half-Offset `α' = α_y / 2`, `w_end = 1 / 8`)**:
Zero extra hypotheses! Docks any `SwAlphaBody_05`/`SwAlphaBody_06` B-partner chord directly onto
`swCaseAAltRealWallChart Qv l_y (arcsin(-4 α_y)) θ₀ e ![r_dock, 1 / 8, 0, 0]` (`w² + sin² θ < 1`). -/
theorem swM1Donor04_preTip_docking_to_halfOffset_uncond
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (hpar : S1.isParTorus k_y (j_y.cast (sep.hG_eq k_y)))
    (hy_eq : (Sel.partner p.1 p.2).1 = ⟨k_y, ⟨.inr j_y, hpar⟩⟩)
    (l_y : Qv.Q.S.κ) (sgn : Bool) {α_y ρ_y : ℝ}
    {hα : |α_y| ≤ 1 / 16} {hρ0 : 0 < ρ_y} {hρ32 : ρ_y ≤ 1 / 32} {hA hB}
    (hk : S1.kind k_y (j_y.cast (sep.hG_eq k_y)) = .parallelTorus l_y sgn α_y ρ_y hα hρ0 hρ32 hA hB)
    {d : Euc 2} {t_max : ℝ} {w_att : BoundaryS1}
    (hw_att : w_att.1 = (Sel.partner p.1 p.2).2.1 + t_max • d)
    (htip_clean : ∀ w_idx, w_idx ≠ ⟨k_y, ⟨.inr j_y, hpar⟩⟩ →
      (G.C ⟨k_y, ⟨.inr j_y, hpar⟩⟩).disc.core (boundaryS1ToD2 w_att) ∉ Set.range (G.C w_idx).disc.core) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k_y, ⟨.inr j_y, hpar⟩⟩
    let v₀ : ClosedD2 := (Sel.partner p.1 p.2).2
    ∃ (s_dock r_dock θ₀ δ : ℝ) (hu_dock : ‖v₀.1 + (s_dock * t_max) • d‖ < 1),
      0 < s_dock ∧ s_dock < 1 ∧
      max (1 / 2) (G.r_col y) < r_dock ∧ r_dock < 1 ∧
      r_dock = ‖v₀.1 + (s_dock * t_max) • d‖ ∧
      0 < δ ∧ δ ≤ 1 / 8 ∧
      let U_dock : Set Euc4 := {z : Euc4 | z 0 ∈ Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
      let F_dock : Euc4 → M := swM1Donor04DockChart Qv l_y r_dock θ₀ α_y (α_y / 2) (1 / 8) (1 / 8)
      IsOpen U_dock ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_dock U_dock ∧
      (∀ z ∈ U_dock, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_dock z) ∘ F_dock) z)) ∧
      Set.InjOn F_dock U_dock ∧
      F_dock (WithLp.toLp 2 ![0, 0, 0, 0]) =
        (G.C y).disc.core ⟨v₀.1 + (s_dock * t_max) • d, mem_closedBall_zero_iff.mpr hu_dock.le⟩ ∧
      (∀ e : ℝ, F_dock (WithLp.toLp 2 ![1, 0, 0, 0]) =
        swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * (α_y / 2)))) θ₀ e (WithLp.toLp 2 ![r_dock, 1 / 8, 0, 0])) ∧
      (∀ z ∈ U_dock,
        F_dock z ∉ v6StepDKbB Qv ∧
        F_dock z ∉ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map ∧
        F_dock z ∉ s2bZopen Qv S1 ∧
        F_dock z ∉ s2bZcore sep y ∧
        F_dock z ∈ Set.range (outCaps.toF3S2.clean.capB l_y).disc.framing ∧
        ∀ w_idx, w_idx ≠ y → F_dock z ∉ Set.range (G.C w_idx).disc.core) := by
  have hb := hClear.1 ⟨k_y, j_y.cast (sep.hG_eq k_y), hpar⟩
  obtain ⟨_, _, hα_eq, _⟩ := S1.parTorus_eq_of_kind k_y (j_y.cast (sep.hG_eq k_y)) hk hpar
  have hαpos : 0 < α_y := hα_eq ▸ hb.1
  exact swM1Donor04_preTip_docking_tube_param hFull hClear hCar_sub G Sel p k_y j_y hpar hy_eq l_y sgn hk
    hw_att htip_clean (by linarith) (by linarith) (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- **Unconditional Corollary B (Clean Offset `α_end ∈ (α_y / 4, 3 * α_y / 4)`, Literal `w_end = 0`)**:
Zero extra hypotheses! Avoids the finite Stage-1 B-offset set at `l_y` so the docking tube lands
directly at literal center `(ru, w) = (r_dock, 0)` of `swCaseAAltRealWallChart`! -/
theorem swM1Donor04_preTip_docking_to_cleanOffset_wZero_uncond
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (hpar : S1.isParTorus k_y (j_y.cast (sep.hG_eq k_y)))
    (hy_eq : (Sel.partner p.1 p.2).1 = ⟨k_y, ⟨.inr j_y, hpar⟩⟩)
    (l_y : Qv.Q.S.κ) (sgn : Bool) {α_y ρ_y : ℝ}
    {hα : |α_y| ≤ 1 / 16} {hρ0 : 0 < ρ_y} {hρ32 : ρ_y ≤ 1 / 32} {hA hB}
    (hk : S1.kind k_y (j_y.cast (sep.hG_eq k_y)) = .parallelTorus l_y sgn α_y ρ_y hα hρ0 hρ32 hA hB)
    {d : Euc 2} {t_max : ℝ} {w_att : BoundaryS1}
    (hw_att : w_att.1 = (Sel.partner p.1 p.2).2.1 + t_max • d)
    (htip_clean : ∀ w_idx, w_idx ≠ ⟨k_y, ⟨.inr j_y, hpar⟩⟩ →
      (G.C ⟨k_y, ⟨.inr j_y, hpar⟩⟩).disc.core (boundaryS1ToD2 w_att) ∉ Set.range (G.C w_idx).disc.core) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k_y, ⟨.inr j_y, hpar⟩⟩
    let v₀ : ClosedD2 := (Sel.partner p.1 p.2).2
    ∃ (α_end s_dock r_dock θ₀ δ : ℝ) (hu_dock : ‖v₀.1 + (s_dock * t_max) • d‖ < 1),
      α_y / 4 < α_end ∧ α_end < 3 * α_y / 4 ∧
      0 < s_dock ∧ s_dock < 1 ∧
      max (1 / 2) (G.r_col y) < r_dock ∧ r_dock < 1 ∧
      r_dock = ‖v₀.1 + (s_dock * t_max) • d‖ ∧
      0 < δ ∧ δ ≤ 1 / 8 ∧
      let U_dock : Set Euc4 := {z : Euc4 | z 0 ∈ Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
      let F_dock : Euc4 → M := swM1Donor04DockChart Qv l_y r_dock θ₀ α_y α_end (1 / 8) 0
      IsOpen U_dock ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_dock U_dock ∧
      (∀ z ∈ U_dock, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_dock z) ∘ F_dock) z)) ∧
      Set.InjOn F_dock U_dock ∧
      F_dock (WithLp.toLp 2 ![0, 0, 0, 0]) =
        (G.C y).disc.core ⟨v₀.1 + (s_dock * t_max) • d, mem_closedBall_zero_iff.mpr hu_dock.le⟩ ∧
      (∀ e : ℝ, F_dock (WithLp.toLp 2 ![1, 0, 0, 0]) =
        swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α_end))) θ₀ e (WithLp.toLp 2 ![r_dock, 0, 0, 0])) ∧
      (∀ z ∈ U_dock,
        F_dock z ∉ v6StepDKbB Qv ∧
        F_dock z ∉ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map ∧
        F_dock z ∉ s2bZopen Qv S1 ∧
        F_dock z ∉ s2bZcore sep y ∧
        F_dock z ∈ Set.range (outCaps.toF3S2.clean.capB l_y).disc.framing ∧
        ∀ w_idx, w_idx ≠ y → F_dock z ∉ Set.range (G.C w_idx).disc.core) := by
  have hb := hClear.1 ⟨k_y, j_y.cast (sep.hG_eq k_y), hpar⟩
  obtain ⟨_, _, hα_eq, _⟩ := S1.parTorus_eq_of_kind k_y (j_y.cast (sep.hG_eq k_y)) hk hpar
  have hαpos : 0 < α_y := hα_eq ▸ hb.1
  have hα200 : α_y ≤ 1 / 200 := hα_eq ▸ hb.2.1
  let K_chart : Set M := (Qv.Q.cornerChart l_y).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hK_cpt : IsCompact K_chart := (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
    ((Qv.Q.cornerChart l_y).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l_y).scale_four.le)
  let S_hit : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    {w_idx | (Set.range (G.C w_idx).disc.framing ∩ K_chart).Nonempty}
  have hShit_fin : S_hit.Finite := G.lf.finite_nonempty_inter_compact hK_cpt
  let f_α : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ := fun w_idx =>
    match w_idx with
    | ⟨k, ⟨.inr j, hpar'⟩⟩ => S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar'
    | ⟨_, ⟨.inl _, _⟩⟩ => 0
  have hForb_fin : (f_α '' S_hit).Finite := hShit_fin.image f_α
  obtain ⟨α_end, ⟨hα_lo, hα_hi⟩, hα_notForb⟩ :=
    ((Set.Ioo_infinite (show α_y / 4 < 3 * α_y / 4 by linarith)).sdiff hForb_fin).nonempty
  have hEnd_clean : ∀ w_idx, w_idx ≠ ⟨k_y, ⟨.inr j_y, hpar⟩⟩ →
      (Qv.Q.cornerChart l_y).chart.scaledEmbed
        (swarmMeridianBExt (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv w_att.1,
          WithLp.toLp 2 ![0, -(8 * α_end)]))) ∉ Set.range (G.C w_idx).disc.core := by
    intro w_idx _ hmem
    have hu1 : ‖swarmPuncDiskDiffeo2D.toEquiv w_att.1‖ = 1 := by
      rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp w_att.2
    have hw_le : ‖(WithLp.toLp 2 ![(0 : ℝ), -(8 * α_end)] : Euc 2)‖ ≤ 1 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -(8 * α_end)] : Euc 2)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_add, sq_abs]; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(8 * α_end)] : Euc 2)]
    obtain ⟨_, _, hChar⟩ := swM1Donor04_negMeridianB_wall_clear_M1_and_caps (sep := sep) hFull G l_y
      hu1 hw_le (by change -(1 / 2 : ℝ) ≤ -(8 * α_end); linarith) (by change -(8 * α_end) < 0; linarith)
    obtain ⟨k, j, hpar', rfl, _, _, hw1⟩ := hChar w_idx hmem
    have hα_eq' : α_end = f_α ⟨k, .inr j, hpar'⟩ := by
      dsimp only [f_α]; change -(8 * α_end) = -(8 * S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar') at hw1; linarith
    have hmem_K : (Qv.Q.cornerChart l_y).chart.scaledEmbed
        (swarmMeridianBExt (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv w_att.1,
          WithLp.toLp 2 ![0, -(8 * α_end)]))) ∈ K_chart :=
      ⟨_, childALead09_swarmMeridianBExt_mem_closedBall4 (by
        simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; norm_num), rfl⟩
    exact hα_notForb ⟨⟨k, .inr j, hpar'⟩, ⟨_, (G.C _).disc.range_core_subset hmem, hmem_K⟩, hα_eq'.symm⟩
  obtain ⟨s_dock, r_dock, θ₀, δ, hu_dock, hrest⟩ :=
    swM1Donor04_preTip_docking_tube_param hFull hClear hCar_sub G Sel p k_y j_y hpar hy_eq l_y sgn hk
      hw_att htip_clean (by linarith) (by linarith) le_rfl (by norm_num) (Or.inr hEnd_clean)
  exact ⟨α_end, s_dock, r_dock, θ₀, δ, hu_dock, hα_lo, hα_hi, hrest⟩

end PreTipDockingTube

#print axioms swM1Donor04_dockChart_regular_and_injOn
#print axioms swM1Donor04_preTip_docking_tube_param
#print axioms swM1Donor04_preTip_docking_to_halfOffset_uncond
#print axioms swM1Donor04_preTip_docking_to_cleanOffset_wZero_uncond

end Poincare4DModern.Core
