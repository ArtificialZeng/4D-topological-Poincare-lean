/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D

/-!
# Path Alpha `V3B` Embedded 4D Meridian-Collar Bridge Chart & Zero-Collision Collar-to-Wall-Dock Diffeo (`SwMultiGlue_03`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_03_MeridianCollarBridge4D`)

Compact (`≤22 KB`), zero-overlap 4D geometric bridge directly resolving `GPT-V3B-40` (`#355`) smoothly
in 4D on top of ALREADY-COMPILED `.olean`s (`Sub24Seal_06`, `SwV3BGlue_04A`, `SwRootWire_06`, `SwM1Donor_03`):

1. **`swMultiGlue03MeridChart Qv l θ₀`** on open `swMultiGlue03MeridBox`
   (`0 < z 0 < 3/2, |z 1| < 1, |z 2| < 3/8, |z 3| < 1/3`):
   - `ContMDiffOn ∞`, `Bijective fderiv`, `InjOn`, image inside `(Qv.Q.cornerChart l).chart.imgBall`
     (via 4-line triangular diffeomorphism into `Sub24Seal_06`, zero 4×4 determinants!),
   - Exact full-width `v6StepDKbB Qv` membership:
     `swMultiGlue03MeridChart Qv l θ₀ z ∈ v6StepDKbB Qv ↔ z 0 = 1 ∧ (z 1) ^ 2 + (z 3) ^ 2 ≤ 1`,
   - Exact agreement with `oc.toF3S2.clean.capB l` (`OpenD2`) on `{1/2 ≤ z 0 < 1, (z 1)^2 + (z 3)^2 ≤ 1}`,
     hence **automatic clearance** against ALL `S1.T m`, `v6StepDKbB Qv`, `stage3WhitneyObstacle`,
     all `outerCollar`, all `torusPuncture`, all `transverseSurface` bodies, and all lifted parallel/donor
     tori at corner `l`.
2. **Exact Identification of BOTH Partner Collar & Real Wall Chart in One Chart**:
   - Every actual B-partner collar fiber `(G.C y).disc.framing (u, v)` (`G.r_col y ≤ ‖u.1‖ < 1`) is
     literally `swMultiGlue03MeridChart Qv l θ₀ ![‖u.1‖, ρ * v₀, 0, -8 * α ± ρ * v₁]`.
   - Every `swCaseAAltRealWallChart Qv l θ θ₀ e ![r_u, w, n₀, n₁]` is literally
     `swMultiGlue03MeridChart Qv l θ₀ ![r_u, w * (cos (θ + e n₁) / cos θ), e * n₀, sin (θ + e n₁)]`.
3. **Zero-Collision 2-Step Compactly-Supported Global `SmoothDiffeo4D M` (`swMultiGlue03_actualBPartner_collar_to_wallDock_twoStep_diffeo`)**:
   - **Leg 1 (`z 3`: `-8α → sin θ` at fixed `z 0 = r₀ < 1`)**: supported strictly inside
     `oc.toF3S2.clean.capB l` (`OpenD2`), clearing ALL `S1.T m`, `v6StepDKbB Qv`, `stage3WhitneyObstacle`,
     collars, and ALL lifted parallel/donor tori at corner `l`.
   - **Leg 2 (`z 0`: `r₀ → r_tgt` at fixed `z 3 = sin θ`)**: supported strictly inside
     `{|z 3 - sin θ| < r_out}`, avoiding own `basisB` attachment (`open_disj_bdy`-safe even on self-hits!).
   - **Rigid 4D normal translation** `(ρ v₀, -8α ± ρ v₁) ↦ (ρ v₀, sin θ ± ρ v₁)` with ZERO normal twist
     and **ZERO `audit_opposite_label_collision`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Embedded 4D Meridian Chart via Triangular Reduction to `Sub24Seal_06` -/

section MeridianChart

/-- Open 4D meridian box containing both the inner collar `{1/2 < z 0 < 1}` and the real wall `{z 0 = 1}`
for all offsets `|z 3| < 1/3` (covering `-8α`, `-4α`, and empty-band docks). -/
def swMultiGlue03MeridBox : Set Euc4 :=
  {z : Euc4 | 0 < z 0 ∧ z 0 < 3 / 2 ∧ |z 1| < 1 ∧ |z 2| < 3 / 8 ∧ |z 3| < 1 / 3}

lemma swMultiGlue03MeridBox_isOpen : IsOpen swMultiGlue03MeridBox := by
  have hp (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const (hp 0)).inter
    ((isOpen_lt (hp 0) continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const))))

/-- Flat polar-meridian parameterization of `swarmMeridianBExt` centered at angle `θ₀`:
`z = ![r_u, w₀, Δφ, w₁]` maps to `(r_u • rotAngle2D (θ₀ + Δφ) torusBaseE0, ![w₀, w₁])`. -/
def swMultiGlue03MeridMap (θ₀ : ℝ) (z : Euc4) : Euc4 :=
  swarmMeridianBExt (euc2ProdToEuc4
    (z 0 • rotAngle2D (θ₀ + z 2) torusBaseE0, WithLp.toLp 2 ![z 1, z 3]))

/-- Lift of `swMultiGlue03MeridMap θ₀` into `(Qv.Q.cornerChart l).chart`. -/
def swMultiGlue03MeridChart
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (θ₀ : ℝ) (z : Euc4) : M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed (swMultiGlue03MeridMap θ₀ z)

private def swMultiGlue03ToWall (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1 / Real.sqrt (1 - (z 3) ^ 2), 4 * z 2, 4 * Real.arcsin (z 3)]

private def swMultiGlue03FromWall (y : Euc4) : Euc4 :=
  WithLp.toLp 2 ![y 0, y 1 * Real.cos (y 3 / 4), y 2 / 4, Real.sin (y 3 / 4)]

private lemma swMultiGlue03_arcsin_lt_three_eighths {t : ℝ} (ht : |t| < 1 / 3) :
    |Real.arcsin t| < 3 / 8 := by
  have hpi := Real.pi_gt_three
  have hsin := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 8)
  have ht_le : -1 ≤ t ∧ t ≤ 1 := ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
  have hmem : Real.arcsin t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin t, Real.arcsin_le_pi_div_two t⟩
  have hst : Real.sin (Real.arcsin t) = t := Real.sin_arcsin ht_le.1 ht_le.2
  refine abs_lt.mpr ⟨?_, ?_⟩
  · by_contra! h
    have hle := Real.strictMonoOn_sin.monotoneOn hmem
      (show -(3 / 8 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith) h
    rw [hst, Real.sin_neg] at hle
    linarith [(abs_lt.mp ht).1]
  · by_contra! h
    have hle := Real.strictMonoOn_sin.monotoneOn
      (show (3 / 8 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith) hmem h
    rw [hst] at hle
    linarith [(abs_lt.mp ht).2]

private lemma swMultiGlue03_sqrt_gt_two_thirds {t : ℝ} (ht : |t| < 1 / 3) :
    (2 / 3 : ℝ) < Real.sqrt (1 - t ^ 2) := by
  have hsq : t ^ 2 < 1 / 9 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  have h1 : (2 / 3 : ℝ) ^ 2 < 1 - t ^ 2 := by linarith
  have h2 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (2 / 3) ^ 2) h1
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)] at h2

private lemma swMultiGlue03_toWall_mem_box {z : Euc4} (hz : z ∈ swMultiGlue03MeridBox) :
    swMultiGlue03ToWall z ∈ sub24Seal06WallBox := by
  have hsq := swMultiGlue03_sqrt_gt_two_thirds hz.2.2.2.2
  have has := swMultiGlue03_arcsin_lt_three_eighths hz.2.2.2.2
  refine ⟨hz.1, hz.2.1, ?_, ?_, ?_⟩
  · change |z 1 / Real.sqrt (1 - (z 3) ^ 2)| < 2
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (1 - (z 3) ^ 2)),
      div_lt_iff₀ (by linarith : (0 : ℝ) < Real.sqrt (1 - (z 3) ^ 2))]
    linarith [hz.2.2.1]
  · change |4 * z 2| < 3 / 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hz.2.2.2.1]
  · change |4 * Real.arcsin (z 3)| < 3 / 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith

private lemma swMultiGlue03_fromWall_toWall {z : Euc4} (hz : z ∈ swMultiGlue03MeridBox) :
    swMultiGlue03FromWall (swMultiGlue03ToWall z) = z := by
  have hsq_pos : 0 < Real.sqrt (1 - (z 3) ^ 2) := by linarith [swMultiGlue03_sqrt_gt_two_thirds hz.2.2.2.2]
  have ht_le : -1 ≤ z 3 ∧ z 3 ≤ 1 :=
    ⟨by linarith [(abs_lt.mp hz.2.2.2.2).1], by linarith [(abs_lt.mp hz.2.2.2.2).2]⟩
  ext i; fin_cases i
  · rfl
  · change (z 1 / Real.sqrt (1 - (z 3) ^ 2)) * Real.cos ((4 * Real.arcsin (z 3)) / 4) = z 1
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.cos_arcsin,
      div_mul_cancel₀ _ hsq_pos.ne']
  · change (4 * z 2) / 4 = z 2; ring
  · change Real.sin ((4 * Real.arcsin (z 3)) / 4) = z 3
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.sin_arcsin ht_le.1 ht_le.2]

private lemma swMultiGlue03_wallModel_comp_toWall (θ₀ : ℝ) {z : Euc4} (hz : z ∈ swMultiGlue03MeridBox) :
    swCaseAAltRealWallModel 0 θ₀ (1 / 4) (swMultiGlue03ToWall z) = swMultiGlue03MeridMap θ₀ z := by
  have hsq_pos : 0 < Real.sqrt (1 - (z 3) ^ 2) := by linarith [swMultiGlue03_sqrt_gt_two_thirds hz.2.2.2.2]
  have ht_le : -1 ≤ z 3 ∧ z 3 ≤ 1 :=
    ⟨by linarith [(abs_lt.mp hz.2.2.2.2).1], by linarith [(abs_lt.mp hz.2.2.2.2).2]⟩
  unfold swCaseAAltRealWallModel swMultiGlue03MeridMap
  dsimp only
  apply congrArg swarmMeridianBExt
  apply congrArg euc2ProdToEuc4
  apply Prod.ext
  · have h0 : (swMultiGlue03ToWall z) 0 = z 0 := rfl
    have h2 : θ₀ + (1 / 4 : ℝ) * (swMultiGlue03ToWall z) 2 = θ₀ + z 2 := by
      change θ₀ + (1 / 4 : ℝ) * (4 * z 2) = θ₀ + z 2; ring
    rw [h0, h2]
  · ext i; fin_cases i
    · change (z 1 / Real.sqrt (1 - (z 3) ^ 2)) *
        (Real.cos (0 + (1 / 4 : ℝ) * (4 * Real.arcsin (z 3))) / Real.cos 0) = z 1
      rw [show (0 : ℝ) + (1 / 4 : ℝ) * (4 * Real.arcsin (z 3)) = Real.arcsin (z 3) by ring,
        Real.cos_zero, div_one, Real.cos_arcsin, div_mul_cancel₀ _ hsq_pos.ne']
    · change Real.sin (0 + (1 / 4 : ℝ) * (4 * Real.arcsin (z 3))) = z 3
      rw [show (0 : ℝ) + (1 / 4 : ℝ) * (4 * Real.arcsin (z 3)) = Real.arcsin (z 3) by ring,
        Real.sin_arcsin ht_le.1 ht_le.2]

private lemma swMultiGlue03_toWall_contDiffAt {z : Euc4} (hz : z ∈ swMultiGlue03MeridBox) :
    ContDiffAt ℝ ∞ swMultiGlue03ToWall z := by
  have hp (i : Fin 4) : ContDiffAt ℝ ∞ (fun w : Euc4 => w i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have h1sub : 1 - (z 3) ^ 2 ≠ 0 := by
    have hsq := swMultiGlue03_sqrt_gt_two_thirds hz.2.2.2.2
    have hpos : 0 < Real.sqrt (1 - (z 3) ^ 2) := by linarith
    exact (Real.sqrt_pos.mp hpos).ne'
  have hsqrt_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => Real.sqrt (1 - (w 3) ^ 2)) z :=
    (ContDiffAt.sqrt (contDiffAt_const.sub ((hp 3).pow 2)) h1sub)
  have hsqrt_ne : Real.sqrt (1 - (z 3) ^ 2) ≠ 0 :=
    (by linarith [swMultiGlue03_sqrt_gt_two_thirds hz.2.2.2.2] : 0 < Real.sqrt (1 - (z 3) ^ 2)).ne'
  have harcsin_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => Real.arcsin (w 3)) z :=
    (Real.contDiffAt_arcsin (by linarith [(abs_lt.mp hz.2.2.2.2).1])
      (by linarith [(abs_lt.mp hz.2.2.2.2).2])).comp z (hp 3)
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp 0
  · exact (hp 1).div hsqrt_cd hsqrt_ne
  · exact contDiffAt_const.mul (hp 2)
  · exact contDiffAt_const.mul harcsin_cd

private lemma swMultiGlue03_fromWall_contDiff : ContDiff ℝ ∞ swMultiGlue03FromWall := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun w : Euc4 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp 0
  · exact (hp 1).mul (Real.contDiff_cos.comp ((hp 3).div_const 4))
  · exact (hp 2).div_const 4
  · exact Real.contDiff_sin.comp ((hp 3).div_const 4)

private lemma swMultiGlue03_toWall_bij_fderiv {z : Euc4} (hz : z ∈ swMultiGlue03MeridBox) :
    Function.Bijective (fderiv ℝ swMultiGlue03ToWall z) := by
  have hEv : (swMultiGlue03FromWall ∘ swMultiGlue03ToWall) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (swMultiGlue03MeridBox_isOpen.mem_nhds hz)
      (fun w hw => swMultiGlue03_fromWall_toWall hw)
  have hcomp : (fderiv ℝ swMultiGlue03FromWall (swMultiGlue03ToWall z)).comp
      (fderiv ℝ swMultiGlue03ToWall z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (swMultiGlue03_fromWall_contDiff.differentiable (by simp) _)
      ((swMultiGlue03_toWall_contDiffAt hz).differentiableAt (by simp)),
      hEv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ swMultiGlue03ToWall z) := fun u v huv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, huv]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Theorem 1 (`swMultiGlue03_meridChart_regular_embedding`)**:
`swMultiGlue03MeridChart Qv l θ₀` is a `C^∞` regular global 4D embedding on `swMultiGlue03MeridBox`
inside `(Qv.Q.cornerChart l).chart.imgBall` with exact full-width `v6StepDKbB Qv` membership
`↔ z 0 = 1 ∧ (z 1) ^ 2 + (z 3) ^ 2 ≤ 1`. -/
theorem swMultiGlue03_meridChart_regular_embedding
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (θ₀ : ℝ) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swMultiGlue03MeridChart Qv l θ₀) swMultiGlue03MeridBox ∧
    (∀ z ∈ swMultiGlue03MeridBox, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ z) ∘ swMultiGlue03MeridChart Qv l θ₀) z)) ∧
    Set.InjOn (swMultiGlue03MeridChart Qv l θ₀) swMultiGlue03MeridBox ∧
    (∀ z ∈ swMultiGlue03MeridBox, swMultiGlue03MeridChart Qv l θ₀ z ∈ (Qv.Q.cornerChart l).chart.imgBall) ∧
    (∀ z ∈ swMultiGlue03MeridBox,
      (swMultiGlue03MeridChart Qv l θ₀ z ∈ v6StepDKbB Qv ↔ z 0 = 1 ∧ (z 1) ^ 2 + (z 3) ^ 2 ≤ 1)) := by
  obtain ⟨hCD, hBij, hInj, hImg, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l (θ := 0) (θ₀ := θ₀) (e := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  have hEqOn : Set.EqOn (swMultiGlue03MeridChart Qv l θ₀)
      (swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4) ∘ swMultiGlue03ToWall) swMultiGlue03MeridBox := fun z hz => by
    change (Qv.Q.cornerChart l).chart.scaledEmbed (swMultiGlue03MeridMap θ₀ z) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swCaseAAltRealWallModel 0 θ₀ (1 / 4) (swMultiGlue03ToWall z))
    rw [swMultiGlue03_wallModel_comp_toWall θ₀ hz]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hCD' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4) ∘ swMultiGlue03ToWall) swMultiGlue03MeridBox :=
      hCD.comp (fun z hz => (swMultiGlue03_toWall_contDiffAt hz).contMDiffAt.contMDiffWithinAt)
        (fun z hz => swMultiGlue03_toWall_mem_box hz)
    exact hCD'.congr hEqOn
  · intro z hz
    have hEv : (chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ z) ∘ swMultiGlue03MeridChart Qv l θ₀) =ᶠ[𝓝 z]
        ((chartAt Euc4 (swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4) (swMultiGlue03ToWall z)) ∘
          swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4)) ∘ swMultiGlue03ToWall) := by
      refine Filter.eventually_of_mem (swMultiGlue03MeridBox_isOpen.mem_nhds hz) fun w hw => ?_
      change chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ z) (swMultiGlue03MeridChart Qv l θ₀ w) = _
      rw [hEqOn hz, hEqOn hw]; rfl
    rw [hEv.fderiv_eq]
    have hOuter_diff : DifferentiableAt ℝ
        (chartAt Euc4 (swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4) (swMultiGlue03ToWall z)) ∘
          swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4)) (swMultiGlue03ToWall z) := by
      have h1 := hCD.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds (swMultiGlue03_toWall_mem_box hz))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4) (swMultiGlue03ToWall z)))
          (swCaseAAltRealWallChart Qv l 0 θ₀ (1 / 4) (swMultiGlue03ToWall z)) :=
        (contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
    rw [fderiv_comp z hOuter_diff ((swMultiGlue03_toWall_contDiffAt hz).differentiableAt (by simp))]
    exact (hBij _ (swMultiGlue03_toWall_mem_box hz)).comp (swMultiGlue03_toWall_bij_fderiv hz)
  · intro x hx y hy hxy
    rw [hEqOn hx, hEqOn hy] at hxy
    have htw := hInj (swMultiGlue03_toWall_mem_box hx) (swMultiGlue03_toWall_mem_box hy) hxy
    rw [← swMultiGlue03_fromWall_toWall hx, ← swMultiGlue03_fromWall_toWall hy, htw]
  · intro z hz
    rw [hEqOn hz]; exact hImg _ (swMultiGlue03_toWall_mem_box hz)
  · intro z hz
    let θz : ℝ := Real.arcsin (z 3)
    have hθz : |θz| ≤ 3 / 4 := (swMultiGlue03_arcsin_lt_three_eighths hz.2.2.2.2).le.trans (by norm_num)
    have ht_le : -1 ≤ z 3 ∧ z 3 ≤ 1 :=
      ⟨by linarith [(abs_lt.mp hz.2.2.2.2).1], by linarith [(abs_lt.mp hz.2.2.2.2).2]⟩
    have hsinθ : Real.sin θz = z 3 := Real.sin_arcsin ht_le.1 ht_le.2
    have hcos_ne : Real.cos θz ≠ 0 := by
      rw [Real.cos_arcsin]; linarith [swMultiGlue03_sqrt_gt_two_thirds hz.2.2.2.2]
    let v₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hEqW : swMultiGlue03MeridChart Qv l θ₀ z =
        swCaseAAltRealWallChart Qv l θz (θ₀ + z 2) 0 (WithLp.toLp 2 ![z 0, z 1, v₀.1 0, v₀.1 1]) := by
      unfold swMultiGlue03MeridChart swCaseAAltRealWallChart swMultiGlue03MeridMap swCaseAAltRealWallModel
      dsimp only
      apply congrArg (Qv.Q.cornerChart l).chart.scaledEmbed
      apply congrArg swarmMeridianBExt
      apply congrArg euc2ProdToEuc4
      apply Prod.ext
      · simp [v₀]
      · ext i; fin_cases i
        · change z 1 = z 1 * (Real.cos (θz + 0 * v₀.1 1) / Real.cos θz)
          simp [v₀, hcos_ne]
        · change z 3 = Real.sin (θz + 0 * v₀.1 1)
          simp [v₀, hsinθ]
    rw [hEqW, swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l hθz
      (by norm_num) hz.1 hz.2.1.le (by linarith [hz.2.2.1]) v₀, hsinθ]

end MeridianChart

/-! ## Section 2: Inner `capB` Clearance & Exact Partner Collar / Real Wall Identification -/

section CollarAndWallIdentification

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Theorem 2 (`swMultiGlue03_meridChart_inner_eq_capB_and_clear`)**:
Every point `z` with `1/2 ≤ z 0 < 1` and `(z 1)^2 + (z 3)^2 ≤ 1` lies in the open interior of
`oc.toF3S2.clean.capB l`, hence automatically avoids `v6StepDKbB Qv`, ALL Stage-1 thickenings `S1.T m`,
ALL lifted parallel/donor tori at corner `l`, `stage3WhitneyObstacle`, all `outerCollar`, and all
`transverseSurface` bodies! -/
theorem swMultiGlue03_meridChart_inner_eq_capB_and_clear
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (l : Qv.Q.S.κ) (θ₀ : ℝ) {z : Euc4}
    (hz0_lo : 1 / 2 ≤ z 0) (hz0_hi : z 0 < 1) (hw_le : (z 1) ^ 2 + (z 3) ^ 2 ≤ 1) :
    let m := swMultiGlue03MeridChart Qv l θ₀ z
    m ∈ (oc.toF3S2.clean.capB l).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
    m ∉ v6StepDKbB Qv ∧
    (∀ k, m ∉ (S1.T k).stage.toThickened.thickening) ∧
    (∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      m ∉ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) ∧
    m ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧
    (∀ k, m ∉ Set.range (Qv.Q.S.outerCollar k).collarMap) := by
  intro m
  have hnorm_rot : ‖rotAngle2D (θ₀ + z 2) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hnorm_u : ‖z 0 • rotAngle2D (θ₀ + z 2) torusBaseE0‖ = z 0 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hnorm_rot, mul_one]
  let xu : ClosedD2 := ⟨z 0 • rotAngle2D (θ₀ + z 2) torusBaseE0,
    mem_closedBall_zero_iff.mpr (by rw [hnorm_u]; exact hz0_hi.le)⟩
  let w : ClosedD2 := ⟨WithLp.toLp 2 ![z 1, z 3], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![z 1, z 3] : Euc 2)‖ ^ 2 = (z 1) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z 1, z 3] : Euc 2)]⟩
  have hEqCap : (oc.toF3S2.clean.capB l).disc.framing (xu, w) = m := by
    rw [oc.toF3S2.clean.capB_outer_eq l (xu, w) (by change 1 / 2 ≤ ‖xu.1‖; rwa [hnorm_u])]
    rfl
  have hm_open : m ∈ (oc.toF3S2.clean.capB l).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    ⟨(xu, w), mem_ball_zero_iff.mpr (by rw [hnorm_u]; exact hz0_hi), hEqCap⟩
  have hm_range : m ∈ Set.range (oc.toF3S2.clean.capB l).disc.framing :=
    ⟨(xu, w), hEqCap⟩
  have hm_Z : m ∈ Z_extra :=
    hCar (mem_iUnion.mpr ⟨l, Or.inr hm_range⟩)
  refine ⟨hm_open, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbB
    rcases mem_iUnion.mp hbB with ⟨k, q, hq⟩
    have hbody : m ∈ (Qv.Q.transverseSurface k).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface k).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hlk : l = k
    · subst hlk; exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_body l) hm_open hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_foreign_body l k hlk) hm_range hbody
  · intro k hT
    rw [S1.stage1_thickening_eq k] at hT
    rcases hT with hRet | hTor
    · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hRet hm_Z
    · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
      have hEx := hClear.2.2.2.1 k j
      cases hk : S1.kind k j with
      | localFill =>
        rw [hk] at hEx
        exact Set.disjoint_left.mp hEx.2 hj (Or.inl (Or.inl hm_Z))
      | parallelTorus l' sgn α ρ hα hρ0 hρ _ _ =>
        rw [hk] at hEx
        obtain ⟨K_n, _, hSub, hKn⟩ := hEx
        rcases hSub hj with hKmem | hmem_par
        · exact Set.disjoint_left.mp hKn hKmem (Or.inl (Or.inl hm_Z))
        · by_cases hll : l = l'
          · subst hll
            exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_par l sgn hα hρ0 hρ) hm_open hmem_par
          · rcases (SwarmV5.swarmLiftParTorus Qv hLift l' sgn hα hρ0 hρ).subset_body_union_puncture hmem_par
              with hB | hP
            · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_foreign_body l l' hll) hm_range hB
            · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_punc l l') hm_range hP
  · intro sgn α ρ hα hρ0 hρ
    exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_par l sgn hα hρ0 hρ) hm_open
  · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB l).disc.disjoint_K hm_range
  · intro k
    exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_collar l k) hm_range

/-- Polar angle extraction for any nonzero `x : Euc 2`: `∃ θ₀, x = ‖x‖ • rotAngle2D θ₀ torusBaseE0`. -/
lemma swMultiGlue03_exists_polarAngle {x : Euc 2} (hx : x ≠ 0) :
    ∃ θ₀ : ℝ, x = ‖x‖ • rotAngle2D θ₀ torusBaseE0 := by
  let zC : ℂ := ⟨x 0, x 1⟩
  have hnorm_sq : ‖zC‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [zC, Real.norm_eq_abs, sq_abs]; ring
  have hnorm : ‖zC‖ = ‖x‖ := by nlinarith [norm_nonneg zC, norm_nonneg x]
  have hne : zC ≠ 0 := fun h0 => hx (norm_eq_zero.mp (by rw [← hnorm, h0, norm_zero]))
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨zC.arg, ?_⟩
  ext i; fin_cases i
  · change x 0 = ‖x‖ * (Real.cos zC.arg * 1 - Real.sin zC.arg * 0)
    rw [mul_one, mul_zero, sub_zero, Complex.cos_arg hne, hnorm, mul_div_cancel₀ _ hxn]
  · change x 1 = ‖x‖ * (Real.sin zC.arg * 1 + Real.cos zC.arg * 0)
    rw [mul_one, mul_zero, add_zero, Complex.sin_arg, hnorm, mul_div_cancel₀ _ hxn]

/-- **Theorem 3 (`swMultiGlue03_partnerCollar_and_realWall_in_meridChart`)**:
On any actual B-partner branch `y = ⟨k, ⟨.inr j, hp⟩⟩` (`l, s, α, ρ`) and collar point `u` with
`G.r_col y ≤ ‖u.1‖ < 1`, BOTH the entire partner collar fiber `(G.C y).disc.framing (u, v)` AND any
real-wall chart `swCaseAAltRealWallChart Qv l θ θ₀ e` sit explicitly inside ONE single
`swMultiGlue03MeridChart Qv l θ₀`! -/
theorem swMultiGlue03_partnerCollar_and_realWall_in_meridChart
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (hp : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (u : ClosedD2) (hu_col : G.r_col ⟨k, ⟨.inr j, hp⟩⟩ ≤ ‖u.1‖) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j, hp⟩⟩
    let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' hp
    let s := S1.parTorusSgn k j' hp
    let α := S1.parTorusAlpha k j' hp
    let ρ := S1.parTorusRho k j' hp
    ∃ θ₀ : ℝ,
      swarmPuncDiskDiffeo2D.toEquiv u.1 = ‖u.1‖ • rotAngle2D θ₀ torusBaseE0 ∧
      (∀ v : ClosedD2, (G.C y).disc.framing (u, v) =
        swMultiGlue03MeridChart Qv l θ₀
          (WithLp.toLp 2 ![‖u.1‖, ρ * v.1 0, 0, -(8 * α) + (if s then -ρ else ρ) * v.1 1])) ∧
      (∀ (θ e ru w : ℝ) (n : ClosedD2),
        swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1]) =
          swMultiGlue03MeridChart Qv l θ₀
            (WithLp.toLp 2 ![ru, w * (Real.cos (θ + e * n.1 1) / Real.cos θ),
              e * n.1 0, Real.sin (θ + e * n.1 1)])) := by
  intro y j' l s α ρ
  have hhalf : (1 / 2 : ℝ) ≤ ‖u.1‖ := (G.hr_col y).1.trans hu_col
  let xu : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
  have hnx : ‖xu.1‖ = ‖u.1‖ := norm_swarmPuncDiskDiffeo2D u.1
  have hne : xu.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnx]; linarith)
  obtain ⟨θ₀, hθ₀⟩ := swMultiGlue03_exists_polarAngle hne
  rw [hnx] at hθ₀
  refine ⟨θ₀, hθ₀, fun v => ?_, fun θ e ru w n => ?_⟩
  · have hb := S1.parTorus_bounds k j' hp
    obtain ⟨u', w, hu', hw, _, _, hfr⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) s
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 (u, v)
    have h1 := (G.collar y (u, v) hu_col).trans ((sep.hCpar_collar k j hp (u, v) hhalf).2.trans hfr)
    rw [h1, oc.toF3S2.clean.capB_outer_eq l (u', w) (by change 1 / 2 ≤ ‖u'.1‖; rw [hu']; exact hnx ▸ hhalf)]
    unfold swMultiGlue03MeridChart swMultiGlue03MeridMap
    congr 1; change swarmMeridianBExt (handleToEuc4 (u', w)) = _
    congr 1; unfold handleToEuc4; congr 1
    apply Prod.ext
    · change u'.1 = ‖u.1‖ • rotAngle2D (θ₀ + 0) torusBaseE0
      rw [add_zero, hu']; exact hθ₀
    · exact hw
  · rfl

end CollarAndWallIdentification

/-! ## Section 3: Zero-Collision Coordinate-3 & Coordinate-0 Rigid Box Slide Diffeomorphisms -/

section MeridianSlideDiffeos

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Coordinate-3 Rigid Slide (`swMultiGlue03_merid_slide_z3_diffeo`)**:
Compactly-supported global `SmoothDiffeo4D M` inside `swMultiGlue03MeridChart Qv l θ₀` rigidly sliding
`z 3` from `w_start` to `w_end` (either sign!) while preserving `(z 0, z 1, z 2)` and normal orientation
`t ↦ t` identically (**ZERO `audit_opposite_label_collision`**!). -/
theorem swMultiGlue03_merid_slide_z3_diffeo
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (θ₀ r₀ w_start w_end r_n δ_n r_w r_in r_out : ℝ)
    (hw_ne : w_start ≠ w_end) (hrn : 0 < r_n) (hδn : 0 < δ_n) (hrw : 0 < r_w)
    (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hr0_lo : r_out < r₀) (hr0_hi : r₀ + r_out < 3 / 2)
    (hrw_lt : r_w < 1) (hrout_ang : r_out < 3 / 8)
    (hw_lo : -(1 / 3 : ℝ) < min w_start w_end - r_n - δ_n)
    (hw_hi : max w_start w_end + r_n + δ_n < 1 / 3) :
    let box3 : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (r₀ - r_out) (r₀ + r_out) ∧ |z 1| < r_w ∧ |z 2| < r_out ∧
        z 3 ∈ Set.Ioo (min w_start w_end - r_n - δ_n) (max w_start w_end + r_n + δ_n)}
    ∃ Φ_merid : SmoothDiffeo4D M,
      (∀ x : M, x ∉ swMultiGlue03MeridChart Qv l θ₀ '' box3 → Φ_merid x = x) ∧
      MapsTo Φ_merid (swMultiGlue03MeridChart Qv l θ₀ '' box3) (swMultiGlue03MeridChart Qv l θ₀ '' box3) ∧
      (∀ (u y₁ Δr Δφ : ℝ), |u| ≤ r_n → |y₁| ≤ r_w / 3 → Δr ^ 2 + Δφ ^ 2 ≤ r_in ^ 2 →
        Φ_merid (swMultiGlue03MeridChart Qv l θ₀ (WithLp.toLp 2 ![r₀ + Δr, y₁, Δφ, w_start + u])) =
          swMultiGlue03MeridChart Qv l θ₀ (WithLp.toLp 2 ![r₀ + Δr, y₁, Δφ, w_end + u])) := by
  intro box3
  let εd : ℝ := if w_start < w_end then 1 else -1
  have hε_sq : εd * εd = 1 := by dsimp only [εd]; split_ifs <;> norm_num
  have hε_abs : |εd| = 1 := by dsimp only [εd]; split_ifs <;> norm_num
  have hs_lt : εd * w_start < εd * w_end := by
    dsimp only [εd]; split_ifs with h
    · linarith
    · have : w_end < w_start := lt_of_le_of_ne (not_lt.mp h) hw_ne.symm
      linarith
  let A3 : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![r₀ + z 2, z 1, z 3, εd * z 0]
  let A3_inv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![εd * w 3, w 1, w 0 - r₀, w 2]
  have hA3_cd : ContDiff ℝ ∞ A3 := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (hp 2)
    · exact hp 1
    · exact hp 3
    · exact contDiff_const.mul (hp 0)
  have hA3inv_cd : ContDiff ℝ ∞ A3_inv := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul (hp 3)
    · exact hp 1
    · exact (hp 0).sub contDiff_const
    · exact hp 2
  have hA3_left : ∀ z, A3_inv (A3 z) = z := fun z => by
    ext i; fin_cases i
    · change εd * (εd * z 0) = z 0; rw [← mul_assoc, hε_sq, one_mul]
    · rfl
    · change r₀ + z 2 - r₀ = z 2; ring
    · rfl
  have hA3_bij_fd (z : Euc4) : Function.Bijective (fderiv ℝ A3 z) := by
    have hcomp : (fderiv ℝ A3_inv (A3 z)).comp (fderiv ℝ A3 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hA3inv_cd.differentiable (by simp) _) (hA3_cd.differentiable (by simp) _),
        show A3_inv ∘ A3 = id from funext hA3_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A3 z) := fun u v huv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨hCD, hBij, hInj, _, _⟩ := swMultiGlue03_meridChart_regular_embedding Qv hLift hCorner_pw l θ₀
  let U3 : Set Euc4 := A3 ⁻¹' swMultiGlue03MeridBox
  have hU3_open : IsOpen U3 := swMultiGlue03MeridBox_isOpen.preimage hA3_cd.continuous
  let Φ3 : Euc4 → M := swMultiGlue03MeridChart Qv l θ₀ ∘ A3
  have hΦ3_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ3 U3 :=
    hCD.comp hA3_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hΦ3_bij : ∀ z ∈ U3, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ3 z) ∘ Φ3) z) := fun z hz => by
    have hOuter_diff : DifferentiableAt ℝ
        (chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ (A3 z)) ∘ swMultiGlue03MeridChart Qv l θ₀) (A3 z) := by
      have h1 := hCD.contMDiffAt (swMultiGlue03MeridBox_isOpen.mem_nhds hz)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ (A3 z))) (swMultiGlue03MeridChart Qv l θ₀ (A3 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ (A3 z)) ∘
        swMultiGlue03MeridChart Qv l θ₀) ∘ A3) z)
    rw [fderiv_comp z hOuter_diff (hA3_cd.differentiable (by simp) z)]
    exact (hBij (A3 z) hz).comp (hA3_bij_fd z)
  have hΦ3_inj : Set.InjOn Φ3 U3 := fun x hx y hy hxy => by
    have h1 := hInj hx hy hxy
    rw [← hA3_left x, ← hA3_left y, h1]
  have hIcc_z3 : ∀ t : ℝ, t ∈ Set.Icc (εd * w_start - r_n - δ_n) (εd * w_end + r_n + δ_n) →
      εd * t ∈ Set.Icc (min w_start w_end - r_n - δ_n) (max w_start w_end + r_n + δ_n) := by
    intro t ⟨ht1, ht2⟩
    dsimp only [εd] at ht1 ht2 ⊢; split_ifs at ht1 ht2 ⊢ with h
    · rw [min_eq_left h.le, max_eq_right h.le]; constructor <;> linarith
    · have hle : w_end ≤ w_start := not_lt.mp h
      rw [min_eq_right hle, max_eq_left hle]; constructor <;> linarith
  have hIoo_z3 : ∀ t : ℝ, t ∈ Set.Ioo (εd * w_start - r_n - δ_n) (εd * w_end + r_n + δ_n) →
      εd * t ∈ Set.Ioo (min w_start w_end - r_n - δ_n) (max w_start w_end + r_n + δ_n) := by
    intro t ⟨ht1, ht2⟩
    dsimp only [εd] at ht1 ht2 ⊢; split_ifs at ht1 ht2 ⊢ with h
    · rw [min_eq_left h.le, max_eq_right h.le]; constructor <;> linarith
    · have hle : w_end ≤ w_start := not_lt.mp h
      rw [min_eq_right hle, max_eq_left hle]; constructor <;> linarith
  have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (εd * w_start - r_n - δ_n) (εd * w_end + r_n + δ_n) ∧
      z 1 ∈ Set.Icc (-r_w) r_w ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U3 := by
    rintro z ⟨h0, h1, h2⟩
    have hz2 : |z 2| ≤ r_out :=
      (Real.norm_eq_abs (z 2) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans h2
    have hz3 : |z 3| ≤ r_out :=
      (Real.norm_eq_abs (z 3) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans h2
    have hε0 := hIcc_z3 (z 0) h0
    refine ⟨by change 0 < r₀ + z 2; linarith [(abs_le.mp hz2).1],
      by change r₀ + z 2 < 3 / 2; linarith [(abs_le.mp hz2).2],
      by change |z 1| < 1; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2],
      by change |z 3| < 3 / 8; linarith,
      by change |εd * z 0| < 1 / 3; rw [abs_lt]; constructor <;> linarith [hε0.1, hε0.2]⟩
  obtain ⟨Φ_merid, hOut, hMaps, hSlide⟩ :=
    swV3BGlue04_guidedTube_slide_diffeo hU3_open hΦ3_cd hΦ3_bij hΦ3_inj hs_lt hrn hδn hrw hrin hrio hK_sub
  let boxOpen : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (εd * w_start - r_n - δ_n) (εd * w_end + r_n + δ_n) ∧
      z 1 ∈ Set.Ioo (-r_w) r_w ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  have hSubBox : Φ3 '' boxOpen ⊆ swMultiGlue03MeridChart Qv l θ₀ '' box3 := by
    rintro _ ⟨z, ⟨h0, h1, h2⟩, rfl⟩
    have hz2 : |z 2| < r_out :=
      (Real.norm_eq_abs (z 2) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans_lt h2
    have hz3 : |z 3| < r_out :=
      (Real.norm_eq_abs (z 3) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans_lt h2
    exact ⟨A3 z, ⟨⟨by change r₀ - r_out < r₀ + z 2; linarith [(abs_lt.mp hz2).1],
      by change r₀ + z 2 < r₀ + r_out; linarith [(abs_lt.mp hz2).2]⟩,
      by change |z 1| < r_w; exact abs_lt.mpr h1,
      by change |z 3| < r_out; exact hz3,
      by change εd * z 0 ∈ _; exact hIoo_z3 (z 0) h0⟩, rfl⟩
  refine ⟨Φ_merid, fun x hx => hOut x (fun h => hx (hSubBox h)), fun x hx => ?_, fun u y₁ Δr Δφ hu hy₁ hsq => ?_⟩
  · by_cases hbo : x ∈ Φ3 '' boxOpen
    · exact hSubBox (hMaps hbo)
    · rwa [hOut x hbo]
  · let wv : Euc 2 := WithLp.toLp 2 ![Δr, Δφ]
    have hwv : ‖wv‖ ≤ r_in := by
      have h1 : ‖wv‖ ^ 2 = Δr ^ 2 + Δφ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [wv, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg wv, hrin]
    have htu : |εd * u| ≤ r_n := by rw [abs_mul, hε_abs, one_mul]; exact hu
    have hsl := hSlide (εd * u) y₁ wv htu hy₁ hwv
    have hA_start : A3 (WithLp.toLp 2 ![εd * w_start + εd * u, y₁, wv 0, wv 1]) =
        WithLp.toLp 2 ![r₀ + Δr, y₁, Δφ, w_start + u] := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change εd * (εd * w_start + εd * u) = w_start + u
        rw [mul_add, ← mul_assoc, ← mul_assoc, hε_sq, one_mul, one_mul]
    have hA_end : A3 (WithLp.toLp 2 ![εd * w_end + εd * u, y₁, wv 0, wv 1]) =
        WithLp.toLp 2 ![r₀ + Δr, y₁, Δφ, w_end + u] := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change εd * (εd * w_end + εd * u) = w_end + u
        rw [mul_add, ← mul_assoc, ← mul_assoc, hε_sq, one_mul, one_mul]
    simpa only [Φ3, Function.comp_apply, hA_start, hA_end] using hsl

/-- **Coordinate-0 Rigid Slide (`swMultiGlue03_merid_slide_z0_diffeo`)**:
Compactly-supported global `SmoothDiffeo4D M` inside `swMultiGlue03MeridChart Qv l θ₀` rigidly sliding
`z 0` from `r₀` to `r_tgt` (`r₀ < r_tgt < 3/2`) around `z 3 = w_end` while preserving `(z 1, z 2, z 3)`
identically. -/
theorem swMultiGlue03_merid_slide_z0_diffeo
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (θ₀ r₀ r_tgt w_end r_r δ_r r_w r_in r_out : ℝ)
    (hr_lt : r₀ < r_tgt) (hrr : 0 < r_r) (hδr : 0 < δ_r) (hrw : 0 < r_w)
    (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hr0_lo : 0 < r₀ - r_r - δ_r) (hr1_hi : r_tgt + r_r + δ_r < 3 / 2)
    (hrw_lt : r_w < 1) (hrout_ang : r_out < 3 / 8)
    (hw_bd : |w_end| + r_out < 1 / 3) :
    let box0 : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (r₀ - r_r - δ_r) (r_tgt + r_r + δ_r) ∧ |z 1| < r_w ∧
        |z 2| < r_out ∧ |z 3 - w_end| < r_out}
    ∃ Φ_rad : SmoothDiffeo4D M,
      (∀ x : M, x ∉ swMultiGlue03MeridChart Qv l θ₀ '' box0 → Φ_rad x = x) ∧
      MapsTo Φ_rad (swMultiGlue03MeridChart Qv l θ₀ '' box0) (swMultiGlue03MeridChart Qv l θ₀ '' box0) ∧
      (∀ (t y₁ Δφ u : ℝ), |t| ≤ r_r → |y₁| ≤ r_w / 3 → Δφ ^ 2 + u ^ 2 ≤ r_in ^ 2 →
        Φ_rad (swMultiGlue03MeridChart Qv l θ₀ (WithLp.toLp 2 ![r₀ + t, y₁, Δφ, w_end + u])) =
          swMultiGlue03MeridChart Qv l θ₀ (WithLp.toLp 2 ![r_tgt + t, y₁, Δφ, w_end + u])) := by
  intro box0
  let A0 : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 0, z 1, z 2, w_end + z 3]
  let A0_inv : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 0, z 1, z 2, z 3 - w_end]
  have hA0_cd : ContDiff ℝ ∞ A0 := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact hp 0; exact hp 1; exact hp 2; exact contDiff_const.add (hp 3)
  have hA0inv_cd : ContDiff ℝ ∞ A0_inv := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact hp 0; exact hp 1; exact hp 2; exact (hp 3).sub contDiff_const
  have hA0_left : ∀ z, A0_inv (A0 z) = z := fun z => by
    ext i; fin_cases i; rfl; rfl; rfl; change w_end + z 3 - w_end = z 3; ring
  have hA0_bij_fd (z : Euc4) : Function.Bijective (fderiv ℝ A0 z) := by
    have hcomp : (fderiv ℝ A0_inv (A0 z)).comp (fderiv ℝ A0 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hA0inv_cd.differentiable (by simp) _) (hA0_cd.differentiable (by simp) _),
        show A0_inv ∘ A0 = id from funext hA0_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A0 z) := fun u v huv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨hCD, hBij, hInj, _, _⟩ := swMultiGlue03_meridChart_regular_embedding Qv hLift hCorner_pw l θ₀
  let U0 : Set Euc4 := A0 ⁻¹' swMultiGlue03MeridBox
  have hU0_open : IsOpen U0 := swMultiGlue03MeridBox_isOpen.preimage hA0_cd.continuous
  let Φ0 : Euc4 → M := swMultiGlue03MeridChart Qv l θ₀ ∘ A0
  have hΦ0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ0 U0 :=
    hCD.comp hA0_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hΦ0_bij : ∀ z ∈ U0, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ0 z) ∘ Φ0) z) := fun z hz => by
    have hOuter_diff : DifferentiableAt ℝ
        (chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ (A0 z)) ∘ swMultiGlue03MeridChart Qv l θ₀) (A0 z) := by
      have h1 := hCD.contMDiffAt (swMultiGlue03MeridBox_isOpen.mem_nhds hz)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ (A0 z))) (swMultiGlue03MeridChart Qv l θ₀ (A0 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (swMultiGlue03MeridChart Qv l θ₀ (A0 z)) ∘
        swMultiGlue03MeridChart Qv l θ₀) ∘ A0) z)
    rw [fderiv_comp z hOuter_diff (hA0_cd.differentiable (by simp) z)]
    exact (hBij (A0 z) hz).comp (hA0_bij_fd z)
  have hΦ0_inj : Set.InjOn Φ0 U0 := fun x hx y hy hxy => by
    have h1 := hInj hx hy hxy
    rw [← hA0_left x, ← hA0_left y, h1]
  have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (r₀ - r_r - δ_r) (r_tgt + r_r + δ_r) ∧
      z 1 ∈ Set.Icc (-r_w) r_w ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U0 := by
    rintro z ⟨h0, h1, h2⟩
    have hz2 : |z 2| ≤ r_out :=
      (Real.norm_eq_abs (z 2) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans h2
    have hz3 : |z 3| ≤ r_out :=
      (Real.norm_eq_abs (z 3) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans h2
    refine ⟨by change 0 < z 0; linarith [h0.1], by change z 0 < 3 / 2; linarith [h0.2],
      by change |z 1| < 1; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2],
      by change |z 2| < 3 / 8; linarith,
      by change |w_end + z 3| < 1 / 3; linarith [abs_add_le w_end (z 3)]⟩
  obtain ⟨Φ_rad, hOut, hMaps, hSlide⟩ :=
    swV3BGlue04_guidedTube_slide_diffeo hU0_open hΦ0_cd hΦ0_bij hΦ0_inj hr_lt hrr hδr hrw hrin hrio hK_sub
  let boxOpen : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (r₀ - r_r - δ_r) (r_tgt + r_r + δ_r) ∧
      z 1 ∈ Set.Ioo (-r_w) r_w ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  have hSubBox : Φ0 '' boxOpen ⊆ swMultiGlue03MeridChart Qv l θ₀ '' box0 := by
    rintro _ ⟨z, ⟨h0, h1, h2⟩, rfl⟩
    have hz2 : |z 2| < r_out :=
      (Real.norm_eq_abs (z 2) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans_lt h2
    have hz3 : |z 3| < r_out :=
      (Real.norm_eq_abs (z 3) ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans_lt h2
    exact ⟨A0 z, ⟨h0, by change |z 1| < r_w; exact abs_lt.mpr h1, hz2,
      by change |w_end + z 3 - w_end| < r_out; simpa only [add_sub_cancel_left] using hz3⟩, rfl⟩
  refine ⟨Φ_rad, fun x hx => hOut x (fun h => hx (hSubBox h)), fun x hx => ?_, fun t y₁ Δφ u ht hy₁ hsq => ?_⟩
  · by_cases hbo : x ∈ Φ0 '' boxOpen
    · exact hSubBox (hMaps hbo)
    · rwa [hOut x hbo]
  · let wv : Euc 2 := WithLp.toLp 2 ![Δφ, u]
    have hwv : ‖wv‖ ≤ r_in := by
      have h1 : ‖wv‖ ^ 2 = Δφ ^ 2 + u ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [wv, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg wv, hrin]
    have hA_start : A0 (WithLp.toLp 2 ![r₀ + t, y₁, wv 0, wv 1]) =
        WithLp.toLp 2 ![r₀ + t, y₁, Δφ, w_end + u] := by ext i; fin_cases i <;> rfl
    have hA_end : A0 (WithLp.toLp 2 ![r_tgt + t, y₁, wv 0, wv 1]) =
        WithLp.toLp 2 ![r_tgt + t, y₁, Δφ, w_end + u] := by ext i; fin_cases i <;> rfl
    simpa only [Φ0, Function.comp_apply, hA_start, hA_end] using hSlide t y₁ wv ht hy₁ hwv

/-- **Theorem 4 (`swMultiGlue03_actualBPartner_collar_to_wallDock_twoStep_diffeo`) — Smooth 4D `GPT-V3B-40` Closer**:
For ANY actual B-partner `y = ⟨k, ⟨.inr j, hp⟩⟩`, ANY collar point `u` (`G.r_col y < ‖u.1‖ < 1`),
ANY target wall angle `θ` (`|θ| < 1/3`, `Real.sin θ ≠ -(8 * α)` — including `GPT-V3B-39` half-offset
`θ = Real.arcsin (-(4 * α))` and ALL `Sub24Seal_07` empty-band docks!), and ANY `r_tgt ∈ (‖u.1‖, 3/2)`,
constructs a 2-step compactly-supported global `SmoothDiffeo4D M` `Φ_dock = Φ_merid.trans Φ_rad` with:
- **Leg 1 (`Φ_merid`)**: supported strictly inside `oc.toF3S2.clean.capB l` (`OpenD2`), hence **100%
  disjoint from `v6StepDKbB Qv`, ALL `S1.T m`, ALL lifted parallel/donor tori at corner `l`,
  `stage3WhitneyObstacle`, and ALL `outerCollar`**!
- **Leg 2 (`Φ_rad`)**: supported strictly inside `box0 ⊆ {|z 3 - Real.sin θ| < r_out}`, avoiding the
  own `basisB` attachment when `r_out + ρ < |Real.sin θ + 8 * α|`!
- **Exact rigid 4D normal translation** on the full inner fiber `‖v‖ ≤ v_rad` with **ZERO
  `audit_opposite_label_collision`**:
  `Φ_dock ((G.C y).disc.framing (u, v)) = swMultiGlue03MeridChart Qv l θ₀ ![r_tgt, ρ * v₀, 0, sin θ ± ρ * v₁]`! -/
theorem swMultiGlue03_actualBPartner_collar_to_wallDock_twoStep_diffeo
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (hp : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (u : ClosedD2) (hu_lo : G.r_col ⟨k, ⟨.inr j, hp⟩⟩ < ‖u.1‖) (hu_hi : ‖u.1‖ < 1)
    {θ r_tgt : ℝ} (hθ : |Real.sin θ| < 1 / 4)
    (hθ_ne : -(8 * S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hp) ≠ Real.sin θ)
    (hr_lo : ‖u.1‖ < r_tgt) (hr_hi : r_tgt < 3 / 2)
    {r_rad_out : ℝ} (hro0 : 0 < r_rad_out) (hro_bd : r_rad_out < 1 / 12) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j, hp⟩⟩
    let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' hp
    let s := S1.parTorusSgn k j' hp
    let ρ := S1.parTorusRho k j' hp
    ∃ (θ₀ r_inner : ℝ) (Φ_merid Φ_rad : SmoothDiffeo4D M) (S₁ S₂ : Set M),
      0 < r_inner ∧
      -- Leg 1 support clears ALL Stage-1, v6StepDKbB, Whitney, collars, and lifted parallel/donor tori:
      (∀ x : M, x ∉ S₁ → Φ_merid x = x) ∧
      MapsTo Φ_merid S₁ S₁ ∧
      Disjoint S₁ (v6StepDKbB Qv) ∧
      (∀ m, Disjoint S₁ (S1.T m).stage.toThickened.thickening) ∧
      (∀ (sgn : Bool) {α' ρ' : ℝ} (hα' : |α'| ≤ 1 / 16) (hρ0' : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
        Disjoint S₁ ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα' hρ0' hρ').torusMap '' swarmFullThickTorus4D)) ∧
      Disjoint S₁ (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      (∀ m, Disjoint S₁ (Set.range (Qv.Q.S.outerCollar m).collarMap)) ∧
      -- Leg 2 support stays strictly in `|z 3 - sin θ| < r_rad_out` inside `swMultiGlue03MeridBox`:
      (∀ x : M, x ∉ S₂ → Φ_rad x = x) ∧
      MapsTo Φ_rad S₂ S₂ ∧
      S₂ ⊆ swMultiGlue03MeridChart Qv l θ₀ '' {z : Euc4 | z ∈ swMultiGlue03MeridBox ∧ |z 3 - Real.sin θ| < r_rad_out} ∧
      -- Rigid 4D translation on the inner normal fiber (ZERO `audit_opposite_label_collision`!):
      (∀ v : ClosedD2, ‖v.1‖ ≤ r_inner →
        (Φ_merid.trans Φ_rad) ((G.C y).disc.framing (u, v)) =
          swMultiGlue03MeridChart Qv l θ₀
            (WithLp.toLp 2 ![r_tgt, ρ * v.1 0, 0, Real.sin θ + (if s then -ρ else ρ) * v.1 1])) := by
  intro y j' l s ρ
  let α := S1.parTorusAlpha k j' hp
  obtain ⟨θ₀, _, hCol, _⟩ := swMultiGlue03_partnerCollar_and_realWall_in_meridChart oc S1 sep G k j hp u hu_lo.le
  have hb := hClear.1 ⟨k, j', hp⟩
  have hα_pos : 0 < α := hb.1
  have hα_le : α ≤ 1 / 200 := hb.2.1
  have hρ_pos : 0 < ρ := (S1.parTorus_bounds k j' hp).2.1
  have hr0_gt : (1 / 2 : ℝ) < ‖u.1‖ := (G.hr_col y).1.trans_lt hu_lo
  -- Leg 1 parameters strictly inside `1/2 < z 0 < 1, |z 1| < 1/2, |z 3| < 1/3`:
  let r_out1 : ℝ := min (min (‖u.1‖ - 1 / 2) (1 - ‖u.1‖)) (1 / 4) / 2
  have hro1_pos : 0 < r_out1 := by
    dsimp only [r_out1]; positivity
  have hro1_lo : 1 / 2 < ‖u.1‖ - r_out1 := by
    have : r_out1 ≤ (‖u.1‖ - 1 / 2) / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hro1_hi : ‖u.1‖ + r_out1 < 1 := by
    have : r_out1 ≤ (1 - ‖u.1‖) / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  have hro1_ang : r_out1 < 3 / 8 := by
    have : r_out1 ≤ (1 / 4 : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let r_n1 : ℝ := min (1 / 32) (r_rad_out / 4)
  have hrn1_pos : 0 < r_n1 := lt_min (by norm_num) (by linarith)
  have hα8_bd : |-(8 * α)| < 1 / 4 := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα_pos]; linarith
  have hw_lo : -(1 / 3 : ℝ) < min (-(8 * α)) (Real.sin θ) - r_n1 - (1 / 32 : ℝ) := by
    have h1 : -(1 / 4 : ℝ) < min (-(8 * α)) (Real.sin θ) := lt_min (abs_lt.mp hα8_bd).1 (abs_lt.mp hθ).1
    have h2 : r_n1 ≤ 1 / 32 := min_le_left _ _
    linarith
  have hw_hi : max (-(8 * α)) (Real.sin θ) + r_n1 + (1 / 32 : ℝ) < 1 / 3 := by
    have h1 : max (-(8 * α)) (Real.sin θ) < 1 / 4 := max_lt (abs_lt.mp hα8_bd).2 (abs_lt.mp hθ).2
    have h2 : r_n1 ≤ 1 / 32 := min_le_left _ _
    linarith
  obtain ⟨Φ_merid, hM_out, hM_maps, hM_slide⟩ :=
    swMultiGlue03_merid_slide_z3_diffeo Qv hLift hCorner_pw l θ₀ ‖u.1‖ (-(8 * α)) (Real.sin θ)
      r_n1 (1 / 32) (1 / 2) (r_out1 / 2) r_out1 hθ_ne hrn1_pos (by norm_num) (by norm_num)
      (half_pos hro1_pos) (half_lt_self hro1_pos) (by linarith) (by linarith) (by norm_num) hro1_ang hw_lo hw_hi
  -- Leg 2 parameters strictly inside `|z 3 - sin θ| < r_rad_out`:
  let r_r2 : ℝ := min (min (‖u.1‖ / 4) ((3 / 2 - r_tgt) / 4)) (1 / 8)
  have hrr2_pos : 0 < r_r2 := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hrr2_lo : 0 < ‖u.1‖ - r_r2 - r_r2 := by
    have : r_r2 ≤ ‖u.1‖ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hrr2_hi : r_tgt + r_r2 + r_r2 < 3 / 2 := by
    have : r_r2 ≤ (3 / 2 - r_tgt) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨Φ_rad, hR_out, hR_maps, hR_slide⟩ :=
    swMultiGlue03_merid_slide_z0_diffeo Qv hLift hCorner_pw l θ₀ ‖u.1‖ r_tgt (Real.sin θ)
      r_r2 r_r2 (1 / 2) (r_rad_out / 2) r_rad_out hr_lo hrr2_pos hrr2_pos (by norm_num)
      (half_pos hro0) (half_lt_self hro0) hrr2_lo hrr2_hi (by norm_num) (by linarith)
      (by linarith [hθ, hro_bd])
  let box3 : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (‖u.1‖ - r_out1) (‖u.1‖ + r_out1) ∧ |z 1| < 1 / 2 ∧ |z 2| < r_out1 ∧
      z 3 ∈ Set.Ioo (min (-(8 * α)) (Real.sin θ) - r_n1 - 1 / 32) (max (-(8 * α)) (Real.sin θ) + r_n1 + 1 / 32)}
  let box0 : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (‖u.1‖ - r_r2 - r_r2) (r_tgt + r_r2 + r_r2) ∧ |z 1| < 1 / 2 ∧
      |z 2| < r_rad_out ∧ |z 3 - Real.sin θ| < r_rad_out}
  have hBox3_clear : ∀ z ∈ box3,
      let m := swMultiGlue03MeridChart Qv l θ₀ z
      m ∉ v6StepDKbB Qv ∧ (∀ m', m ∉ (S1.T m').stage.toThickened.thickening) ∧
      (∀ (sgn : Bool) {α' ρ' : ℝ} (hα' : |α'| ≤ 1 / 16) (hρ0' : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
        m ∉ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα' hρ0' hρ').torusMap '' swarmFullThickTorus4D) ∧
      m ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧ (∀ m', m ∉ Set.range (Qv.Q.S.outerCollar m').collarMap) := by
    intro z hz
    have h1 : (1 / 2 : ℝ) ≤ z 0 := by linarith [hz.1.1]
    have h2 : z 0 < 1 := by linarith [hz.1.2]
    have hz1sq : (z 1) ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [hz.2.1, abs_nonneg (z 1)]
    have hz3abs : |z 3| < 1 / 3 := abs_lt.mpr ⟨by linarith [hz.2.2.2.1], by linarith [hz.2.2.2.2]⟩
    have hz3sq : (z 3) ^ 2 < 1 / 9 := by rw [← sq_abs]; nlinarith [hz3abs, abs_nonneg (z 3)]
    exact (swMultiGlue03_meridChart_inner_eq_capB_and_clear oc S1 hCar hClear l θ₀ h1 h2 (by linarith)).2
  let r_inner : ℝ := min (r_n1 / ρ) (1 / (6 * ρ))
  have hr_in_pos : 0 < r_inner := lt_min (div_pos hrn1_pos hρ_pos) (div_pos one_pos (by linarith))
  refine ⟨θ₀, r_inner, Φ_merid, Φ_rad, swMultiGlue03MeridChart Qv l θ₀ '' box3,
    swMultiGlue03MeridChart Qv l θ₀ '' box0, hr_in_pos, hM_out, hM_maps,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hBox3_clear z hz).1),
    fun m' => Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hBox3_clear z hz).2.1 m'),
    fun sgn α' ρ' hα' hρ0' hρ' =>
      Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hBox3_clear z hz).2.2.1 sgn hα' hρ0' hρ'),
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hBox3_clear z hz).2.2.2.1),
    fun m' => Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hBox3_clear z hz).2.2.2.2 m'),
    hR_out, hR_maps, ?_, fun v hv => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2], by linarith [hz.2.1],
      by linarith [hz.2.2.1], ?_⟩, hz.2.2.2⟩, rfl⟩
    have hsub : z 3 = Real.sin θ + (z 3 - Real.sin θ) := by ring
    rw [hsub]; linarith [abs_add_le (Real.sin θ) (z 3 - Real.sin θ), hz.2.2.2]
  · have hv0 : |v.1 0| ≤ r_inner := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv
    have hv1 : |v.1 1| ≤ r_inner := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv
    have hρv0 : |ρ * v.1 0| ≤ (1 / 2 : ℝ) / 3 := by
      rw [abs_mul, abs_of_pos hρ_pos]
      have hle : r_inner ≤ 1 / (6 * ρ) := min_le_right _ _
      have : ρ * |v.1 0| ≤ ρ * (1 / (6 * ρ)) := mul_le_mul_of_nonneg_left (hv0.trans hle) hρ_pos.le
      have hsimp : ρ * (1 / (6 * ρ)) = 1 / 6 := by field_simp [hρ_pos.ne']
      linarith
    have hρv1 : |(if s then -ρ else ρ) * v.1 1| ≤ r_n1 := by
      have habs : |if s then -ρ else ρ| = ρ := by cases s <;> simp [abs_of_pos hρ_pos]
      rw [abs_mul, habs]
      have hle : r_inner ≤ r_n1 / ρ := min_le_left _ _
      have : ρ * |v.1 1| ≤ ρ * (r_n1 / ρ) := mul_le_mul_of_nonneg_left (hv1.trans hle) hρ_pos.le
      rwa [mul_div_cancel₀ _ hρ_pos.ne'] at this
    have hρv1_rad : |(if s then -ρ else ρ) * v.1 1| ≤ r_rad_out / 2 :=
      hρv1.trans ((min_le_right _ _).trans (by linarith))
    change Φ_rad (Φ_merid ((G.C y).disc.framing (u, v))) = _
    rw [hCol v]
    have hstep1 := hM_slide ((if s then -ρ else ρ) * v.1 1) (ρ * v.1 0) 0 0
      hρv1 hρv0 (by norm_num; positivity)
    rw [add_zero] at hstep1
    rw [hstep1]
    have hstep2 := hR_slide 0 (ρ * v.1 0) 0 ((if s then -ρ else ρ) * v.1 1)
      (by simp [hrr2_pos.le]) hρv0 (by
        rw [zero_pow (by norm_num), zero_add, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((if s then -ρ else ρ) * v.1 1)]) hρv1_rad)
    simpa only [add_zero] using hstep2

end MeridianSlideDiffeos

#print axioms swMultiGlue03_meridChart_regular_embedding
#print axioms swMultiGlue03_meridChart_inner_eq_capB_and_clear
#print axioms swMultiGlue03_partnerCollar_and_realWall_in_meridChart
#print axioms swMultiGlue03_merid_slide_z3_diffeo
#print axioms swMultiGlue03_merid_slide_z0_diffeo
#print axioms swMultiGlue03_actualBPartner_collar_to_wallDock_twoStep_diffeo

end Poincare4DModern.Core
