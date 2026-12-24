import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_05_AutoPullback2DCoreToV3B4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_08_Stage1ClearOffsetWallBox4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# SwBBPush Module 06: Generalized Affine Real-Wall Pure-2D-Core Upgrade, `SwV3BGlue_04` Two-Patch Fit & Actual-Branch `P₁` Base Closure

Compact (`≤ 22 KB`), zero-overlap completion of the `SwBBPush_01/03/04/05` stack directly connecting
pure 2D-core wall patches (including swapped/sign-flipped/rotated two-patch fingers from
`SwV3BGlue_04` AND `Sub24Seal_07` / `SwMultiGlue_03` / `SwP1LinkA_01` docks) to full-4D
`SwV3BSub32P1Good`-ready pre-puncture bases:

1. **`swBBPush06_genAffineWall_regular_embedding`** &
   **`swBBPush06_genAffineWall_contactSet_convex_and_radius`**:
   Lifts compiled `Sub24Seal_06` to ANY invertible `2×2` affine real-wall coordinate chart
   `(r_u, w) = (1 + A₀₀(u₀-c₀) + A₀₁(u₁-c₁), A₁₀(u₀-c₀) + A₁₁(u₁-c₁))` (`det A ≠ 0`), proving
   `IsOpen`, `ContMDiffOn ∞`, `Bijective fderiv`, `InjOn`, full-`ClosedD2` `v6StepDKbB Qv` iff,
   `Convex ℝ` contact segment, and exact radius enclosure
   `‖u - c‖ ≤ √((1 - sin² θ) * (A₀₀² + A₀₁²)) / |det A|`.
2. **`swBBPush06_glue04_twoPatch_genAffine_fit`**:
   Exact plug-and-play instantiation for BOTH patches (`cP = ![0, 1/2]` with `-8η/3` and
   `cM = ![0, -1/2]` with `+8η/3`) of compiled `SwV3BGlue_04.swV3BGlue04_realWall_twoPatch_finger_diffeo`
   at ANY source scale `ρ₀ > 0` (`r_wall = 17/64 * ρ₀ < R_mid = 19/64 * ρ₀ < R_out = 5/16 * ρ₀`),
   resolving the swapped-coordinate / negative-slope mismatch between `SwV3BGlue_04` and
   `SwBBPush_04/05`!
3. **`swBBPush06_iter_pure2DCore_reframe_smoothRho`** &
   **`swBBPush06_genAffine_pure2DCore_to_prePuncture_v3b_and_clear_base`**:
   Multi-patch pure-2D-core upgrade preserving `ContDiff ℝ ∞ ρ_ext`, ALL closed obstacle clearances
   `Disjoint (range C'.disc.framing) Z_obs`, ANY open envelope / pairwise branch room / control-ball
   containment `range C'.disc.framing ⊆ U_env`, exact boundary collar `R_bdy ≤ ‖u‖`, exact 2D core
   `C'.disc.core = C.disc.core`, AND all three `V3B` pre-puncture invariants (`hOuter_pre`,
   full-`ClosedD2` `hFiber_pre`, `hPath_pre`) — with **ZERO `G`, ZERO `r_G`, ZERO `sgn_n`, ZERO `φ₀`,
   ZERO `hw₀`**!
4. **`swBBPush06_actualParBranch_P1Obs_isClosed`** &
   **`swBBPush06_actualParBranch_pure2DCore_to_P1Base`**:
   Actual `.parallelTorus` branch specialization (`x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq`)
   simultaneously certifying all 6 per-branch `SwV3BSub32P1Good` obstacle clearances + `Z_extra` +
   `U_env` + `HasControlDiameter r (extra05E_r1BodyRadius η_fill)` + all 3 `V3B` pre-puncture
   invariants in ONE call!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma swBBPush06_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush06_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush06_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swBBPush06_fst p.1.1 p.2.1

private lemma swBBPush06_snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  swBBPush06_snd p.1.1 p.2.1

/-! ## Section 1: Generalized Invertible `2×2` Affine Real-Wall Chart & Contact Segment -/

section GenAffineRealWall

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Open preimage of `sub24Seal06WallBox` under the generalized `2×2` affine map `(A, c)`. -/
def swBBPush06GenAffineBox (A : Fin 2 → Fin 2 → ℝ) (c : Euc 2) : Set Euc4 :=
  {z : Euc4 |
    0 < 1 + A 0 0 * (z 0 - c 0) + A 0 1 * (z 1 - c 1) ∧
    1 + A 0 0 * (z 0 - c 0) + A 0 1 * (z 1 - c 1) < 3 / 2 ∧
    |A 1 0 * (z 0 - c 0) + A 1 1 * (z 1 - c 1)| < 2 ∧
    |z 2| < 3 / 2 ∧ |z 3| < 3 / 2}

/-- Generalized invertible `2×2` affine real-wall 4D chart covering BOTH axis-aligned
`swBBPush04AffineRealWall` AND swapped/negated/rotated 2D cores (incl. `SwV3BGlue_04`). -/
def swBBPush06GenAffineWall (Qv : P1APreparedStage3Output_v5 η P)
    (l_y : Qv.Q.S.κ) (θ θ₀ e : ℝ) (A : Fin 2 → Fin 2 → ℝ) (c : Euc 2) (z : Euc4) : M :=
  swCaseAAltRealWallChart Qv l_y θ θ₀ e
    (WithLp.toLp 2 ![1 + A 0 0 * (z 0 - c 0) + A 0 1 * (z 1 - c 1),
                     A 1 0 * (z 0 - c 0) + A 1 1 * (z 1 - c 1), z 2, z 3])

/-- Exact 2D wall contact segment of `swBBPush06GenAffineWall` at `(A, c, θ)`. -/
def swBBPush06GenContactSet (A : Fin 2 → Fin 2 → ℝ) (c : Euc 2) (θ : ℝ) : Set (Euc 2) :=
  {u : Euc 2 |
    A 0 0 * (u 0 - c 0) + A 0 1 * (u 1 - c 1) = 0 ∧
    (A 1 0 * (u 0 - c 0) + A 1 1 * (u 1 - c 1)) ^ 2 + Real.sin θ ^ 2 ≤ 1}

/-- **Full Regularity & `InjOn` of `swBBPush06GenAffineWall`**:
Lifts compiled `Sub24Seal_06` to ANY invertible `2×2` matrix `A` (`swBBPush03Det2 A ≠ 0`). -/
theorem swBBPush06_genAffineWall_regular_embedding
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e : ℝ} (A : Fin 2 → Fin 2 → ℝ) (c : Euc 2)
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4)
    (hdet : swBBPush03Det2 A ≠ 0) :
    IsOpen (swBBPush06GenAffineBox A c) ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (swBBPush06GenAffineWall Qv l_y θ θ₀ e A c) (swBBPush06GenAffineBox A c) ∧
    (∀ z ∈ swBBPush06GenAffineBox A c,
      Function.Bijective (fderiv ℝ (chartAt Euc4
        (swBBPush06GenAffineWall Qv l_y θ θ₀ e A c z) ∘
        swBBPush06GenAffineWall Qv l_y θ θ₀ e A c) z)) ∧
    Set.InjOn (swBBPush06GenAffineWall Qv l_y θ θ₀ e A c) (swBBPush06GenAffineBox A c) := by
  let d : ℝ := swBBPush03Det2 A
  have hd : d ≠ 0 := hdet
  let T : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![1 + A 0 0 * (z 0 - c 0) + A 0 1 * (z 1 - c 1),
                    A 1 0 * (z 0 - c 0) + A 1 1 * (z 1 - c 1), z 2, z 3]
  let Tinv : Euc4 → Euc4 := fun w =>
    WithLp.toLp 2 ![c 0 + (A 1 1 * (w 0 - 1) - A 0 1 * w 1) / d,
                    c 1 + (-(A 1 0 * (w 0 - 1)) + A 0 0 * w 1) / d, w 2, w 3]
  have hcoord (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    (EuclideanSpace.proj k : Euc4 →L[ℝ] ℝ).contDiff
  have hT_cd : ContDiff ℝ ∞ T := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using
        (contDiff_const.add (contDiff_const.mul ((hcoord 0).sub contDiff_const))).add
          (contDiff_const.mul ((hcoord 1).sub contDiff_const))
    · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (contDiff_const.mul ((hcoord 0).sub contDiff_const)).add
          (contDiff_const.mul ((hcoord 1).sub contDiff_const))
    · simpa only [Fin.reduceFinMk, Matrix.cons_val] using hcoord 2
    · simpa only [Fin.reduceFinMk, Matrix.cons_val] using hcoord 3
  have hTinv_cd : ContDiff ℝ ∞ Tinv := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using
        contDiff_const.add (((contDiff_const.mul ((hcoord 0).sub contDiff_const)).sub
          (contDiff_const.mul (hcoord 1))).div_const d)
    · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using
        contDiff_const.add ((((contDiff_const.mul ((hcoord 0).sub contDiff_const)).neg).add
          (contDiff_const.mul (hcoord 1))).div_const d)
    · simpa only [Fin.reduceFinMk, Matrix.cons_val] using hcoord 2
    · simpa only [Fin.reduceFinMk, Matrix.cons_val] using hcoord 3
  have hT_left : ∀ z : Euc4, Tinv (T z) = z := fun z => by
    ext k; fin_cases k
    · change c 0 + (A 1 1 * (1 + A 0 0 * (z 0 - c 0) + A 0 1 * (z 1 - c 1) - 1) -
          A 0 1 * (A 1 0 * (z 0 - c 0) + A 1 1 * (z 1 - c 1))) / d = z 0
      field_simp [hd]; dsimp only [d, swBBPush03Det2]; ring
    · change c 1 + (-(A 1 0 * (1 + A 0 0 * (z 0 - c 0) + A 0 1 * (z 1 - c 1) - 1)) +
          A 0 0 * (A 1 0 * (z 0 - c 0) + A 1 1 * (z 1 - c 1))) / d = z 1
      field_simp [hd]; dsimp only [d, swBBPush03Det2]; ring
    · rfl
    · rfl
  have hT_inj : Function.Injective T := Function.LeftInverse.injective hT_left
  have hT_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ T z) := fun z => by
    have hcomp : (fderiv ℝ Tinv (T z)).comp (fderiv ℝ T z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hTinv_cd.differentiable (by simp) (T z)) (hT_cd.differentiable (by simp) z)]
      have heq : Tinv ∘ T = id := funext hT_left
      rw [heq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ T z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      have h3 := congrArg (fderiv ℝ Tinv (T z)) h
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hBox_eq : swBBPush06GenAffineBox A c = T ⁻¹' sub24Seal06WallBox := by
    ext z; rfl
  have hOpen : IsOpen (swBBPush06GenAffineBox A c) := by
    rw [hBox_eq]; exact sub24Seal06WallBox_isOpen.preimage hT_cd.continuous
  obtain ⟨hFw_cd, hFw_bij, hFw_inj, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y (θ₀ := θ₀) hθ he0 he
  have hMaps : Set.MapsTo T (swBBPush06GenAffineBox A c) sub24Seal06WallBox := fun z hz => by
    rw [hBox_eq] at hz; exact hz
  refine ⟨hOpen, hFw_cd.comp hT_cd.contMDiff.contMDiffOn hMaps, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hEq =>
    hT_inj (hFw_inj (hMaps hz₁) (hMaps hz₂) hEq)⟩
  let eC := chartAt Euc4 (swCaseAAltRealWallChart Qv l_y θ θ₀ e (T z))
  have hD1 : DifferentiableAt ℝ (eC ∘ swCaseAAltRealWallChart Qv l_y θ θ₀ e) (T z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (eC.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z)
        (hFw_cd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds (hMaps hz))))).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((eC ∘ swCaseAAltRealWallChart Qv l_y θ θ₀ e) ∘ T) z)
  rw [fderiv_comp z hD1 (hT_cd.differentiable (by simp) z)]
  exact (hFw_bij (T z) (hMaps hz)).comp (hT_bij z)

/-- **Contact-Segment Convexity, Radius Enclosure & Exact Full-Fiber `v6StepDKbB` Iff**:
For ANY invertible `2×2` matrix `A` (`d := swBBPush03Det2 A ≠ 0`), proves:
1. `Convex ℝ (swBBPush06GenContactSet A c θ)`,
2. `∀ u ∈ swBBPush06GenContactSet A c θ, ‖u - c‖ ≤ √((1 - sin² θ) * (A₀₀² + A₀₁²)) / |d|`,
3. exact full-`ClosedD2` `v6StepDKbB Qv` iff on `swBBPush06GenAffineBox A c`. -/
theorem swBBPush06_genAffineWall_contactSet_convex_and_radius
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e : ℝ} (A : Fin 2 → Fin 2 → ℝ) (c : Euc 2)
    (hθ : |θ| ≤ 3 / 4) (he : |e| ≤ 1 / 4) (hdet : swBBPush03Det2 A ≠ 0) :
    Convex ℝ (swBBPush06GenContactSet A c θ) ∧
    (∀ u ∈ swBBPush06GenContactSet A c θ,
      ‖u - c‖ ≤ Real.sqrt ((1 - Real.sin θ ^ 2) * (A 0 0 ^ 2 + A 0 1 ^ 2)) / |swBBPush03Det2 A|) ∧
    (∀ (u : Euc 2) (n : ClosedD2),
      euc2ProdToEuc4 (u, 0) ∈ swBBPush06GenAffineBox A c →
      (swBBPush06GenAffineWall Qv l_y θ θ₀ e A c (euc2ProdToEuc4 (u, n.1)) ∈ v6StepDKbB Qv ↔
        u ∈ swBBPush06GenContactSet A c θ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv a b ha hb hab
    let x : Euc 2 := a • u + b • v
    have hx0 : x 0 - c 0 = a * (u 0 - c 0) + b * (v 0 - c 0) := by
      dsimp only [x]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination c 0 * hab
    have hx1 : x 1 - c 1 = a * (u 1 - c 1) + b * (v 1 - c 1) := by
      dsimp only [x]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination c 1 * hab
    refine ⟨?_, ?_⟩
    · change A 0 0 * (x 0 - c 0) + A 0 1 * (x 1 - c 1) = 0
      rw [hx0, hx1]; linear_combination a * hu.1 + b * hv.1
    · change (A 1 0 * (x 0 - c 0) + A 1 1 * (x 1 - c 1)) ^ 2 + Real.sin θ ^ 2 ≤ 1
      let wu : ℝ := A 1 0 * (u 0 - c 0) + A 1 1 * (u 1 - c 1)
      let wv : ℝ := A 1 0 * (v 0 - c 0) + A 1 1 * (v 1 - c 1)
      have hwx : A 1 0 * (x 0 - c 0) + A 1 1 * (x 1 - c 1) = a * wu + b * wv := by
        rw [hx0, hx1]; dsimp only [wu, wv]; ring
      rw [hwx]
      have hsq : (a * wu + b * wv) ^ 2 ≤ a * wu ^ 2 + b * wv ^ 2 := by
        have hdiff : a * wu ^ 2 + b * wv ^ 2 - (a * wu + b * wv) ^ 2 = a * b * (wu - wv) ^ 2 := by
          linear_combination -(a * wu ^ 2 + b * wv ^ 2) * hab
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (wu - wv))]
      have h1 : wu ^ 2 + Real.sin θ ^ 2 ≤ 1 := hu.2
      have h2 : wv ^ 2 + Real.sin θ ^ 2 ≤ 1 := hv.2
      nlinarith
  · intro u hu
    let d : ℝ := swBBPush03Det2 A
    let w : ℝ := A 1 0 * (u 0 - c 0) + A 1 1 * (u 1 - c 1)
    have h0 : A 0 0 * (u 0 - c 0) + A 0 1 * (u 1 - c 1) = 0 := hu.1
    have hd0 : d * (u 0 - c 0) = -(A 0 1 * w) := by
      dsimp only [d, swBBPush03Det2, w]; linear_combination A 1 1 * h0
    have hd1 : d * (u 1 - c 1) = A 0 0 * w := by
      dsimp only [d, swBBPush03Det2, w]; linear_combination -A 1 0 * h0
    have hnorm_sq : ‖u - c‖ ^ 2 = (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hprod_sq : (|d| * ‖u - c‖) ^ 2 ≤ (1 - Real.sin θ ^ 2) * (A 0 0 ^ 2 + A 0 1 ^ 2) := by
      have hEq : (|d| * ‖u - c‖) ^ 2 = w ^ 2 * (A 0 0 ^ 2 + A 0 1 ^ 2) := by
        calc (|d| * ‖u - c‖) ^ 2 = d ^ 2 * ‖u - c‖ ^ 2 := by rw [mul_pow, sq_abs]
          _ = (d * (u 0 - c 0)) ^ 2 + (d * (u 1 - c 1)) ^ 2 := by rw [hnorm_sq]; ring
          _ = (-(A 0 1 * w)) ^ 2 + (A 0 0 * w) ^ 2 := by rw [hd0, hd1]
          _ = w ^ 2 * (A 0 0 ^ 2 + A 0 1 ^ 2) := by ring
      rw [hEq]
      have hw2 : w ^ 2 ≤ 1 - Real.sin θ ^ 2 := by linarith [hu.2]
      exact mul_le_mul_of_nonneg_right hw2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hle : |d| * ‖u - c‖ ≤ Real.sqrt ((1 - Real.sin θ ^ 2) * (A 0 0 ^ 2 + A 0 1 ^ 2)) := by
      rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg d) (norm_nonneg (u - c)))]
      exact Real.sqrt_le_sqrt hprod_sq
    exact (le_div_iff₀ (abs_pos.mpr hdet)).mpr (by rw [mul_comm]; exact hle)
  · intro u n hbox
    have heq : swBBPush06GenAffineWall Qv l_y θ θ₀ e A c (euc2ProdToEuc4 (u, n.1)) =
        swCaseAAltRealWallChart Qv l_y θ θ₀ e
          (WithLp.toLp 2 ![1 + A 0 0 * (u 0 - c 0) + A 0 1 * (u 1 - c 1),
                           A 1 0 * (u 0 - c 0) + A 1 1 * (u 1 - c 1), n.1 0, n.1 1]) := by
      unfold swBBPush06GenAffineWall; congr 1
    have hru_pos : 0 < 1 + A 0 0 * (u 0 - c 0) + A 0 1 * (u 1 - c 1) := hbox.1
    have hru_le : 1 + A 0 0 * (u 0 - c 0) + A 0 1 * (u 1 - c 1) ≤ 3 / 2 := hbox.2.1.le
    have hw_le : |A 1 0 * (u 0 - c 0) + A 1 1 * (u 1 - c 1)| ≤ 2 := hbox.2.2.1.le
    rw [heq, swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y
      (θ₀ := θ₀) hθ he hru_pos hru_le hw_le n]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

end GenAffineRealWall

/-! ## Section 2: Exact Plug-and-Play Fit for `SwV3BGlue_04` Two-Patch Fingers -/

section Glue04TwoPatchFit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_c : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_c) K ι}

/-- Exact `2×2` affine matrix for the top (`s_top = true`) and bottom (`s_top = false`) patches of
`SwV3BGlue_04.swV3BGlue04_realWall_twoPatch_finger_diffeo` at arbitrary source scale `ρ₀ > 0`. -/
def swBBPush06Glue04Mat (s_top : Bool) (θ_y θ_s η ρ₀ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => (if s_top then -(8 * η / 3) else 8 * η / 3) / ρ₀
    | ⟨1, _⟩, ⟨0, _⟩ => (4 * (Real.cos θ_s / Real.cos θ_y)) / ρ₀
    | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- **Exact `SwV3BGlue_04` Two-Patch Generalized-Affine Fit (`swBBPush06_glue04_twoPatch_genAffine_fit`)**:
For BOTH patches (`s_top = true/false`) of `SwV3BGlue_04.swV3BGlue04_realWall_twoPatch_finger_diffeo`
at ANY source scaling `ρ₀ > 0` and center `c_s : Euc 2`, certifies ALL `swBBPush06GenAffineWall`
hypotheses (`|θ_s| ≤ 3/4`, `det ≠ 0`, `r_wall = 17/64 * ρ₀ < R_mid = 19/64 * ρ₀ < R_out = 5/16 * ρ₀`,
strict contact-segment enclosure `< r_wall`, full `swBBPush06GenAffineBox` fit on `‖u - c_s‖ < R_out`,
and exact pointwise 2D-core agreement with `SwV3BGlue_04`)! -/
theorem swBBPush06_glue04_twoPatch_genAffine_fit
    (Qv : P1APreparedStage3Output_v5 η_c P) (l_y : Qv.Q.S.κ)
    (s_top : Bool) {θ_y θ₀ e η ρ₀ : ℝ} (c_s : Euc 2)
    (hθy : |θ_y| ≤ 5 / 8) (he : |e| ≤ 1 / 4) (hη0 : 0 < η) (hη1 : η ≤ 1 / 6) (hρ0 : 0 < ρ₀) :
    let θ_s : ℝ := if s_top then θ_y + e / 2 else θ_y - e / 2
    let A_s : Fin 2 → Fin 2 → ℝ := swBBPush06Glue04Mat s_top θ_y θ_s η ρ₀
    let r_wall : ℝ := (17 / 64) * ρ₀
    let R_mid : ℝ := (19 / 64) * ρ₀
    let R_out : ℝ := (5 / 16) * ρ₀
    |θ_s| ≤ 3 / 4 ∧
    swBBPush03Det2 A_s ≠ 0 ∧
    0 < r_wall ∧ r_wall < R_mid ∧ R_mid < R_out ∧
    Real.sqrt ((1 - Real.sin θ_s ^ 2) * (A_s 0 0 ^ 2 + A_s 0 1 ^ 2)) / |swBBPush03Det2 A_s| < r_wall ∧
    (∀ u : Euc 2, ‖u - c_s‖ < R_out →
      euc2ProdToEuc4 (u, 0) ∈ swBBPush06GenAffineBox A_s c_s) ∧
    (∀ u : Euc 2,
      swBBPush06GenAffineWall Qv l_y θ_s θ₀ e A_s c_s (euc2ProdToEuc4 (u, 0)) =
        swCaseAAltRealWallChart Qv l_y θ_s θ₀ e
          (WithLp.toLp 2 ![
            1 + (if s_top then -(8 * η / 3) else 8 * η / 3) * ((u 1 - c_s 1) / ρ₀),
            (4 * ((u 0 - c_s 0) / ρ₀)) * (Real.cos θ_s / Real.cos θ_y), 0, 0])) := by
  intro θ_s A_s r_wall R_mid R_out
  have hθs : |θ_s| ≤ 3 / 4 := by
    have he2 : |e / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    dsimp only [θ_s]; cases s_top
    · exact (abs_sub θ_y (e / 2)).trans (by linarith)
    · exact (abs_add_le θ_y (e / 2)).trans (by linarith)
  have hcos_y : (3 / 4 : ℝ) < Real.cos θ_y := by
    have hsq : θ_y ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ_y]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ_y)]
  have hcos_s : (1 / 2 : ℝ) < Real.cos θ_s := by
    have hsq : θ_s ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ_s]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ_s)]
  have hcos_y_pos : 0 < Real.cos θ_y := by linarith
  have hcos_s_pos : 0 < Real.cos θ_s := by linarith
  let s_val : ℝ := if s_top then -(8 * η / 3) else 8 * η / 3
  have hs_abs : |s_val| = 8 * η / 3 := by
    dsimp only [s_val]; cases s_top <;> simp [abs_of_pos (by linarith : 0 < 8 * η / 3)]
  have hs_ne : s_val ≠ 0 := by intro h; rw [h, abs_zero] at hs_abs; linarith
  have hk_pos : 0 < 4 * (Real.cos θ_s / Real.cos θ_y) := by positivity
  have hdet_eq : swBBPush03Det2 A_s = -((s_val / ρ₀) * ((4 * (Real.cos θ_s / Real.cos θ_y)) / ρ₀)) := by
    unfold swBBPush03Det2; dsimp only [A_s, swBBPush06Glue04Mat, s_val]; ring
  have hdet_ne : swBBPush03Det2 A_s ≠ 0 := by
    rw [hdet_eq, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero hs_ne hρ0.ne') (div_ne_zero hk_pos.ne' hρ0.ne')
  have hdet_abs : |swBBPush03Det2 A_s| = (|s_val| / ρ₀) * ((4 * (Real.cos θ_s / Real.cos θ_y)) / ρ₀) := by
    rw [hdet_eq, abs_neg, abs_mul, abs_div, abs_div, abs_of_pos hρ0, abs_of_pos hk_pos]
  refine ⟨hθs, hdet_ne, by dsimp only [r_wall]; linarith,
    by dsimp only [r_wall, R_mid]; linarith, by dsimp only [R_mid, R_out]; linarith, ?_, ?_, ?_⟩
  · have hrad_sq : (1 - Real.sin θ_s ^ 2) * (A_s 0 0 ^ 2 + A_s 0 1 ^ 2) =
        (Real.cos θ_s * (|s_val| / ρ₀)) ^ 2 := by
      have h1 : 1 - Real.sin θ_s ^ 2 = Real.cos θ_s ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ_s]
      have h2 : A_s 0 0 ^ 2 + A_s 0 1 ^ 2 = (|s_val| / ρ₀) ^ 2 := by
        dsimp only [A_s, swBBPush06Glue04Mat, s_val]
        rw [zero_pow (by norm_num), zero_add, div_pow, div_pow, sq_abs]
      rw [h1, h2]; ring
    rw [hrad_sq, Real.sqrt_sq (mul_nonneg hcos_s_pos.le (by positivity)), hdet_abs]
    have hsimp : Real.cos θ_s * (|s_val| / ρ₀) /
        (|s_val| / ρ₀ * (4 * (Real.cos θ_s / Real.cos θ_y) / ρ₀)) = (Real.cos θ_y / 4) * ρ₀ := by
      have h1 : |s_val| ≠ 0 := by linarith [hs_abs]
      field_simp [h1, hρ0.ne', hcos_s_pos.ne', hcos_y_pos.ne']
    rw [hsimp]
    dsimp only [r_wall]
    nlinarith [Real.cos_le_one θ_y]
  · intro u hu
    have hu0 : |u 0 - c_s 0| < (5 / 16) * ρ₀ :=
      lt_of_le_of_lt (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - c_s) 0) hu
    have hu1 : |u 1 - c_s 1| < (5 / 16) * ρ₀ :=
      lt_of_le_of_lt (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - c_s) 1) hu
    have hru_abs : |A_s 0 1 * (u 1 - c_s 1)| < 1 / 2 := by
      change |(s_val / ρ₀) * (u 1 - c_s 1)| < 1 / 2
      rw [abs_mul, abs_div, abs_of_pos hρ0, hs_abs]
      have h1 : 8 * η / 3 / ρ₀ * |u 1 - c_s 1| < 8 * η / 3 / ρ₀ * ((5 / 16) * ρ₀) :=
        mul_lt_mul_of_pos_left hu1 (by positivity)
      have h2 : 8 * η / 3 / ρ₀ * ((5 / 16) * ρ₀) = 5 * η / 6 := by field_simp [hρ0.ne']; ring
      linarith
    have hw_abs : |A_s 1 0 * (u 0 - c_s 0)| < 2 := by
      change |(4 * (Real.cos θ_s / Real.cos θ_y) / ρ₀) * (u 0 - c_s 0)| < 2
      rw [abs_mul, abs_div, abs_of_pos hk_pos, abs_of_pos hρ0]
      have h1 : 4 * (Real.cos θ_s / Real.cos θ_y) / ρ₀ * |u 0 - c_s 0| <
          4 * (Real.cos θ_s / Real.cos θ_y) / ρ₀ * ((5 / 16) * ρ₀) :=
        mul_lt_mul_of_pos_left hu0 (by positivity)
      have h2 : 4 * (Real.cos θ_s / Real.cos θ_y) / ρ₀ * ((5 / 16) * ρ₀) =
          (5 / 4) * (Real.cos θ_s / Real.cos θ_y) := by field_simp [hρ0.ne']; ring
      have hrat : Real.cos θ_s / Real.cos θ_y < 4 / 3 := by
        rw [div_lt_iff₀ hcos_y_pos]; linarith [Real.cos_le_one θ_s]
      linarith
    rcases abs_lt.mp hru_abs with ⟨hlo, hhi⟩
    have h00 : A_s 0 0 = 0 := rfl
    have h11 : A_s 1 1 = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 < 1 + A_s 0 0 * (u 0 - c_s 0) + A_s 0 1 * (u 1 - c_s 1); rw [h00, zero_mul, add_zero]; linarith
    · change 1 + A_s 0 0 * (u 0 - c_s 0) + A_s 0 1 * (u 1 - c_s 1) < 3 / 2; rw [h00, zero_mul, add_zero]; linarith
    · change |A_s 1 0 * (u 0 - c_s 0) + A_s 1 1 * (u 1 - c_s 1)| < 2; rw [h11, zero_mul, add_zero]; exact hw_abs
    · change |(0 : ℝ)| < 3 / 2; norm_num
    · change |(0 : ℝ)| < 3 / 2; norm_num
  · intro u
    unfold swBBPush06GenAffineWall
    congr 1; ext k; fin_cases k
    · change 1 + 0 * (u 0 - c_s 0) + (s_val / ρ₀) * (u 1 - c_s 1) =
        1 + s_val * ((u 1 - c_s 1) / ρ₀)
      ring
    · change (4 * (Real.cos θ_s / Real.cos θ_y) / ρ₀) * (u 0 - c_s 0) + 0 * (u 1 - c_s 1) =
        4 * ((u 0 - c_s 0) / ρ₀) * (Real.cos θ_s / Real.cos θ_y)
      ring
    · rfl
    · rfl

end Glue04TwoPatchFit

/-! ## Section 3: Master Pure-2D-Core → `V3B` + `Z_obs` + Open-Envelope `U_env` Upgrade -/

section GenAffinePure2DCoreUpgrade

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

omit [SecondCountableTopology M] in
/-- Smooth-`ρ_ext` multi-patch iteration of `SwBBPush_05.swBBPush05_reframe_of_pure2DCore_injChart`
(exposing `ContDiff ℝ ∞ ρ_ext` for downstream `Sub24_08B/08C` seam smoothing!). -/
theorem swBBPush06_iter_pure2DCore_reframe_smoothRho
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {R_bdy : ℝ} (hRb1 : R_bdy < 1)
    {wall : Set M} (hwall_cl : IsClosed wall)
    (m : ℕ)
    (c : Fin m → Euc 2) (D R_mid R_out : Fin m → ℝ)
    (hD0 : ∀ i, 0 < D i) (hDR : ∀ i, D i < R_mid i) (hRo : ∀ i, R_mid i < R_out i)
    (hR_in : ∀ i, ‖c i‖ + R_out i < R_bdy)
    (hc_disj : Pairwise fun i j : Fin m => R_out i + R_out j < ‖c i - c j‖)
    (U_wall : Fin m → Set Euc4) (F_wall : Fin m → Euc4 → M)
    (hUw_open : ∀ i, IsOpen (U_wall i))
    (hFw_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_wall i) (U_wall i))
    (hFw_bij : ∀ i, ∀ z ∈ U_wall i,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall i z) ∘ F_wall i) z))
    (hFw_inj : ∀ i, Set.InjOn (F_wall i) (U_wall i))
    (hcore_in : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i → euc2ProdToEuc4 (u, 0) ∈ U_wall i)
    (hcore_eq : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      F_wall i (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    (hwall_collar : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → C.disc.core u ∉ wall) :
    ∃ (C' : SmoothCap4D b) (sgn_n : Fin m → ℝ) (scale : Fin m → Euc 2 → ℝ) (ρ_ext : Euc 2 → ℝ),
      (∀ i, sgn_n i = 1 ∨ sgn_n i = -1) ∧
      (∀ i u, 0 < scale i u ∧ scale i u ≤ 1) ∧
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall i (euc2ProdToEuc4 (u.1,
            WithLp.toLp 2 ![sgn_n i * (scale i u.1 * v.1 0), scale i u.1 * v.1 1]))) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ (u : ClosedD2), (∀ i : Fin m, R_mid i ≤ ‖u.1 - c i‖) → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) := by
  induction m with
  | zero =>
    refine ⟨C, Fin.elim0, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0,
      contDiff_const, fun _ => ⟨zero_lt_one, le_refl 1⟩, fun _ _ => rfl, fun _ => rfl,
      fun i => i.elim0, fun i => i.elim0, fun u _ v => ⟨v, rfl⟩, fun z _ => ?_⟩
    rw [one_smul]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  | succ m ih =>
    let cs : Fin m → Fin (m + 1) := Fin.castSucc
    have hcs_inj : Function.Injective cs := Fin.castSucc_injective m
    obtain ⟨C_prev, sgn_prev, scale_prev, ρ_prev, hsgn_p, hsc_p, hρp_cd, hρp_bd, hρp_bdy,
      hcore_p, halign_p, hcol_p, hout_p, hext_p⟩ :=
      ih (c ∘ cs) (D ∘ cs) (R_mid ∘ cs) (R_out ∘ cs)
        (fun j => hD0 (cs j)) (fun j => hDR (cs j)) (fun j => hRo (cs j)) (fun j => hR_in (cs j))
        (fun j₁ j₂ hne => hc_disj (fun h => hne (hcs_inj h)))
        (U_wall ∘ cs) (F_wall ∘ cs)
        (fun j => hUw_open (cs j)) (fun j => hFw_cd (cs j)) (fun j => hFw_bij (cs j))
        (fun j => hFw_inj (cs j)) (fun j => hcore_in (cs j)) (fun j => hcore_eq (cs j))
        (fun j => hwall_collar (cs j))
    let last : Fin (m + 1) := Fin.last m
    have hj_out_last : ∀ (j : Fin m) (u : Euc 2), ‖u - c (cs j)‖ ≤ R_mid (cs j) →
        R_out last ≤ ‖u - c last‖ := by
      intro j u hu
      have hdisj := hc_disj (Fin.castSucc_ne_last j)
      have htri := norm_add_le (c (cs j) - u) (u - c last)
      rw [sub_add_sub_cancel, norm_sub_rev (c (cs j)) u] at htri
      linarith [hRo (cs j)]
    have hcore_last_eq : ∀ u : Euc 2, ‖u - c last‖ < R_out last →
        F_wall last (euc2ProdToEuc4 (u, 0)) = C_prev.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
      intro u hu
      have hu_lt1 : ‖u‖ < 1 := by
        have h1 := norm_add_le (u - c last) (c last); rw [sub_add_cancel] at h1
        linarith [hR_in last]
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
      have h1 : C_prev.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
        change C_prev.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [C_prev.disc.extMap_eq, C.disc.extMap_eq]; exact hcore_p uD
      rw [h1]; exact hcore_eq last u hu
    obtain ⟨C', sgn_last, ε_last, ρ_last, hsgn_l, hεl0, hεl1, hρl_cd, hρl_bd, hρl_bdy,
      hcore_l, halign_l, hcol_l, hout_l, hext_l⟩ :=
      swBBPush05_reframe_of_pure2DCore_injChart hL_cl C_prev
        (hD0 last) (hDR last) (hRo last) (hR_in last) hRb1
        (hUw_open last) (hFw_cd last) (hFw_bij last) (hFw_inj last)
        (hcore_in last) hcore_last_eq hwall_cl
        (fun u hu => by rw [hcore_p u]; exact hwall_collar last u hu)
    have hρl_pos : ∀ u : Euc 2, 0 < ρ_last u := fun u => lt_of_lt_of_le hεl0 (hρl_bd u).1
    let sgn' : Fin (m + 1) → ℝ := Fin.lastCases sgn_last sgn_prev
    let scale' : Fin (m + 1) → Euc 2 → ℝ :=
      Fin.lastCases (fun _ => ε_last) (fun j u => scale_prev j u * ρ_last u)
    let ρ_ext' : Euc 2 → ℝ := fun u => ρ_prev u * ρ_last u
    have hframing_out : ∀ (u : ClosedD2) (v : ClosedD2), R_out last ≤ ‖u.1 - c last‖ →
        C'.disc.framing (u, v) =
          C_prev.disc.framing (u, ⟨ρ_last u.1 • v.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρl_pos u.1).le]
            nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρl_bd u.1).2]⟩) := by
      intro u v hu
      rw [← C'.disc.extMap_eq, ← C_prev.disc.extMap_eq,
        hext_l (handleToEuc4 (u, v)) (by rw [swBBPush06_fst_handle]; exact hu),
        swBBPush06_fst_handle, swBBPush06_snd_handle]; rfl
    have hsgn' : ∀ i, sgn' i = 1 ∨ sgn' i = -1 := fun i =>
      Fin.lastCases (by simpa [sgn'] using hsgn_l) (fun j => by simpa [sgn'] using hsgn_p j) i
    have hsc' : ∀ i u, 0 < scale' i u ∧ scale' i u ≤ 1 := fun i u =>
      Fin.lastCases
        (by simpa [scale'] using And.intro hεl0 hεl1)
        (fun j => by
          simpa [scale'] using And.intro
            (mul_pos (hsc_p j u).1 (hρl_pos u))
            (by nlinarith [(hsc_p j u).1, (hsc_p j u).2, hρl_pos u, (hρl_bd u).2])) i
    refine ⟨C', sgn', scale', ρ_ext', hsgn', hsc', hρp_cd.mul hρl_cd,
      fun u => ⟨mul_pos (hρp_bd u).1 (hρl_pos u),
        by nlinarith [(hρp_bd u).1, (hρp_bd u).2, hρl_pos u, (hρl_bd u).2]⟩,
      fun u hRb => by dsimp only [ρ_ext']; rw [hρp_bdy u hRb, hρl_bdy u hRb, one_mul],
      fun u => (hcore_l u).trans (hcore_p u), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro u hu v; simpa [sgn', scale', last] using halign_l u hu v
      · intro j u hu v
        have hu_le : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j) :=
          le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) (hDR (cs j)).le
        rw [hframing_out u v (hj_out_last j u.1 hu_le), halign_p j u hu]
        simp only [sgn', scale', Fin.lastCases_castSucc, Function.comp_apply, cs]
        congr 1; ext k; fin_cases k
        · rfl
        · rfl
        · change sgn_prev j * (scale_prev j u.1 * (ρ_last u.1 • v.1) 0) =
            sgn_prev j * (scale_prev j u.1 * ρ_last u.1 * v.1 0)
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
        · change scale_prev j u.1 * (ρ_last u.1 • v.1) 1 =
            scale_prev j u.1 * ρ_last u.1 * v.1 1
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro u hu v; exact hcol_l u hu v
      · intro j u hu v
        have hu_le : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j) := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1
        rw [hframing_out u v (hj_out_last j u.1 hu_le)]
        exact hcol_p j u hu _
    · intro u hge v
      obtain ⟨v₁, hv₁⟩ := hout_l u (hge last) v
      obtain ⟨v₂, hv₂⟩ := hout_p u (fun j => hge (cs j)) v₁
      exact ⟨v₂, hv₁.trans hv₂⟩
    · intro z hge
      rw [hext_l z (hge last), hext_p _ (fun j => by rw [swBBPush06_fst]; exact hge (cs j)),
        swBBPush06_fst, swBBPush06_snd, smul_smul]

/-- **MASTER GENERALIZED-AFFINE PURE-2D-CORE → `V3B` + `Z_obs` + `U_env` PRE-PUNCTURE BASE**:
Passes `wall := v6StepDKbB Qv ∪ (Z_obs ∪ U_envᶜ)` into `swBBPush06_iter_pure2DCore_reframe_smoothRho`
across `Fin m` generalized invertible `2×2` affine real-wall patches (covering BOTH `SwV3BGlue_04`
two-patch fingers AND axis-aligned `Sub24Seal_07` / `SwP1LinkA_01` docks!), producing `C' : SmoothCap4D b`
with `ContDiff ℝ ∞ ρ_ext`, exact `C'.disc.core = C.disc.core`, exact boundary collar `R_bdy ≤ ‖u‖`,
`Disjoint (range C'.disc.framing) Z_obs`, `range C'.disc.framing ⊆ U_env`, AND all three `V3B`
pre-puncture invariants (`hOuter_pre`, full-`ClosedD2` `hFiber_pre`, `hPath_pre`)! -/
theorem swBBPush06_genAffine_pure2DCore_to_prePuncture_v3b_and_clear_base
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {Z_obs U_env : Set M} (hZ_cl : IsClosed Z_obs) (hU_open : IsOpen U_env)
    (hC_Z : Disjoint (Set.range C.disc.framing) Z_obs)
    (hC_U : Set.range C.disc.framing ⊆ U_env)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrM : ∀ i, r_wall i < R_mid i)
    (hMo : ∀ i, R_mid i < R_out i) (hoW : ∀ i, R_out i ≤ R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (A_of : Fin m → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he0_of : ∀ i, e_of i ≠ 0) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hdet_of : ∀ i, swBBPush03Det2 (A_of i) ≠ 0)
    (hbox_in : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of i) (c i))
    (hseg_strict : ∀ i,
      Real.sqrt ((1 - Real.sin (θ_of i) ^ 2) * (A_of i 0 0 ^ 2 + A_of i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of i)| < r_wall i)
    (hcore_eq : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', 0)) = C.disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ i (u' : Euc 2), u' ∈ closedBall (c i) (r_wall i) → ∀ n : ClosedD2,
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1)) ∉ Z_obs ∧
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1)) ∈ U_env)
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : SmoothCap4D b) (ρ_ext : Euc 2 → ℝ),
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      Disjoint (Set.range C'.disc.framing) Z_obs ∧
      Set.range C'.disc.framing ⊆ U_env ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  have hreg (i : Fin m) := swBBPush06_genAffineWall_regular_embedding Qv hLift hCorner_pw
    (l_of i) (θ₀ := θ₀_of i) (A_of i) (c i) (hθ_of i) (he0_of i) (he_of i) (hdet_of i)
  have hcon (i : Fin m) := swBBPush06_genAffineWall_contactSet_convex_and_radius Qv hLift hCorner_pw
    (l_of i) (θ₀ := θ₀_of i) (A_of i) (c i) (hθ_of i) (he_of i) (hdet_of i)
  let wall_tot : Set M := v6StepDKbB Qv ∪ (Z_obs ∪ U_envᶜ)
  have hwall_tot_cl : IsClosed wall_tot :=
    (bdyV2_v6StepDKbB_isClosed Qv).union (hZ_cl.union hU_open.isClosed_compl)
  have hwall_collar : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) →
      C.disc.core u ∉ wall_tot := by
    intro i u hu hmem
    rcases hmem with hv6 | (hZ | hU)
    · have hu_out : ‖u.1 - c i‖ < R_out i :=
        lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) (hMo i)
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hcore_eq' : C.disc.core u =
          swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
            (euc2ProdToEuc4 (u.1, z0.1)) := by
        have h1 : C.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = C.disc.core u :=
          C.disc.extMap_eq (u, z0)
        rw [← h1, ← hcore_eq i u.1 hu_out]
      rw [hcore_eq'] at hv6
      have hct := ((hcon i).2.2 u.1 z0 (hbox_in i u.1 hu_out)).mp hv6
      have hle := (hcon i).2.1 u.1 hct
      have hge : r_wall i ≤ ‖u.1 - c i‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.2
      linarith [hseg_strict i]
    · exact Set.disjoint_left.mp hC_Z (C.disc.range_core_subset ⟨u, rfl⟩) hZ
    · exact hU (hC_U (C.disc.range_core_subset ⟨u, rfl⟩))
  obtain ⟨C', sgn_n, scale, ρ_ext, hsgn, hsc_bd, hρ_cd, hρ_bd, hρ_bdy,
    hcore', halign', hcol', hout', hext'⟩ :=
    swBBPush06_iter_pure2DCore_reframe_smoothRho hL_cl C hRb1 hwall_tot_cl m
      c r_wall R_mid R_out hr0 hrM hMo
      (fun i => lt_of_le_of_lt (by linarith [hoW i]) ((hc_in i).trans hRsrc_lt))
      (fun i₁ i₂ hne => lt_of_le_of_lt (add_le_add (hoW i₁) (hoW i₂)) (hc_disj hne))
      (fun i => swBBPush06GenAffineBox (A_of i) (c i))
      (fun i => swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i))
      (fun i => (hreg i).1) (fun i => (hreg i).2.1) (fun i => (hreg i).2.2.1) (fun i => (hreg i).2.2.2)
      hbox_in hcore_eq hwall_collar
  let n_map : Fin m → Euc 2 → ClosedD2 → ClosedD2 := fun i u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n i) (scale i u')
      (hsgn i) (hsc_bd i u').1.le (hsc_bd i u').2).choose
  have hn_spec : ∀ i u' v,
      (n_map i u' v).1 0 = sgn_n i * (scale i u' * v.1 0) ∧
      (n_map i u' v).1 1 = scale i u' * v.1 1 := fun i u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n i) (scale i u')
      (hsgn i) (hsc_bd i u').1.le (hsc_bd i u').2).choose_spec
  have hAlign_nmap : ∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
      C'.disc.framing (u, v) =
        swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
          (euc2ProdToEuc4 (u.1, (n_map i u.1 v).1)) := by
    intro i u hu v
    rw [halign' i u hu v]
    congr 1; ext k; fin_cases k
    · rfl
    · rfl
    · simp [euc2ProdToEuc4, (hn_spec i u.1 v).1]
    · simp [euc2ProdToEuc4, (hn_spec i u.1 v).2]
  -- Full `Z_obs` clearance & `U_env` containment across EVERY `(u, v) : StandardHandle`:
  have hPoint_ZU : ∀ p : StandardHandle,
      C'.disc.framing p ∉ Z_obs ∧ C'.disc.framing p ∈ U_env := by
    rintro ⟨u, v⟩
    by_cases hmid : ∃ i : Fin m, ‖u.1 - c i‖ ≤ R_mid i
    · rcases hmid with ⟨i, hi⟩
      by_cases hin : u.1 ∈ closedBall (c i) (r_wall i)
      · rw [hAlign_nmap i u hin v]; exact hDock_clear i u.1 hin (n_map i u.1 v)
      · have hcol_mem : u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) :=
          ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,
           fun hb => hin (Metric.ball_subset_closedBall hb)⟩
        have hnw := hcol' i u hcol_mem v
        exact ⟨fun hZ => hnw (Or.inr (Or.inl hZ)),
          by_contra fun hU => hnw (Or.inr (Or.inr hU))⟩
    · push Not at hmid
      obtain ⟨v', hv'⟩ := hout' u (fun i => (hmid i).le) v
      rw [hv']
      exact ⟨Set.disjoint_left.mp hC_Z ⟨(u, v'), rfl⟩, hC_U ⟨(u, v'), rfl⟩⟩
  have hC'_Z : Disjoint (Set.range C'.disc.framing) Z_obs := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩; exact (hPoint_ZU p).1
  have hC'_U : Set.range C'.disc.framing ⊆ U_env := by
    rintro _ ⟨p, rfl⟩; exact (hPoint_ZU p).2
  -- Exact `v6StepDKbB Qv` contact characterization + all 3 `V3B` pre-puncture invariants:
  let K_bad : Fin m → Set (Euc 2) := fun i => swBBPush06GenContactSet (A_of i) (c i) (θ_of i)
  have hK_sub : ∀ i, K_bad i ⊆ closedBall (c i) (r_wall i) := fun i u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((hcon i).2.1 u hu).trans (hseg_strict i).le
  have hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, u' ∉ closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv := by
    intro u' hu'1 hu'p hu'out v
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
    by_cases hmid : ∃ i : Fin m, ‖u' - c i‖ ≤ R_mid i
    · rcases hmid with ⟨i, hi⟩
      have hcol_mem : uD.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) :=
        ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,
         fun hb => hu'out i (Metric.ball_subset_closedBall hb)⟩
      have hnw := hcol' i uD hcol_mem v
      rw [← C'.disc.extMap_eq (uD, v)] at hnw
      exact fun hv6 => hnw (Or.inl hv6)
    · push Not at hmid
      have hge : ∀ i : Fin m, R_mid i ≤ ‖u' - c i‖ := fun i => (hmid i).le
      obtain ⟨v', hv'⟩ := hout' uD hge v
      rw [← C'.disc.extMap_eq (uD, v), ← C.disc.extMap_eq (uD, v')] at hv'
      change C'.disc.extMap (handleToEuc4 (uD, v)) ∉ v6StepDKbB Qv
      rw [hv']
      exact hOutside_C u' hu'1 hu'p hge v'
  have hMem_iff : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔ ∃ i : Fin m, u' ∈ K_bad i := by
    intro u' hu'1 hu'p v
    by_cases hex : ∃ i : Fin m, u' ∈ closedBall (c i) (r_wall i)
    · rcases hex with ⟨i, hi⟩
      let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
      have hu_out : ‖u' - c i‖ < R_out i :=
        lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hi) ((hrM i).trans (hMo i))
      have hfr := hAlign_nmap i uD hi v
      rw [← C'.disc.extMap_eq (uD, v)] at hfr
      change C'.disc.extMap (handleToEuc4 (uD, v)) ∈ v6StepDKbB Qv ↔ _
      rw [hfr, (hcon i).2.2 u' (n_map i u' v) (hbox_in i u' hu_out)]
      constructor
      · intro h; exact ⟨i, h⟩
      · rintro ⟨i', hi'⟩
        by_cases hEq : i' = i
        · exact hEq ▸ hi'
        · exfalso
          have h1 : ‖u' - c i‖ ≤ r_wall i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
          have h2 : ‖u' - c i'‖ ≤ r_wall i' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hK_sub i' hi'
          have htri := norm_add_le (c i - u') (u' - c i')
          rw [sub_add_sub_cancel, norm_sub_rev (c i) u'] at htri
          linarith [hc_disj (Ne.symm hEq), hrM i, hMo i, hoW i, hrM i', hMo i', hoW i']
    · push Not at hex
      constructor
      · intro hmem; exact (hOutside_full u' hu'1 hu'p hex v hmem).elim
      · rintro ⟨i, hi⟩; exact (hex i (hK_sub i hi)).elim
  refine ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore', hext', hC'_Z, hC'_U, ?_, ?_, ?_⟩
  · intro u' v hge hlt
    have hu'p : ∀ j : Fin g, δ j ≤ ‖u' - u_p j‖ := fun j => by
      have htri := norm_add_le (u' - u_p j) (u_p j); rw [sub_add_cancel] at htri
      linarith [hu_in j]
    have hu'out : ∀ i : Fin m, u' ∉ closedBall (c i) (r_wall i) := fun i hi => by
      have h1 : ‖u' - c i‖ ≤ r_wall i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
      have htri := norm_add_le (u' - c i) (c i); rw [sub_add_cancel] at htri
      linarith [hc_in i, hrM i, hMo i, hoW i]
    exact hOutside_full u' hlt hu'p hu'out v
  · intro u' hu'1 hu'p v
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    rw [hMem_iff u' hu'1 hu'p v, show (0 : Euc 2) = z0.1 from rfl, hMem_iff u' hu'1 hu'p z0]
  · intro u₀' u₁' h0lt h1lt h0p h1p h0ok h1ok
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have h0nb : ∀ i : Fin m, u₀' ∉ K_bad i := fun i hi =>
      h0ok ((hMem_iff u₀' h0lt (fun j => (h0p j).le) z0).mpr ⟨i, hi⟩)
    have h1nb : ∀ i : Fin m, u₁' ∉ K_bad i := fun i hi =>
      h1ok ((hMem_iff u₁' h1lt (fun j => (h1p j).le) z0).mpr ⟨i, hi⟩)
    obtain ⟨β, hβ0, hβ1, hβok⟩ :=
      sub24Seal_puncturedDisk_path_avoiding_convex_patches
        u_p δ hδ0 (fun j => (hu_in j).trans (hRsrc_lt.trans hRb1)) hu_disj
        c r_wall R_wall hr0 (fun i => (hrM i).trans ((hMo i).trans_le (hoW i)))
        (fun i => (hc_in i).trans (hRsrc_lt.trans hRb1)) hc_disj hc_avoid_u
        K_bad (fun i => (hcon i).1) hK_sub h0lt h1lt h0p h1p h0nb h1nb
    refine ⟨β, hβ0, hβ1, fun s => ⟨(hβok s).1, (hβok s).2.1, fun hmem => ?_⟩⟩
    obtain ⟨i, hi⟩ := (hMem_iff (β s) (hβok s).1 (fun j => ((hβok s).2.1 j).le) z0).mp hmem
    exact (hβok s).2.2 i hi

end GenAffinePure2DCoreUpgrade

/-! ## Section 4: Actual `.parallelTorus` Branch `SwV3BSub32P1Good` Pre-Puncture Base Closure -/

section ActualParBranchP1Base

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Exact closed union of ALL 6 per-branch `SwV3BSub32P1Good` obstacle sets for branch `x`:
foreign Stage-1 thickenings, `s2bLocalFillGropeUnion S1`, own outer collar closed half,
foreign outer collars, ALL `swarmRound2ExactDualCore`, and ALL arched crescents. -/
def swBBPush06ParBranchP1Obs
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
  (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) ∪
  s2bLocalFillGropeUnion S1 ∪
  ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
  (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
  extra05E_crescentUnion Qv

/-- `swBBPush06ParBranchP1Obs sep x` is ALWAYS closed! -/
theorem swBBPush06_actualParBranch_P1Obs_isClosed
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    IsClosed (swBBPush06ParBranchP1Obs sep x) := by
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn_cpt : IsCompact outerCollarAnnulus :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  have h1 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) :=
    ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  have h2 : IsClosed (s2bLocalFillGropeUnion S1) := s2bLocalFillGropeUnion_isClosed S1
  have h3 : IsClosed ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) :=
    (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed
  have h4 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
    (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed
  have h5 : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    have hEq : (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) =
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      ext y; simp only [mem_union, mem_iUnion]
      constructor
      · rintro ⟨m, hE⟩
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hE
        rcases hE with hNS | ⟨u, _, rfl⟩
        · exact Or.inr ⟨m, hNS⟩
        · exact Or.inl ⟨m, u, rfl⟩
      · rintro (⟨m, u, rfl⟩ | ⟨m, hNS⟩)
        · exact ⟨m, Or.inr ⟨u, rfl⟩⟩
        · refine ⟨m, ?_⟩
          rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
          exact Or.inl hNS
    rw [hEq]
    have hMB_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
      ((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
    exact hMB_cl.union (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have h6 : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  exact ((((h1.union h2).union h3).union h4).union h5).union h6

/-- **Actual `.parallelTorus` Branch `SwV3BSub32P1Good` Pre-Puncture Base Closure**:
Upgrades ANY pure-2D-core generalized-affine pushed cap `C : SmoothCap4D (extra05E_sub25_parBdry x)`
(whether from `SwV3BGlue_04` two-patch fingers OR `Sub24Seal_07` / `SwMultiGlue_03` / `SwP1LinkA_01`
docks!) to `C' : SmoothCap4D (extra05E_sub25_parBdry x)` carrying:
- `ContDiff ℝ ∞ ρ_ext`, exact `C'.disc.core = C.disc.core`, exact boundary collar `R_bdy ≤ ‖u‖`,
- ALL 6 per-branch `SwV3BSub32P1Good` obstacle disjointnesses + `Z_extra` + `U_env` +
  `HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range C'.disc.framing)`,
- ALL THREE `V3B` pre-puncture invariants (`hOuter_pre`, full-`ClosedD2` `hFiber_pre`, `hPath_pre`)! -/
theorem swBBPush06_actualParBranch_pure2DCore_to_P1Base
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x))
    {Z_extra U_env : Set M} (hZ_cl : IsClosed Z_extra) (hU_open : IsOpen U_env)
    (hU_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) U_env)
    (hC_P1 : Disjoint (Set.range C.disc.framing) (swBBPush06ParBranchP1Obs sep x ∪ Z_extra))
    (hC_U : Set.range C.disc.framing ⊆ U_env)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrM : ∀ i, r_wall i < R_mid i)
    (hMo : ∀ i, R_mid i < R_out i) (hoW : ∀ i, R_out i ≤ R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (A_of : Fin m → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he0_of : ∀ i, e_of i ≠ 0) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hdet_of : ∀ i, swBBPush03Det2 (A_of i) ≠ 0)
    (hbox_in : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of i) (c i))
    (hseg_strict : ∀ i,
      Real.sqrt ((1 - Real.sin (θ_of i) ^ 2) * (A_of i 0 0 ^ 2 + A_of i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of i)| < r_wall i)
    (hcore_eq : ∀ i (u' : Euc 2), ‖u' - c i‖ < R_out i →
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', 0)) = C.disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ i (u' : Euc 2), u' ∈ closedBall (c i) (r_wall i) → ∀ n : ClosedD2,
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1)) ∉ (swBBPush06ParBranchP1Obs sep x ∪ Z_extra) ∧
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1)) ∈ U_env)
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : SmoothCap4D (extra05E_sub25_parBdry x)) (ρ_ext : Euc 2 → ℝ),
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      Set.range C'.disc.framing ⊆ U_env ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C'.disc.framing) ∧
      Disjoint (Set.range C'.disc.framing) Z_extra ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (Set.range C'.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (Set.range C'.disc.framing) (s2bLocalFillGropeUnion S1) ∧
      Disjoint (Set.range C'.disc.framing) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (Set.range C'.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.framing) ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  obtain ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore', hext', hDisj, hSubU, hOuter, hFiber, hPath⟩ :=
    swBBPush06_genAffine_pure2DCore_to_prePuncture_v3b_and_clear_base Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint Qv.Q.S.isClosed_obstacleW C
      ((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x).union hZ_cl) hU_open hC_P1 hC_U
      hRsrc_lt hRb1 u_p δ hδ0 hu_in hu_disj c r_wall R_mid R_out R_wall
      hr0 hrM hMo hoW hc_in hc_disj hc_avoid_u
      l_of θ_of θ₀_of e_of A_of hθ_of he0_of he_of hdet_of
      hbox_in hseg_strict hcore_eq hDock_clear hOutside_C
  have hP1 : Disjoint (Set.range C'.disc.framing) (swBBPush06ParBranchP1Obs sep x) :=
    hDisj.mono_right subset_union_left
  refine ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore', hext', hSubU, hU_diam.mono hSubU,
    hDisj.mono_right subset_union_right, ?_, ?_, ?_, ?_, ?_, ?_, hOuter, hFiber, hPath⟩
  · intro l hxl
    exact hP1.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ x.1} =>
      (S1.T q.1).stage.toThickened.thickening) ⟨l, hxl.symm⟩).trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))))
  · exact hP1.mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  · exact hP1.mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans subset_union_left)))
  · intro l hxl
    exact hP1.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ x.1} =>
      Set.range (Qv.Q.S.outerCollar q.1).collarMap) ⟨l, hxl.symm⟩).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  · intro m
    exact hP1.mono_right ((Set.subset_iUnion (fun q : Qv.Q.S.κ =>
      SwarmV5.swarmRound2ExactDualCore Qv q (sep.M_B1 q)) m).trans
      (subset_union_right.trans subset_union_left))
  · intro m
    exact hP1.mono_right ((Set.subset_iUnion (fun q : Qv.Q.S.κ =>
      (Qv.Q.cornerChart q).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans subset_union_right)

end ActualParBranchP1Base

#print axioms swBBPush06_genAffineWall_regular_embedding
#print axioms swBBPush06_genAffineWall_contactSet_convex_and_radius
#print axioms swBBPush06_glue04_twoPatch_genAffine_fit
#print axioms swBBPush06_iter_pure2DCore_reframe_smoothRho
#print axioms swBBPush06_genAffine_pure2DCore_to_prePuncture_v3b_and_clear_base
#print axioms swBBPush06_actualParBranch_P1Obs_isClosed
#print axioms swBBPush06_actualParBranch_pure2DCore_to_P1Base

end Poincare4DModern.Core
