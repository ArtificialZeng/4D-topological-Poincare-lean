/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Pre-Puncture Real-Chart Signed-Wall Stage & Height-1 Grope Builder (`SwAlphaBody_03`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_03_PrePunctureRealChartV3BStage4D`)

Zero-overlap upstream bridge connecting **ALREADY-COMPILED** `SwCaseAAlt_05` (real corner-chart
signed-wall `ClosedD2` `hFiber_iff`), `Sub24Seal_03` (convex multi-crossing path gluing),
`Sub24_07B` (outer-annulus `ofMultiPuncturedBase` fixing `{3/4 ≤ ‖u‖}`), and `SwRootWire_04` /
`CdxAstraV3B_01B5` (`CdxAstraV3BStagePaths` → untouched frozen `Poincare4DModern.Core.hP1A_v3`):

Solves the exact pre-reparam → post-reparam seam: `Sub24_07B`'s puncture-moving diffeomorphism `ψ`
distorts straight interior wall segments on `C'`, so `SwCaseAAlt_05` real-chart patches must be
certified **PRE-REPARAM** (together with all `g` flank punctures) and then transported through `ψ`!

1. `swAlphaBody03_vseg_convex`, `swAlphaBody03_vseg_sub_closedBall`, and
   `swAlphaBody03_twoFlankPunctures_clear_wallRoom`:
   Convexity and closed-ball enclosure of every real-chart signed-wall vertical segment `W_i`,
   plus explicit separation of `closedBall (c i) (R_wall i)` from the two B-partner flank punctures
   `c i ± (0, y_flank)` whenever `a_i + δ_flank < y_flank`.
2. `swAlphaBody03_prePuncture_realChart_v3b_base`:
   From pre-reparam `SwCaseAAlt_05.swCaseAAltRealWallChart` patches on `m` pairwise-disjoint rooms
   strictly off `g` punctures inside `ball 0 R_src` (`R_src < 1`), automatically proves ALL THREE
   pre-reparam base obligations (`hOuter_pre`, full `ClosedD2` `hFiber_pre`, and `hPath_pre` across
   all `g` punctures + `m` wall segments — **ZERO `hExit` or `hPath` obligation left to caller!**).
3. `swAlphaBody03_realChart_ofMultiPuncturedBase_stagePaths`:
   Builds literal `S : SmoothModelSurfaceStage4D b` via compiled `Sub24_07B` at ANY
   `1/4 < R_out ≤ 3/4` from ANY `0 < R_src < 1`, outputting BOTH `Sub24V3BStageClearAt` AND
   compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths S (v6StepDKbB Qv)`.
4. `swAlphaBody03_realChart_height1Grope_stagePaths`:
   Attaches any valid top-cap pair `(CA, CB)` to produce a literal height-1 `G : SmoothModelGrope4D b 1`
   preserving exact `bodyCarrier`, `openCapsCarrier`, `G.bodyCarrier ∩ S_lower = Set.range b.map`,
   `doublePoints.Finite`, `CdxUltra25TopCapGood`, AND literal `CdxAstraV3BStagePaths G.stage (v6StepDKbB Qv)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Real-Chart Signed-Wall Segment Convexity & Two-Flank Puncture Separation -/

section SignedWallSegment

/-- Closed vertical wall-crossing segment `{u : Euc 2 | u 0 = c 0 ∧ |u 1 - c 1| ≤ a}`. -/
def swAlphaBody03VSeg (c : Euc 2) (a : ℝ) : Set (Euc 2) :=
  {u : Euc 2 | u 0 = c 0 ∧ |u 1 - c 1| ≤ a}

/-- Every signed-wall crossing segment is convex in `Euc 2`. -/
theorem swAlphaBody03_vseg_convex (c : Euc 2) (a : ℝ) :
    Convex ℝ (swAlphaBody03VSeg c a) := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_, ?_⟩
  · change s * x 0 + t * y 0 = c 0
    rw [hx.1, hy.1]; calc s * c 0 + t * c 0 = (s + t) * c 0 := by ring
      _ = c 0 := by rw [hst, one_mul]
  · change |s * x 1 + t * y 1 - c 1| ≤ a
    have hEq : s * x 1 + t * y 1 - c 1 = s * (x 1 - c 1) + t * (y 1 - c 1) := by
      calc s * x 1 + t * y 1 - c 1 = s * x 1 + t * y 1 - (s + t) * c 1 := by rw [hst, one_mul]
        _ = s * (x 1 - c 1) + t * (y 1 - c 1) := by ring
    rw [hEq]
    calc |s * (x 1 - c 1) + t * (y 1 - c 1)|
        ≤ |s * (x 1 - c 1)| + |t * (y 1 - c 1)| := abs_add_le _ _
      _ = s * |x 1 - c 1| + t * |y 1 - c 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * a + t * a := add_le_add (mul_le_mul_of_nonneg_left hx.2 hs)
          (mul_le_mul_of_nonneg_left hy.2 ht)
      _ = a := by calc s * a + t * a = (s + t) * a := by ring
          _ = a := by rw [hst, one_mul]

/-- Every signed-wall segment `swAlphaBody03VSeg c a` lies inside `closedBall c r` for `a ≤ r`. -/
theorem swAlphaBody03_vseg_sub_closedBall (c : Euc 2) {a r : ℝ} (har : a ≤ r) :
    swAlphaBody03VSeg c a ⊆ Metric.closedBall c r := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hr0 : 0 ≤ r := (abs_nonneg (u 1 - c 1)).trans (hu.2.trans har)
  have hsq : ‖u - c‖ ^ 2 = |u 1 - c 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hu.1, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      Real.norm_eq_abs]
  have hle : |u 1 - c 1| ≤ r := hu.2.trans har
  nlinarith [norm_nonneg (u - c), abs_nonneg (u 1 - c 1), hsq, hle, hr0]

/-- **Two-Flank Puncture Room Separation**:
For ANY B-partner 2-hit crossing patch centered at `c` with wall half-length `a ≥ 0` and TWO flank
punctures `p_± = c ± (0, y_flank)` of radius `δ_flank > 0` strictly off the wall (`a + δ_flank < y_flank`),
explicitly produces `0 < r_wall < R_wall` enclosing `swAlphaBody03VSeg c a` inside `closedBall c r_wall`
while strictly clearing BOTH flank puncture balls (`R_wall + δ_flank < ‖c - p_±‖`)! -/
theorem swAlphaBody03_twoFlankPunctures_clear_wallRoom
    (c : Euc 2) {a y_flank δ_flank : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ_flank)
    (hgap : a + δ_flank < y_flank) :
    let p_neg : Euc 2 := c - WithLp.toLp 2 ![(0 : ℝ), y_flank]
    let p_pos : Euc 2 := c + WithLp.toLp 2 ![(0 : ℝ), y_flank]
    ∃ r_wall R_wall : ℝ,
      0 < r_wall ∧ a < r_wall ∧ r_wall < R_wall ∧ R_wall < y_flank - δ_flank ∧
      swAlphaBody03VSeg c a ⊆ Metric.closedBall c r_wall ∧
      R_wall + δ_flank < ‖c - p_neg‖ ∧ R_wall + δ_flank < ‖c - p_pos‖ := by
  intro p_neg p_pos
  let r_wall : ℝ := (a + (y_flank - δ_flank)) / 2
  let R_wall : ℝ := (r_wall + (y_flank - δ_flank)) / 2
  have hy0 : 0 < y_flank := by linarith
  have hvec_norm : ‖(WithLp.toLp 2 ![(0 : ℝ), y_flank] : Euc 2)‖ = y_flank := by
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), y_flank] : Euc 2)‖ ^ 2 = y_flank ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), y_flank] : Euc 2)]
  have hdist_neg : ‖c - p_neg‖ = y_flank := by
    dsimp only [p_neg]; rw [sub_sub_cancel]; exact hvec_norm
  have hdist_pos : ‖c - p_pos‖ = y_flank := by
    dsimp only [p_pos]; rw [sub_add_cancel_left, norm_neg]; exact hvec_norm
  refine ⟨r_wall, R_wall, by dsimp [r_wall]; linarith, by dsimp [r_wall]; linarith,
    by dsimp [r_wall, R_wall]; linarith, by dsimp [r_wall, R_wall]; linarith,
    swAlphaBody03_vseg_sub_closedBall c (by dsimp [r_wall]; linarith),
    by rw [hdist_neg]; dsimp [r_wall, R_wall]; linarith,
    by rw [hdist_pos]; dsimp [r_wall, R_wall]; linarith⟩

/-- Algebraic equivalence between the affine real-chart signed-wall condition and `swAlphaBody03VSeg`. -/
lemma swAlphaBody03_affineWall_iff_vseg
    (c : Euc 2) {θ s_r s_w : ℝ} (hsr0 : 0 < s_r) (hsw0 : 0 < s_w) (u : Euc 2) :
    (1 + s_r * (u 0 - c 0) = 1 ∧ (s_w * (u 1 - c 1)) ^ 2 + Real.sin θ ^ 2 ≤ 1) ↔
      u ∈ swAlphaBody03VSeg c (Real.sqrt (1 - Real.sin θ ^ 2) / s_w) := by
  have h1sub : 0 ≤ 1 - Real.sin θ ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ)]
  constructor
  · rintro ⟨hr1, hsq⟩
    have hu0 : u 0 = c 0 := by
      have h0 : s_r * (u 0 - c 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hsr0.ne')
    have habs : |u 1 - c 1| ≤ Real.sqrt (1 - Real.sin θ ^ 2) / s_w := by
      rw [le_div_iff₀ hsw0]
      have hmul : (|u 1 - c 1| * s_w) ^ 2 ≤ 1 - Real.sin θ ^ 2 := by
        have hEq : (|u 1 - c 1| * s_w) ^ 2 = (s_w * (u 1 - c 1)) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        linarith
      calc |u 1 - c 1| * s_w
          = Real.sqrt ((|u 1 - c 1| * s_w) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (abs_nonneg _) hsw0.le)).symm
        _ ≤ Real.sqrt (1 - Real.sin θ ^ 2) := Real.sqrt_le_sqrt hmul
    exact ⟨hu0, habs⟩
  · rintro ⟨hu0, habs⟩
    refine ⟨by rw [hu0, sub_self, mul_zero, add_zero], ?_⟩
    have hmul : |u 1 - c 1| * s_w ≤ Real.sqrt (1 - Real.sin θ ^ 2) :=
      (le_div_iff₀ hsw0).mp habs
    have hsq : (|u 1 - c 1| * s_w) ^ 2 ≤ 1 - Real.sin θ ^ 2 := by
      have hnn := mul_nonneg (abs_nonneg (u 1 - c 1)) hsw0.le
      calc (|u 1 - c 1| * s_w) ^ 2
          ≤ Real.sqrt (1 - Real.sin θ ^ 2) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - Real.sin θ ^ 2)]
        _ = 1 - Real.sin θ ^ 2 := Real.sq_sqrt h1sub
    have hEq : (s_w * (u 1 - c 1)) ^ 2 = (|u 1 - c 1| * s_w) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    linarith

end SignedWallSegment

/-! ## Section 2: Pre-Puncture Real-Chart Signed-Wall `V3B` Base & Stage Builders -/

section PrePunctureRealChartV3B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Pre-Puncture Real-Chart Signed-Wall `V3B` Base Certification**:
Given ANY pre-reparam map `F : Euc4 → M`, `g` punctures `(u, δ)` strictly inside `ball 0 R_src`,
and `m` pairwise-disjoint real-chart affine `SwCaseAAlt_05` signed-wall rooms `(c i, r_wall i, R_wall i)`
strictly inside `ball 0 R_src` and disjoint from all `g` puncture balls (`R_wall i + δ j < ‖c i - u j‖`),
UNCONDITIONALLY proves all three pre-reparam `Sub24_07B` base conditions (`hOuter_pre` on
`R_src ≤ ‖u'‖ < 1`, full `ClosedD2` `hFiber_pre`, and `hPath_pre` across all `g` punctures + `m`
wall segments) with **ZERO `hExit` or `hPath` obligation**! -/
theorem swAlphaBody03_prePuncture_realChart_v3b_base
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (F : Euc4 → M)
    {g m : ℕ} {R_src : ℝ} (hRsrc1 : R_src < 1)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (c : Fin m → Euc 2) (r_wall R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrR : ∀ i, r_wall i < R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, 0 < s_r i) (hsw0 : ∀ i, 0 < s_w i)
    (hru_pos : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → 0 < 1 + s_r i * (u' 0 - c i 0))
    (hru_le : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2)
    (hw_le : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → |s_w i * (u' 1 - c i 1)| ≤ 2)
    (hseg_fit : ∀ i, Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i ≤ r_wall i)
    (n_map : Fin m → Euc 2 → ClosedD2 → ClosedD2)
    (hPatch_eq : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u' 0 - c i 0), s_w i * (u' 1 - c i 1),
            (n_map i u' v).1 0, (n_map i u' v).1 1]))
    (hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      (∀ i : Fin m, u' ∉ Metric.closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      F (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
    (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2,
        F (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
          F (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
    (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u j‖) → (∀ j : Fin g, δ j < ‖u₁' - u j‖) →
      F (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
      F (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          F (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  let a : Fin m → ℝ := fun i => Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i
  let K_bad : Fin m → Set (Euc 2) := fun i => swAlphaBody03VSeg (c i) (a i)
  have hK_sub : ∀ i, K_bad i ⊆ Metric.closedBall (c i) (r_wall i) := fun i =>
    swAlphaBody03_vseg_sub_closedBall (c i) (hseg_fit i)
  have hMem_iff : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2,
        F (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔ ∃ i : Fin m, u' ∈ K_bad i := by
    intro u' hu'1 hu'p v
    by_cases hex : ∃ i : Fin m, u' ∈ Metric.closedBall (c i) (r_wall i)
    · rcases hex with ⟨i, hi⟩
      rw [hPatch_eq i u' hi v,
        swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i) (he_of i) (hru_pos i u' hi) (hru_le i u' hi) (hw_le i u' hi) (n_map i u' v),
        swAlphaBody03_affineWall_iff_vseg (c i) (hsr0 i) (hsw0 i) u']
      constructor
      · intro h; exact ⟨i, h⟩
      · rintro ⟨i', hi'⟩
        by_cases hEq : i' = i
        · exact hEq ▸ hi'
        · exfalso
          have h1 : ‖u' - c i‖ ≤ r_wall i := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hi
          have h2 : ‖u' - c i'‖ ≤ r_wall i' := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hK_sub i' hi'
          have htri := norm_add_le (c i - u') (u' - c i')
          rw [sub_add_sub_cancel, norm_sub_rev (c i) u'] at htri
          linarith [hc_disj (Ne.symm hEq), hrR i, hrR i']
    · push Not at hex
      constructor
      · intro hmem; exact (hOutside_full u' hu'1 hu'p hex v hmem).elim
      · rintro ⟨i, hi⟩; exact (hex i (hK_sub i hi)).elim
  refine ⟨?_, ?_, ?_⟩
  · intro u' v hge hlt
    have hu'p : ∀ j : Fin g, δ j ≤ ‖u' - u j‖ := fun j => by
      have htri := norm_add_le (u' - u j) (u j)
      rw [sub_add_cancel] at htri
      linarith [hu_in j]
    have hu'out : ∀ i : Fin m, u' ∉ Metric.closedBall (c i) (r_wall i) := fun i hi => by
      have h1 : ‖u' - c i‖ ≤ r_wall i := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hi
      have htri := norm_add_le (u' - c i) (c i)
      rw [sub_add_cancel] at htri
      linarith [hc_in i, hrR i]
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
        u δ hδ0 (fun j => (hu_in j).trans hRsrc1) hu_disj
        c r_wall R_wall hr0 hrR (fun i => (hc_in i).trans hRsrc1) hc_disj hc_avoid_u
        K_bad (fun i => swAlphaBody03_vseg_convex (c i) (a i)) hK_sub
        h0lt h1lt h0p h1p h0nb h1nb
    refine ⟨β, hβ0, hβ1, fun s => ⟨(hβok s).1, (hβok s).2.1, fun hmem => ?_⟩⟩
    obtain ⟨i, hi⟩ := (hMem_iff (β s) (hβok s).1 (fun j => ((hβok s).2.1 j).le) z0).mp hmem
    exact (hβok s).2.2 i hi

/-- **Pre-Puncture Real-Chart Signed-Wall `ofMultiPuncturedBase` → `CdxAstraV3BStagePaths`**:
Directly constructs `S : SmoothModelSurfaceStage4D b` via compiled
`Sub24_07B.sub24_07B_ofMultiPuncturedBase_outerAnnulus` at ANY `1/4 < R_out ≤ 3/4` from ANY
`0 < R_src < 1`, returning exact thickening/basis identities together with BOTH
`Sub24V3BStageClearAt S R_out (v6StepDKbB Qv)` AND compiled
`CdxAstraV3B_01B4.CdxAstraV3BStagePaths S (v6StepDKbB Qv)`! -/
theorem swAlphaBody03_realChart_ofMultiPuncturedBase_stagePaths
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {g m : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout_le : R_out ≤ 3 / 4)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) K')
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K')
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})))
    (hTor_clear : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (c : Fin m → Euc 2) (r_wall R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrR : ∀ i, r_wall i < R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, 0 < s_r i) (hsw0 : ∀ i, 0 < s_w i)
    (hru_pos : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → 0 < 1 + s_r i * (u' 0 - c i 0))
    (hru_le : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2)
    (hw_le : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → |s_w i * (u' 1 - c i 1)| ≤ 2)
    (hseg_fit : ∀ i, Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i ≤ r_wall i)
    (n_map : Fin m → Euc 2 → ClosedD2 → ClosedD2)
    (hPatch_eq : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u' 0 - c i 0), s_w i * (u' 1 - c i 1),
            (n_map i u' v).1 0, (n_map i u' v).1 1]))
    (hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      (∀ i : Fin m, u' ∉ Metric.closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
      Sub24V3BStageClearAt S R_out (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths S (v6StepDKbB Qv) ∧
      S.toThickened.thickening =
        F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin g) (p : attachingRegion),
        (S.toThickened.basisA (j.cast hG.symm)).map p = torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin g) (p : attachingRegion),
        (S.toThickened.basisB (j.cast hG.symm)).map p = torusMap j (torusBasisBMap p)) := by
  have hRout1 : R_out < 1 := lt_of_le_of_lt hRout_le (by norm_num)
  obtain ⟨hOuter_pre, hFiber_pre, hPath_pre⟩ :=
    swAlphaBody03_prePuncture_realChart_v3b_base Qv hLift hCorner_pw F hRsrc1 u δ hδ0 hu_in hu_disj
      c r_wall R_wall hr0 hrR hc_in hc_disj hc_avoid_u
      l_of θ_of θ₀_of e_of s_r s_w hθ_of he_of hsr0 hsw0
      hru_pos hru_le hw_le hseg_fit n_map hPatch_eq hOutside_full
  let S_sub := sub24_07B_ofMultiPuncturedBase_outerAnnulus hg hRsrc0 hRsrc1 hRout_gt hRout1
    u δ hδ0 hu_in hu_disj F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG, ψ, hψ_fix, hψ_outer, hψ_map, hBase_eq, hTor_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ :=
    S_sub.property
  have hClear : Sub24V3BStageClearAt S R_out (v6StepDKbB Qv) :=
    sub24_07B_v3bStageClear_of_outerAnnulus hg hRsrc1 hRout1 u δ hδ0 F torusMap
      S hG ψ hψ_fix hψ_outer hψ_map hBase_eq hTor_eq hTor_clear hOuter_pre hFiber_pre hPath_pre
  exact ⟨S, hG, hClear, swRootWire_stagePaths_of_sub24_07B hRout_le hClear,
    hThick_eq, hBasisA_eq, hBasisB_eq⟩

end PrePunctureRealChartV3B

/-! ## Section 3: Height-1 Grope Assembly With Real-Chart `CdxAstraV3BStagePaths` & `CdxUltra25TopCapGood` -/

section Height1RealChartGrope

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma swAlphaBody03_topCapGood_cast
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) (hC : CdxUltra25TopCapGood (sep := sep) C) :
    CdxUltra25TopCapGood (sep := sep) (SwarmV5.swarmGuideCapCastBoundary h C) := by
  subst h; exact hC

/-- **1-Call Height-1 `V3B` Grope Builder From Pre-Puncture Real-Chart Signed-Wall Cap + Top Caps**:
Combines `swAlphaBody03_realChart_ofMultiPuncturedBase_stagePaths` with arbitrary valid top caps
`(CA, CB)` to deliver a literal height-1 `G : SmoothModelGrope4D b 1` carrying:
- literal `CdxAstraV3B_01B4.CdxAstraV3BStagePaths G.stage (v6StepDKbB Qv)` AND `Sub24V3BStageClearAt`,
- exact `G.bodyCarrier`, `G.openCapsCarrier`, and `G.bodyCarrier ∩ S_lower = Set.range b.map`,
- `doublePoints.Finite` AND `CdxUltra25TopCapGood (sep := sep)` on every `G.childA i`, `G.childB i`! -/
theorem swAlphaBody03_realChart_height1Grope_stagePaths
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g m : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout_le : R_out ≤ 3 / 4)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      S_lower)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
        W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})))
    (hTor_clear : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (c : Fin m → Euc 2) (r_wall R_wall : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrR : ∀ i, r_wall i < R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, 0 < s_r i) (hsw0 : ∀ i, 0 < s_w i)
    (hru_pos : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → 0 < 1 + s_r i * (u' 0 - c i 0))
    (hru_le : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2)
    (hw_le : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → |s_w i * (u' 1 - c i 1)| ≤ 2)
    (hseg_fit : ∀ i, Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i ≤ r_wall i)
    (n_map : Fin m → Euc 2 → ClosedD2 → ClosedD2)
    (hPatch_eq : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u' 0 - c i 0), s_w i * (u' 1 - c i 1),
            (n_map i u' v).1 0, (n_map i u' v).1 1]))
    (hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      (∀ i : Fin m, u' ∉ Metric.closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
       ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
       ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j)) :
    ∃ G : SmoothModelGrope4D b 1,
      Sub24V3BStageClearAt G.stage R_out (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths G.stage (v6StepDKbB Qv) ∧
      G.bodyCarrier =
        (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
         ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) ∧
      G.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ i, (G.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childB i)) := by
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
  have hBaseEq :
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hC_K : Disjoint
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [hBaseEq]; exact C.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC_b : ∀ p : attachingRegion, C.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)
  obtain ⟨S, hG_eq, hV3B, hPaths, hThick_eq, hBasisA_eq, hBasisB_eq⟩ :=
    swAlphaBody03_realChart_ofMultiPuncturedBase_stagePaths Qv hLift hCorner_pw hg
      hRsrc0 hRsrc1 hRout_gt hRout_le u δ hδ0 hu_in hu_disj
      C.disc.extMap U_bij hUbij_open C.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
      torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
      seamParam hseam_glue hbase_inter_torus hseam_open hTor_clear
      c r_wall R_wall hr0 hrR hc_in hc_disj hc_avoid_u
      l_of θ_of θ₀_of e_of s_r s_w hθ_of he_of hsr0 hsw0
      hru_pos hru_le hw_le hseg_fit n_map hPatch_eq hOutside_full
  have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG_eq) = S.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbA_eq (j.cast hG_eq) p
    have h2 := hBasisA_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG_eq) = S.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbB_eq (j.cast hG_eq) p
    have h2 := hBasisB_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG_eq))
  let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG_eq))
  have hCA'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCA_disj (j.cast hG_eq)
  have hCB'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCB_disj (j.cast hG_eq)
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
  have hBodyEq : G.bodyCarrier =
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
       ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) := by
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    change S.toThickened.thickening = _
    rw [hThick_eq, hBaseEq]
  have hOpenEq : G.openCapsCarrier =
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
    change (⋃ j : Fin S.toThickened.genus,
          (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin S.toThickened.genus,
          (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) = _
    congr 1
    · ext y; simp only [mem_iUnion, CA', SwarmV5.swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]
    · ext y; simp only [mem_iUnion, CB', SwarmV5.swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]
  have hSeam : G.bodyCarrier ∩ S_lower = Set.range b.map := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hyB, hyS⟩
      rw [hBodyEq] at hyB
      rcases hyB with ⟨p, hp_punc, rfl⟩ | hyTor
      · by_cases hp : (p.1 : Euc 2) ∈ OpenD2
        · exact (Set.disjoint_left.mp hC_punc_lower ⟨p, ⟨hp, hp_punc⟩, rfl⟩ hyS).elim
        · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
              (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
          exact ⟨q, (C.disc.agrees_boundary q).symm⟩
      · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
        exact (Set.disjoint_left.mp (htor_lower j) hj hyS).elim
    · exact subset_inter
        (G.stage.toThickened.bdry_subset.trans (SwarmV5.swarmGuide_height1_bodyCarrier_eq G ▸ Subset.rfl))
        hb_sub
  refine ⟨G, hV3B, hPaths, hBodyEq, hOpenEq, hSeam,
    fun i => by simpa only [G, smoothModelGropeOne_of_basis_caps, CA',
      SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hCA_fin (i.cast hG_eq),
    fun i => by simpa only [G, smoothModelGropeOne_of_basis_caps, CB',
      SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hCB_fin (i.cast hG_eq),
    fun i => swAlphaBody03_topCapGood_cast (sep := sep) (hCastA i) (CA (i.cast hG_eq)) (hCA_good (i.cast hG_eq)),
    fun i => swAlphaBody03_topCapGood_cast (sep := sep) (hCastB i) (CB (i.cast hG_eq)) (hCB_good (i.cast hG_eq))⟩

end Height1RealChartGrope

#print axioms swAlphaBody03_vseg_convex
#print axioms swAlphaBody03_vseg_sub_closedBall
#print axioms swAlphaBody03_twoFlankPunctures_clear_wallRoom
#print axioms swAlphaBody03_affineWall_iff_vseg
#print axioms swAlphaBody03_prePuncture_realChart_v3b_base
#print axioms swAlphaBody03_realChart_ofMultiPuncturedBase_stagePaths
#print axioms swAlphaBody03_realChart_height1Grope_stagePaths

end Poincare4DModern.Core
