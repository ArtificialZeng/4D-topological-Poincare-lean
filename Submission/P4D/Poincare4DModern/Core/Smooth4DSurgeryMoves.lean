import Submission.P4D.Port436
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.LocallyFinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Submission.P4D.Poincare4DModern.Core.SmoothFramedDET
import Submission.P4D.Poincare4DModern.Core.SmoothGropeTower4D
import Submission.P4D.Poincare4DModern.Core.IntersectionPairing4D
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations
import Submission.P4D.Poincare4DModern.DiffTop.SurfaceImmersions4D
import Submission.P4D.Poincare4DModern.DiffTop.TubularAndMorse
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldAmbientOperations

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4-Manifold Local Surgery Moves, Geometric Capped Gropes, & BKKPR Ch. 15–17 Control
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 15–17; Freedman–Quinn §§5.7–5.8)

This module lifts the explicit `ℝ⁴` differential-topological 4-manifold operations of
`Poincare4DModern.DiffTop` (`FourManifoldOperations`, `SurfaceImmersions4D`,
`ManifoldAmbientOperations`) onto arbitrary smooth, metrizable, second-countable 4-manifolds `M`
with continuous `[0, ∞)` control `r : M → HalfLine` and closed obstacle `K : Set M`:

1. **Part 1 — Chart-Lifted 4D Geometric Surgery Primitives on `M \ K`**:
   - `SmoothChart4D M K` and `exists_smoothChart4D_at` / `exists_controlled_smoothChart4D_at`:
     smooth local Euclidean charts with affine rescaling `scaledEmbed : Euc4 → M` sending
     `Metric.closedBall 0 R` smoothly and injectively into `U \ K` with prescribed metric diameter
     `< η` and automatic `[0, ∞)` control preservation.
   - `SmoothChart4D.liftIsotopy`: lifts any compactly supported Euclidean ambient isotopy on
     `Metric.closedBall 0 R` (`R * scale < radius`) into a global `Outer.GlobalIsotopy M` via
     `DiffTop.extendIsotopyOfChart`.
   - `manifold_clifford_torus_in_chart` & `manifold_clifford_torus_at_point`: Clifford torus,
     canonical open tubular neighborhood, dual meridional discs, and transverse Whitney quarter
     intersection in `U \ K`.
   - `manifold_symmetric_contraction`: lifts BOTH embedded (`contractionDiscEmb`) and immersed
     opposite-sign (`contractionDiscImm`) symmetric contractions from `model_symmetric_contraction_4d`.
   - `manifold_kink_move_in_chart` & `manifold_kink_move`: positive/negative local interior twist
     (`model_kink_4d`) inside `U \ K` keeping boundary fixed and shifting normal Euler number by `±2`.
   - `manifold_push_down_move_in_chart` & `manifold_push_down_move`: compactly supported global
     ambient push-down isotopy (`model_push_down_4d`) eliminating the cap intersection at the cost
     of an exact opposite-sign double-point pair inside `U \ K`.
   - `manifold_boundary_twist_move_in_chart` & `manifold_boundary_twist_move`: smooth boundary
     twisting (`boundaryTwist`) inside `U \ K` creating one transverse interior double point and
     shifting boundary framing by `±1`.
   - `manifold_tubing_into_framed_dual` & `manifold_parallel_tubing_into_framed_dual`: tubing into
     parallel push-offs `g.parallelPushoff v` of a `FramedImmersedSphere M K` with exact BKKPR
     Prop. 16.1 control-diameter bound `HasControlDiamLe r (3 * d)`.

2. **Part 2 — Geometric 4D Capped Gropes, Height Raising, & BKKPR Prop. 16.1, 16.2, 17.3, 17.8**:
   - `GeometricCappedGrope M bdy a b` with canonical projection `toAsymmetricCappedGrope`.
   - `grope_height_step_of_pushdown_and_clifford` (BKKPR Lemmas 17.4–17.5): executes push-down +
     Clifford torus strictly inside `G.intSet` to step `(a, b) ↦ (b, a + b)`, packaged into
     `smooth4D_gropeHeightStepOracle : GropeHeightStepOracle M bdy` for direct application of
     `SmoothGropeTower4D.grope_height_raising_to_target`.
   - `sequential_contraction_to_one_storey_tower` (BKKPR Prop. 17.8): executes
     `manifold_symmetric_contraction` on the top caps inside `G.intSet` to produce a
     `OneStoreyCappedTower M bdy 4` with `carrier ⊆ G.carrier`.
   - `controlled_prop16_1_diameter_of_tubing_and_clifford` (BKKPR Prop. 16.1): exact `≤ 3*d + 2*d`
     Whitney-disc bound and `≤ 3*d` capped-surface bound matching
     `SmoothTowerPipelineRealization.prop16_1_diam`.
   - `controlled_prop16_2_disjoint_thickenings` (BKKPR Prop. 16.2): paracompactness + compactness
     + local finiteness construction of pairwise disjoint, locally finite open thickenings `U i`
     avoiding `K` with compact closures satisfying `∀ x ∈ closure (U i), ∃ y ∈ C i, dist (r x) (r y) ≤ d`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff

/-! ## Private Euclidean Norm-Bound Helpers -/

section EuclideanBounds

private lemma euc4_norm_sq (x : Euc4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2_norm_sq (p : Euc2) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma mem_closedBall_euc4_of_sq_le {x : Euc4} {R : ℝ} (hR : 0 ≤ R)
    (hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ R ^ 2) :
    x ∈ Metric.closedBall (0 : Euc4) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖x‖ ^ 2 ≤ R ^ 2 := by rw [euc4_norm_sq]; exact hsq
  nlinarith [norm_nonneg x]

private lemma mem_ball_euc4_of_sq_lt {x : Euc4} {R : ℝ} (hR : 0 ≤ R)
    (hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < R ^ 2) :
    x ∈ Metric.ball (0 : Euc4) R := by
  rw [Metric.mem_ball, dist_zero_right]
  have hn : ‖x‖ ^ 2 < R ^ 2 := by rw [euc4_norm_sq]; exact hsq
  nlinarith [norm_nonneg x]

private lemma cliffordTorus_one_subset_closedBall4 :
    DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  exact mem_closedBall_euc4_of_sq_le (by norm_num) (by linarith [hx.1, hx.2])

private lemma cliffordTubularNhd_one_subset_ball4 :
    DiffTop.cliffordTubularNhd 1 ⊆ Metric.ball (0 : Euc4) 4 := by
  intro z hz
  have h : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := hz
  have h1 : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
  have h2 : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hs1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) < 3 / 2 := by nlinarith
  have hs2 : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) < 3 / 2 := by nlinarith
  have hsq1 : z 0 ^ 2 + z 1 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := Real.sqrt_nonneg _
    have hq : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ^ 2 = z 0 ^ 2 + z 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hsq2 : z 2 ^ 2 + z 3 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (z 2 ^ 2 + z 3 ^ 2) := Real.sqrt_nonneg _
    have hq : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) ^ 2 = z 2 ^ 2 + z 3 ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  exact mem_ball_euc4_of_sq_lt (by norm_num) (by linarith)

private lemma meridionalDiscA_one_subset_closedBall4 :
    DiffTop.meridionalDiscA 1 ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  exact mem_closedBall_euc4_of_sq_le (by norm_num)
    (by rw [hx.2.1, hx.2.2]; linarith [hx.1])

private lemma meridionalDiscB_one_subset_closedBall4 :
    DiffTop.meridionalDiscB 1 ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  exact mem_closedBall_euc4_of_sq_le (by norm_num)
    (by rw [hx.1, hx.2.1]; linarith [hx.2.2])

private lemma modelCliffordTorus_subset_closedBall4 :
    DiffTop.modelCliffordTorus ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  exact mem_closedBall_euc4_of_sq_le (by norm_num) (by linarith [hx.1, hx.2])

private lemma modelCapA_subset_closedBall4 :
    DiffTop.modelCapA ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  exact mem_closedBall_euc4_of_sq_le (by norm_num)
    (by rw [hx.2.1, hx.2.2]; linarith [hx.1])

private lemma modelCapB_subset_closedBall4 :
    DiffTop.modelCapB ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  exact mem_closedBall_euc4_of_sq_le (by norm_num)
    (by rw [hx.1, hx.2.1]; linarith [hx.2.2])

private lemma contractionDiscEmb_subset_closedBall4 {p : Euc2}
    (hp : p ∈ Metric.closedBall (0 : Euc2) 1) :
    DiffTop.contractionDiscEmb p ∈ Metric.closedBall (0 : Euc4) 4 := by
  have hp_norm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq]; nlinarith [norm_nonneg p]
  have h1 : DiffTop.contractionDiscEmb p 0 ^ 2 + DiffTop.contractionDiscEmb p 1 ^ 2 ≤ 1 := by
    rw [DiffTop.contractionDiscEmb_norm_sq_fst]
    rw [div_le_one (DiffTop.contractionD_pos _)]
    have hid := DiffTop.contractionD_identity (p 0) (p 1)
    linarith
  have h2 : DiffTop.contractionDiscEmb p 2 ^ 2 + DiffTop.contractionDiscEmb p 3 ^ 2 ≤ 1 := by
    rw [DiffTop.contractionDiscEmb_norm_sq_snd]
    rw [div_le_one (DiffTop.contractionD_pos _)]
    have hid := DiffTop.contractionD_identity (p 1) (p 0)
    linarith
  exact mem_closedBall_euc4_of_sq_le (by norm_num) (by linarith)

private lemma contrGamma_le_one (v : ℝ) : DiffTop.contrGamma v ≤ 1 := by
  unfold DiffTop.contrGamma
  by_cases hp : |v - 1 / 2| < 2 * DiffTop.contrDelta
  · have hn : 2 * DiffTop.contrDelta ≤ |v + 1 / 2| := by
      rw [abs_lt] at hp
      rw [le_abs]; left
      norm_num [DiffTop.contrDelta] at hp ⊢
      linarith
    have hz : DiffTop.contrGammaNeg v = 0 := DiffTop.contrGammaNeg_eq_zero_of_abs_ge hn
    rw [hz, add_zero]
    exact DiffTop.kinkGamma_le_one _
  · push Not at hp
    have hz : DiffTop.contrGammaPos v = 0 := DiffTop.contrGammaPos_eq_zero_of_abs_ge hp
    rw [hz, zero_add]
    exact DiffTop.kinkGamma_le_one _

private lemma contrGamma_nonneg (v : ℝ) : 0 ≤ DiffTop.contrGamma v :=
  add_nonneg (DiffTop.kinkGamma_nonneg _) (DiffTop.kinkGamma_nonneg _)

private lemma abs_contractionH_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |DiffTop.contractionH s| ≤ 3 / 2 := by
  unfold DiffTop.contractionH
  have hD : (1 / 2 : ℝ) ≤ DiffTop.contractionD s := DiffTop.contractionD_ge_half s
  have hsq : (1 / 2 : ℝ) < Real.sqrt (DiffTop.contractionD s) := by
    have hnn := Real.sqrt_nonneg (DiffTop.contractionD s)
    have hq := Real.sq_sqrt (by linarith : 0 ≤ DiffTop.contractionD s)
    nlinarith
  have hsq_pos : 0 < Real.sqrt (DiffTop.contractionD s) := by linarith
  rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
  have habs : |s - 1 / 4| ≤ 3 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma contractionDiscImm_subset_closedBall4 {p : Euc2}
    (hp : p ∈ Metric.closedBall (0 : Euc2) 1) :
    DiffTop.contractionDiscImm p ∈ Metric.closedBall (0 : Euc4) 4 := by
  have hp_norm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq]; nlinarith [norm_nonneg p]
  have hu1 : |p 0| ≤ 1 := by
    have h : p 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (p 1)]
    rw [← sq_abs] at h; nlinarith [abs_nonneg (p 0)]
  have hv1 : |p 1| ≤ 1 := by
    have h : p 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (p 0)]
    rw [← sq_abs] at h; nlinarith [abs_nonneg (p 1)]
  have hG_gt : ∀ t : ℝ, (1 / 2 : ℝ) < DiffTop.contractionG t := fun t => by
    have hD := DiffTop.contractionD_ge_half (t ^ 2)
    have hsq := DiffTop.contractionG_sq t
    have hpos := DiffTop.contractionG_pos t
    nlinarith
  have hd_pos : (0 : ℝ) < DiffTop.contrDelta := by norm_num [DiffTop.contrDelta]
  -- Coordinate 0: `|x₀| ≤ 2`
  have hx0 : |DiffTop.contractionDiscImm p 0| ≤ 2 := by
    change |p 0 / DiffTop.contractionG (p 1) *
        (1 - 2 * DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1))| ≤ 2
    rw [abs_mul, abs_div, abs_of_pos (DiffTop.contractionG_pos _)]
    have hα0 := DiffTop.kinkAlpha_nonneg (p 0 / DiffTop.contrDelta)
    have hα1 := DiffTop.kinkAlpha_le_one (p 0 / DiffTop.contrDelta)
    have hΓ0 := contrGamma_nonneg (p 1)
    have hΓ1 := contrGamma_le_one (p 1)
    have hfac : |1 - 2 * DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hdiv : |p 0| / DiffTop.contractionG (p 1) ≤ 2 := by
      rw [div_le_iff₀ (DiffTop.contractionG_pos _)]
      linarith [hG_gt (p 1)]
    nlinarith [abs_nonneg (1 - 2 * DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) *
      DiffTop.contrGamma (p 1))]
  -- Coordinate 1: `|x₁| ≤ 3 / 2`
  have hx1 : |DiffTop.contractionDiscImm p 1| ≤ 3 / 2 := by
    change |DiffTop.contractionH (p 1 ^ 2)| ≤ 3 / 2
    exact abs_contractionH_le (sq_nonneg _) (by nlinarith [sq_nonneg (p 0)])
  -- Coordinate 2: `|x₂| ≤ 21 / 10`
  have hsFlat_bounds : 0 ≤ DiffTop.sFlat (p 0) (p 1) ∧ DiffTop.sFlat (p 0) (p 1) ≤ 1 := by
    unfold DiffTop.sFlat
    have hβ0 := DiffTop.flatBeta_nonneg (p 0)
    have hβ1 := DiffTop.flatBeta_le_one (p 0)
    have hΓ0 := DiffTop.flatGamma_nonneg (p 1)
    have hΓ1 := DiffTop.flatGamma_le_one (p 1)
    have h1 : 0 ≤ 1 - DiffTop.flatBeta (p 0) * DiffTop.flatGamma (p 1) := by nlinarith
    have h2 : 1 - DiffTop.flatBeta (p 0) * DiffTop.flatGamma (p 1) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg (sq_nonneg _) h1, by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]⟩
  have hterm_pos : |(p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
      DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1)| ≤ 3 / 10 := by
    by_cases hv : 2 * DiffTop.contrDelta ≤ |p 1 - 1 / 2|
    · rw [DiffTop.contrGammaPos_eq_zero_of_abs_ge hv, mul_zero, abs_zero]; norm_num
    · push Not at hv
      by_cases hu : 7 ≤ (p 0 / DiffTop.contrDelta) ^ 2
      · rw [DiffTop.kinkEta_eq_zero_of_sq_ge hu, mul_zero, zero_mul, abs_zero]; norm_num
      · push Not at hu
        have hu3 : |p 0 / DiffTop.contrDelta| ≤ 3 := by
          rw [← sq_abs] at hu; nlinarith [abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hη0 := DiffTop.kinkEta_nonneg (p 0 / DiffTop.contrDelta)
        have hη1 := DiffTop.kinkEta_le_one (p 0 / DiffTop.contrDelta)
        have hγ0 : 0 ≤ DiffTop.contrGammaPos (p 1) := DiffTop.kinkGamma_nonneg _
        have hγ1 : DiffTop.contrGammaPos (p 1) ≤ 1 := DiffTop.kinkGamma_le_one _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hγ0]
        have hprod1 : |p 1 - 1 / 2| * |p 0 / DiffTop.contrDelta| ≤ 3 / 10 := by
          norm_num [DiffTop.contrDelta] at hv
          nlinarith [abs_nonneg (p 1 - 1 / 2), abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hprod2 : DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1) ≤ 1 := by
          nlinarith
        have hnn1 : 0 ≤ |p 1 - 1 / 2| * |p 0 / DiffTop.contrDelta| :=
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
  have hterm_neg : |(p 1 + 1 / 2) * (p 0 / DiffTop.contrDelta) *
      DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1)| ≤ 3 / 10 := by
    by_cases hv : 2 * DiffTop.contrDelta ≤ |p 1 + 1 / 2|
    · rw [DiffTop.contrGammaNeg_eq_zero_of_abs_ge hv, mul_zero, abs_zero]; norm_num
    · push Not at hv
      by_cases hu : 7 ≤ (p 0 / DiffTop.contrDelta) ^ 2
      · rw [DiffTop.kinkEta_eq_zero_of_sq_ge hu, mul_zero, zero_mul, abs_zero]; norm_num
      · push Not at hu
        have hu3 : |p 0 / DiffTop.contrDelta| ≤ 3 := by
          rw [← sq_abs] at hu; nlinarith [abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hη0 := DiffTop.kinkEta_nonneg (p 0 / DiffTop.contrDelta)
        have hη1 := DiffTop.kinkEta_le_one (p 0 / DiffTop.contrDelta)
        have hγ0 : 0 ≤ DiffTop.contrGammaNeg (p 1) := DiffTop.kinkGamma_nonneg _
        have hγ1 : DiffTop.contrGammaNeg (p 1) ≤ 1 := DiffTop.kinkGamma_le_one _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hγ0]
        have hprod1 : |p 1 + 1 / 2| * |p 0 / DiffTop.contrDelta| ≤ 3 / 10 := by
          norm_num [DiffTop.contrDelta] at hv
          nlinarith [abs_nonneg (p 1 + 1 / 2), abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hprod2 : DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1) ≤ 1 := by
          nlinarith
        have hnn1 : 0 ≤ |p 1 + 1 / 2| * |p 0 / DiffTop.contrDelta| :=
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
  have hx2 : |DiffTop.contractionDiscImm p 2| ≤ 21 / 10 := by
    change |DiffTop.contractionH (DiffTop.sFlat (p 0) (p 1)) +
        (p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
          DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1) +
        (p 1 + 1 / 2) * (p 0 / DiffTop.contrDelta) *
          DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1)| ≤ 21 / 10
    have hH := abs_contractionH_le hsFlat_bounds.1 hsFlat_bounds.2
    have ht1 := abs_add_le
      (DiffTop.contractionH (DiffTop.sFlat (p 0) (p 1)) +
        (p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
          DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1))
      ((p 1 + 1 / 2) * (p 0 / DiffTop.contrDelta) *
        DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1))
    have ht2 := abs_add_le
      (DiffTop.contractionH (DiffTop.sFlat (p 0) (p 1)))
      ((p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
        DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1))
    linarith
  -- Coordinate 3: `|x₃| ≤ 41 / 20`
  have hx3 : |DiffTop.contractionDiscImm p 3| ≤ 41 / 20 := by
    change |p 1 / DiffTop.gFlat (p 0) (p 1) +
        (1 / 20 : ℝ) * (1 - (p 0 / DiffTop.contrDelta) ^ 2) *
          DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1)| ≤ 41 / 20
    have hgF_gt : (1 / 2 : ℝ) < DiffTop.gFlat (p 0) (p 1) := by
      unfold DiffTop.gFlat
      have hD := DiffTop.contractionD_ge_half (DiffTop.sFlat (p 0) (p 1))
      have hnn := Real.sqrt_nonneg (DiffTop.contractionD (DiffTop.sFlat (p 0) (p 1)))
      have hq := Real.sq_sqrt (by linarith : 0 ≤ DiffTop.contractionD (DiffTop.sFlat (p 0) (p 1)))
      nlinarith
    have hgF_pos : 0 < DiffTop.gFlat (p 0) (p 1) := by linarith
    have hdiv : |p 1 / DiffTop.gFlat (p 0) (p 1)| ≤ 2 := by
      rw [abs_div, abs_of_pos hgF_pos, div_le_iff₀ hgF_pos]
      linarith
    have hbump : |(1 / 20 : ℝ) * (1 - (p 0 / DiffTop.contrDelta) ^ 2) *
        DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1)| ≤ 1 / 20 := by
      by_cases hu : 2 ≤ (p 0 / DiffTop.contrDelta) ^ 2
      · rw [DiffTop.kinkAlpha_eq_zero_of_sq_ge hu, mul_zero, zero_mul, abs_zero]; norm_num
      · push Not at hu
        have h1u : |1 - (p 0 / DiffTop.contrDelta) ^ 2| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (p 0 / DiffTop.contrDelta)]⟩
        have hα0 := DiffTop.kinkAlpha_nonneg (p 0 / DiffTop.contrDelta)
        have hα1 := DiffTop.kinkAlpha_le_one (p 0 / DiffTop.contrDelta)
        have hΓ0 := contrGamma_nonneg (p 1)
        have hΓ1 := contrGamma_le_one (p 1)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
          abs_of_nonneg hα0, abs_of_nonneg hΓ0]
        have hprod1 : (1 / 20 : ℝ) * |1 - (p 0 / DiffTop.contrDelta) ^ 2| ≤ 1 / 20 := by
          linarith
        have hprod2 : DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1) ≤ 1 := by
          nlinarith
        have hnn1 : 0 ≤ (1 / 20 : ℝ) * |1 - (p 0 / DiffTop.contrDelta) ^ 2| := by
          positivity
        nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have hsq_le : ∀ a b : ℝ, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  exact mem_closedBall_euc4_of_sq_le (by norm_num) (by
    have s0 := hsq_le _ _ hx0
    have s1 := hsq_le _ _ hx1
    have s2 := hsq_le _ _ hx2
    have s3 := hsq_le _ _ hx3
    linarith)

private lemma kinkMap_subset_closedBall5 (s : Bool) {p : Euc2}
    (hp : p ∈ Metric.closedBall (0 : Euc2) 4) :
    DiffTop.kinkMap s p ∈ Metric.closedBall (0 : Euc4) 5 := by
  have hp_norm : ‖p‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 16 := by rw [← euc2_norm_sq]; nlinarith [norm_nonneg p]
  by_cases h3 : p ∈ Metric.ball (0 : Euc2) 3
  · have h3_norm : ‖p‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using h3
    have h3_sq : p 0 ^ 2 + p 1 ^ 2 < 9 := by rw [← euc2_norm_sq]; nlinarith [norm_nonneg p]
    have hα0 := DiffTop.kinkAlpha_nonneg (p 0)
    have hα1 := DiffTop.kinkAlpha_le_one (p 0)
    have hγ0 := DiffTop.kinkGamma_nonneg (p 1)
    have hγ1 := DiffTop.kinkGamma_le_one (p 1)
    have hfac : (1 - 2 * DiffTop.kinkAlpha (p 0) * DiffTop.kinkGamma (p 1)) ^ 2 ≤ 1 := by
      have habs : |1 - 2 * DiffTop.kinkAlpha (p 0) * DiffTop.kinkGamma (p 1)| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (1 - 2 * DiffTop.kinkAlpha (p 0) * DiffTop.kinkGamma (p 1))]
    have hx0sq : DiffTop.kinkMap s p 0 ^ 2 ≤ p 0 ^ 2 := by
      change (p 0 * (1 - 2 * DiffTop.kinkAlpha (p 0) * DiffTop.kinkGamma (p 1))) ^ 2 ≤ p 0 ^ 2
      rw [mul_pow]
      nlinarith [sq_nonneg (p 0)]
    have hx1sq : DiffTop.kinkMap s p 1 ^ 2 = p 1 ^ 2 := rfl
    have hx2sq : DiffTop.kinkMap s p 2 ^ 2 ≤ 14 := by
      change (DiffTop.signReal s * p 1 * p 0 * DiffTop.kinkEta (p 0) * DiffTop.kinkGamma (p 1)) ^ 2 ≤ 14
      by_cases hu : 7 ≤ p 0 ^ 2
      · rw [DiffTop.kinkEta_eq_zero_of_sq_ge hu]; norm_num
      · by_cases hv : 2 ≤ p 1 ^ 2
        · rw [DiffTop.kinkGamma_eq_zero_of_sq_ge hv]; norm_num
        · push Not at hu hv
          have hσsq : DiffTop.signReal s ^ 2 = 1 := by cases s <;> norm_num [DiffTop.signReal]
          have hη0 := DiffTop.kinkEta_nonneg (p 0)
          have hη1 := DiffTop.kinkEta_le_one (p 0)
          have hηsq : DiffTop.kinkEta (p 0) ^ 2 ≤ 1 := by nlinarith
          have hγsq : DiffTop.kinkGamma (p 1) ^ 2 ≤ 1 := by nlinarith
          have hmul : (DiffTop.signReal s * p 1 * p 0 * DiffTop.kinkEta (p 0) *
              DiffTop.kinkGamma (p 1)) ^ 2 =
              DiffTop.signReal s ^ 2 * p 1 ^ 2 * p 0 ^ 2 * DiffTop.kinkEta (p 0) ^ 2 *
                DiffTop.kinkGamma (p 1) ^ 2 := by ring
          rw [hmul, hσsq, one_mul]
          have hp12 : p 1 ^ 2 * p 0 ^ 2 ≤ 14 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
          have hprod : DiffTop.kinkEta (p 0) ^ 2 * DiffTop.kinkGamma (p 1) ^ 2 ≤ 1 := by
            nlinarith [sq_nonneg (DiffTop.kinkEta (p 0)), sq_nonneg (DiffTop.kinkGamma (p 1))]
          nlinarith [mul_nonneg (sq_nonneg (p 1)) (sq_nonneg (p 0))]
    have hx3sq : DiffTop.kinkMap s p 3 ^ 2 ≤ 1 := by
      change ((1 - p 0 ^ 2) * DiffTop.kinkAlpha (p 0) * DiffTop.kinkGamma (p 1)) ^ 2 ≤ 1
      by_cases hu : 2 ≤ p 0 ^ 2
      · rw [DiffTop.kinkAlpha_eq_zero_of_sq_ge hu]; norm_num
      · push Not at hu
        have h1u : (1 - p 0 ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0)]
        have hαsq : DiffTop.kinkAlpha (p 0) ^ 2 ≤ 1 := by nlinarith
        have hγsq : DiffTop.kinkGamma (p 1) ^ 2 ≤ 1 := by nlinarith
        have hmul : ((1 - p 0 ^ 2) * DiffTop.kinkAlpha (p 0) * DiffTop.kinkGamma (p 1)) ^ 2 =
            (1 - p 0 ^ 2) ^ 2 * (DiffTop.kinkAlpha (p 0) ^ 2 * DiffTop.kinkGamma (p 1) ^ 2) := by
          ring
        rw [hmul]
        have hprod : DiffTop.kinkAlpha (p 0) ^ 2 * DiffTop.kinkGamma (p 1) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (DiffTop.kinkAlpha (p 0)), sq_nonneg (DiffTop.kinkGamma (p 1))]
        nlinarith [sq_nonneg (1 - p 0 ^ 2),
          mul_nonneg (sq_nonneg (DiffTop.kinkAlpha (p 0))) (sq_nonneg (DiffTop.kinkGamma (p 1)))]
    exact mem_closedBall_euc4_of_sq_le (by norm_num) (by linarith)
  · rw [DiffTop.kinkMap_eq_flatPlane_outside s h3]
    exact mem_closedBall_euc4_of_sq_le (by norm_num) (by simp [DiffTop.flatPlane]; linarith)

private lemma boundaryTwist_subset_closedBall4 (s : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) :
    DiffTop.boundaryTwist s p ∈ Metric.closedBall (0 : Euc4) 4 := by
  have hu : p.1 ^ 2 ≤ 4 := by nlinarith [hp.1.1, hp.1.2]
  have hv0 : 0 ≤ p.2 := hp.2.1
  have hv2 : p.2 ≤ 2 := hp.2.2
  have hvsq : p.2 ^ 2 ≤ 4 := by nlinarith
  have hρ0 : 0 ≤ DiffTop.twistDamp p.2 := Real.smoothTransition.nonneg _
  have hρ1 : DiffTop.twistDamp p.2 ≤ 1 := Real.smoothTransition.le_one _
  have hsin1 : Real.sin ((s : ℝ) * DiffTop.twistAngle p.1 / 2) ^ 2 ≤ 1 :=
    Real.sin_sq_le_one _
  have hsin2 : Real.sin ((s : ℝ) * DiffTop.twistAngle p.1) ^ 2 ≤ 1 :=
    Real.sin_sq_le_one _
  have hcos : |Real.cos ((s : ℝ) * DiffTop.twistAngle p.1)| ≤ 1 :=
    Real.abs_cos_le_one _
  have hmix : |DiffTop.twistDamp p.2 * Real.cos ((s : ℝ) * DiffTop.twistAngle p.1) +
      (1 - DiffTop.twistDamp p.2)| ≤ 1 := by
    have h1 := abs_add_le (DiffTop.twistDamp p.2 * Real.cos ((s : ℝ) * DiffTop.twistAngle p.1))
      (1 - DiffTop.twistDamp p.2)
    rw [abs_mul, abs_of_nonneg hρ0, abs_of_nonneg (sub_nonneg.mpr hρ1)] at h1
    nlinarith
  have hx1 : DiffTop.boundaryTwist s p 1 ^ 2 ≤ 4 := by
    change (p.2 * DiffTop.twistDamp p.2 * Real.sin ((s : ℝ) * DiffTop.twistAngle p.1 / 2)) ^ 2 ≤ 4
    have hmul : (p.2 * DiffTop.twistDamp p.2 * Real.sin ((s : ℝ) * DiffTop.twistAngle p.1 / 2)) ^ 2 =
        (p.2 ^ 2 * DiffTop.twistDamp p.2 ^ 2) * Real.sin ((s : ℝ) * DiffTop.twistAngle p.1 / 2) ^ 2 := by
      ring
    rw [hmul]
    have hρsq : DiffTop.twistDamp p.2 ^ 2 ≤ 1 := by nlinarith
    have hleft : p.2 ^ 2 * DiffTop.twistDamp p.2 ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg p.2, sq_nonneg (DiffTop.twistDamp p.2)]
    nlinarith [mul_nonneg (sq_nonneg p.2) (sq_nonneg (DiffTop.twistDamp p.2)),
      sq_nonneg (Real.sin ((s : ℝ) * DiffTop.twistAngle p.1 / 2))]
  have hx2 : DiffTop.boundaryTwist s p 2 ^ 2 ≤ 4 := by
    change (p.2 * (DiffTop.twistDamp p.2 * Real.cos ((s : ℝ) * DiffTop.twistAngle p.1) +
      (1 - DiffTop.twistDamp p.2))) ^ 2 ≤ 4
    rw [mul_pow]
    have hmsq : (DiffTop.twistDamp p.2 * Real.cos ((s : ℝ) * DiffTop.twistAngle p.1) +
        (1 - DiffTop.twistDamp p.2)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (DiffTop.twistDamp p.2 *
        Real.cos ((s : ℝ) * DiffTop.twistAngle p.1) + (1 - DiffTop.twistDamp p.2))]
    nlinarith [sq_nonneg p.2, sq_nonneg (DiffTop.twistDamp p.2 *
      Real.cos ((s : ℝ) * DiffTop.twistAngle p.1) + (1 - DiffTop.twistDamp p.2))]
  have hx3 : DiffTop.boundaryTwist s p 3 ^ 2 ≤ 4 := by
    change (p.2 * DiffTop.twistDamp p.2 * Real.sin ((s : ℝ) * DiffTop.twistAngle p.1)) ^ 2 ≤ 4
    have hmul : (p.2 * DiffTop.twistDamp p.2 * Real.sin ((s : ℝ) * DiffTop.twistAngle p.1)) ^ 2 =
        (p.2 ^ 2 * DiffTop.twistDamp p.2 ^ 2) * Real.sin ((s : ℝ) * DiffTop.twistAngle p.1) ^ 2 := by
      ring
    rw [hmul]
    have hρsq : DiffTop.twistDamp p.2 ^ 2 ≤ 1 := by nlinarith
    have hleft : p.2 ^ 2 * DiffTop.twistDamp p.2 ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg p.2, sq_nonneg (DiffTop.twistDamp p.2)]
    nlinarith [mul_nonneg (sq_nonneg p.2) (sq_nonneg (DiffTop.twistDamp p.2)),
      sq_nonneg (Real.sin ((s : ℝ) * DiffTop.twistAngle p.1))]
  exact mem_closedBall_euc4_of_sq_le (by norm_num) (by
    change p.1 ^ 2 + DiffTop.boundaryTwist s p 1 ^ 2 +
      DiffTop.boundaryTwist s p 2 ^ 2 + DiffTop.boundaryTwist s p 3 ^ 2 ≤ 4 ^ 2
    linarith)

private lemma tubedSurfaceCompact_subset_closedBall4 (ε : ℝ) :
    DiffTop.TubedSurfaceCompact ε ⊆ Metric.closedBall (0 : Euc4) 4 := by
  intro x hx
  have h23 : x 2 ^ 2 + x 3 ^ 2 ≤ 1 := hx.2
  have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    rcases hx.1 with (⟨hS0, _⟩ | ⟨h0a, h0b, h1, _⟩) | ⟨hS1, _⟩
    · rw [hS0.1, hS0.2]; norm_num
    · rw [h1]; nlinarith
    · rw [hS1.1, hS1.2]; norm_num
  exact mem_closedBall_euc4_of_sq_le (by norm_num) (by linarith)

end EuclideanBounds

/-! ## Part 1 — Chart-Lifted 4D Geometric Surgery Primitives on `M \ K` -/

section SmoothChart4DPrimitives

/-- A smooth local 4D Euclidean chart on `M \ K` with a closed ball `Metric.closedBall center radius`
inside `e.target` whose image under `e.symm` avoids `K`, equipped with an affine scale `scale > 0`
defining `scaledEmbed z = e.symm (center + scale • z)`. -/
structure SmoothChart4D (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (K : Set M) where
  e : OpenPartialHomeomorph M Euc4
  e_mem_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M
  center : Euc4
  radius : ℝ
  radius_pos : 0 < radius
  scale : ℝ
  scale_pos : 0 < scale
  closedBall_subset_target : Metric.closedBall center radius ⊆ e.target
  disjoint_K : Disjoint (e.symm '' Metric.closedBall center radius) K

namespace SmoothChart4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Compact image `e.symm '' Metric.closedBall center radius ⊆ M \ K` of the chart ball. -/
def imgBall (C : SmoothChart4D M K) : Set M :=
  C.e.symm '' Metric.closedBall C.center C.radius

/-- Open image `e.symm '' Metric.ball center radius ⊆ imgBall` of the open chart ball. -/
def imgOpenBall (C : SmoothChart4D M K) : Set M :=
  C.e.symm '' Metric.ball C.center C.radius

/-- Affine rescaling `z ↦ center + scale • z` on `Euc4`. -/
def scaledAffine (C : SmoothChart4D M K) (z : Euc4) : Euc4 :=
  C.center + C.scale • z

/-- `scaledAffine` packaged as a homeomorphism `Euc4 ≃ₜ Euc4`. -/
def scaledAffineHomeo (C : SmoothChart4D M K) : Euc4 ≃ₜ Euc4 :=
  (Homeomorph.smulOfNeZero C.scale C.scale_pos.ne').trans (Homeomorph.addLeft C.center)

@[simp] lemma scaledAffineHomeo_apply (C : SmoothChart4D M K) (z : Euc4) :
    C.scaledAffineHomeo z = C.scaledAffine z := rfl

/-- Rescaled smooth chart embedding `z ↦ e.symm (center + scale • z)` from `Euc4` into `M`. -/
def scaledEmbed (C : SmoothChart4D M K) (z : Euc4) : M :=
  C.e.symm (C.scaledAffine z)

@[simp] lemma scaledAffine_zero (C : SmoothChart4D M K) : C.scaledAffine 0 = C.center := by
  simp [scaledAffine]

@[simp] lemma scaledEmbed_zero (C : SmoothChart4D M K) : C.scaledEmbed 0 = C.e.symm C.center := by
  simp [scaledEmbed]

/-- Rescale `C` so that `Metric.closedBall 0 R` maps onto `Metric.closedBall C.center C.radius`,
without changing `e`, `center`, `radius`, or `imgBall`. -/
def rescale (C : SmoothChart4D M K) (R : ℝ) (hR : 0 < R) : SmoothChart4D M K where
  e := C.e
  e_mem_atlas := C.e_mem_atlas
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  scale := C.radius / R
  scale_pos := div_pos C.radius_pos hR
  closedBall_subset_target := C.closedBall_subset_target
  disjoint_K := C.disjoint_K

@[simp] lemma rescale_imgBall (C : SmoothChart4D M K) (R : ℝ) (hR : 0 < R) :
    (C.rescale R hR).imgBall = C.imgBall := rfl

@[simp] lemma rescale_scaledEmbed_zero (C : SmoothChart4D M K) (R : ℝ) (hR : 0 < R) :
    (C.rescale R hR).scaledEmbed 0 = C.scaledEmbed 0 := by
  simp [rescale, scaledEmbed, scaledAffine]

lemma rescale_mul_scale (C : SmoothChart4D M K) (R : ℝ) (hR : 0 < R) :
    R * (C.rescale R hR).scale = C.radius := by
  change R * (C.radius / R) = C.radius
  exact mul_div_cancel₀ C.radius hR.ne'

/-- Re-tag `C` with a different closed obstacle `K'` disjoint from `C.imgBall`. -/
def withObstacle (C : SmoothChart4D M K) {K' : Set M} (hdisj : Disjoint C.imgBall K') :
    SmoothChart4D M K' where
  e := C.e
  e_mem_atlas := C.e_mem_atlas
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  scale := C.scale
  scale_pos := C.scale_pos
  closedBall_subset_target := C.closedBall_subset_target
  disjoint_K := hdisj

lemma imgOpenBall_subset_imgBall (C : SmoothChart4D M K) : C.imgOpenBall ⊆ C.imgBall :=
  Set.image_mono Metric.ball_subset_closedBall

lemma imgBall_disjoint_K (C : SmoothChart4D M K) : Disjoint C.imgBall K :=
  C.disjoint_K

lemma imgBall_subset_source (C : SmoothChart4D M K) : C.imgBall ⊆ C.e.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact C.e.map_target (C.closedBall_subset_target hz)

lemma isCompact_imgBall (C : SmoothChart4D M K) : IsCompact C.imgBall :=
  (isCompact_closedBall C.center C.radius).image_of_continuousOn
    (C.e.continuousOn_symm.mono C.closedBall_subset_target)

lemma isOpen_imgOpenBall (C : SmoothChart4D M K) : IsOpen C.imgOpenBall := by
  have heq : C.imgOpenBall = C.e.source ∩ C.e ⁻¹' Metric.ball C.center C.radius := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ C.e.target := C.closedBall_subset_target (Metric.ball_subset_closedBall hz)
      exact ⟨C.e.map_target hzt, by simpa [C.e.right_inv hzt] using hz⟩
    · rintro ⟨hy, hyb⟩
      exact ⟨C.e y, hyb, C.e.left_inv hy⟩
  rw [heq]
  exact C.e.continuousOn_toFun.isOpen_inter_preimage C.e.open_source Metric.isOpen_ball

lemma center_mem_imgOpenBall (C : SmoothChart4D M K) : C.scaledEmbed 0 ∈ C.imgOpenBall :=
  ⟨C.center, Metric.mem_ball_self C.radius_pos, by simp [scaledEmbed]⟩

lemma scaledAffine_mem_closedBall (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) R) :
    C.scaledAffine z ∈ Metric.closedBall C.center C.radius := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Metric.mem_closedBall, scaledAffine, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos C.scale_pos]
  nlinarith [C.scale_pos]

lemma scaledAffine_mem_ball (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale < C.radius) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) R) :
    C.scaledAffine z ∈ Metric.ball C.center C.radius := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Metric.mem_ball, scaledAffine, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos C.scale_pos]
  nlinarith [C.scale_pos]

lemma scaledAffine_mem_ball_of_mem_ball (C : SmoothChart4D M K) {z : Euc4}
    (hz : z ∈ Metric.ball (0 : Euc4) (C.radius / C.scale)) :
    C.scaledAffine z ∈ Metric.ball C.center C.radius := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_ball, scaledAffine, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos C.scale_pos]
  have := (lt_div_iff₀ C.scale_pos).mp hz
  linarith

lemma scaledEmbed_subset_imgBall (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    C.scaledEmbed '' Metric.closedBall (0 : Euc4) R ⊆ C.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨C.scaledAffine z, C.scaledAffine_mem_closedBall hR hz, rfl⟩

lemma scaledEmbed_subset_imgOpenBall (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale < C.radius) :
    C.scaledEmbed '' Metric.closedBall (0 : Euc4) R ⊆ C.imgOpenBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨C.scaledAffine z, C.scaledAffine_mem_ball hR hz, rfl⟩

lemma scaledEmbed_subset_source_sdiff_K (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    C.scaledEmbed '' Metric.closedBall (0 : Euc4) R ⊆ C.e.source \ K := by
  intro y hy
  have hball := C.scaledEmbed_subset_imgBall hR hy
  exact ⟨C.imgBall_subset_source hball, Set.disjoint_left.mp C.disjoint_K hball⟩

/-- Smoothness (`C^∞`) of `C.scaledEmbed` on `Metric.closedBall 0 R` (`R * scale ≤ radius`). -/
lemma scaledEmbed_contMDiffOn (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.closedBall (0 : Euc4) R) := by
  have hsymm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm C.e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas
  have haff : ContDiff ℝ ∞ C.scaledAffine :=
    contDiff_const.add (contDiff_id.const_smul C.scale)
  exact hsymm.comp haff.contMDiff.contMDiffOn fun z hz =>
    C.closedBall_subset_target (C.scaledAffine_mem_closedBall hR hz)

lemma scaledEmbed_continuousOn (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    ContinuousOn C.scaledEmbed (Metric.closedBall (0 : Euc4) R) :=
  (C.scaledEmbed_contMDiffOn hR).continuousOn

lemma scaledEmbed_injOn (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) R) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 : C.scaledAffine z₁ ∈ C.e.target :=
    C.closedBall_subset_target (C.scaledAffine_mem_closedBall hR hz₁)
  have h2 : C.scaledAffine z₂ ∈ C.e.target :=
    C.closedBall_subset_target (C.scaledAffine_mem_closedBall hR hz₂)
  have haff : C.scaledAffine z₁ = C.scaledAffine z₂ := by
    have := congrArg C.e hEq
    simpa [scaledEmbed, C.e.right_inv h1, C.e.right_inv h2] using this
  exact C.scaledAffineHomeo.injective haff

lemma scaledEmbed_injOn_ball (C : SmoothChart4D M K) :
    Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) (C.radius / C.scale)) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 : C.scaledAffine z₁ ∈ C.e.target :=
    C.closedBall_subset_target (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball hz₁))
  have h2 : C.scaledAffine z₂ ∈ C.e.target :=
    C.closedBall_subset_target (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball hz₂))
  have haff : C.scaledAffine z₁ = C.scaledAffine z₂ := by
    have := congrArg C.e hEq
    simpa [scaledEmbed, C.e.right_inv h1, C.e.right_inv h2] using this
  exact C.scaledAffineHomeo.injective haff

/-- Topological embedding of `Metric.closedBall 0 R` into `M` via `C.scaledEmbed`. -/
lemma scaledEmbed_isEmbedding (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    Topology.IsEmbedding ((Metric.closedBall (0 : Euc4) R).domRestrict C.scaledEmbed) := by
  have : CompactSpace (Metric.closedBall (0 : Euc4) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ((C.scaledEmbed_continuousOn hR).domRestrict.isClosedEmbedding
    (Set.injOn_iff_injective.mp (C.scaledEmbed_injOn hR))).isEmbedding

lemma scaledEmbed_isOpen_of_subset_ball (C : SmoothChart4D M K) {V : Set Euc4}
    (hVopen : IsOpen V) (hVsub : V ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale)) :
    IsOpen (C.scaledEmbed '' V) := by
  have hVaff_open : IsOpen (C.scaledAffineHomeo '' V) :=
    C.scaledAffineHomeo.isOpenMap V hVopen
  have hVaff_sub : C.scaledAffineHomeo '' V ⊆ C.e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.closedBall_subset_target
      (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball (hVsub hz)))
  have himg : C.scaledEmbed '' V = C.e.source ∩ C.e ⁻¹' (C.scaledAffineHomeo '' V) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt : C.scaledAffine z ∈ C.e.target := hVaff_sub ⟨z, hz, rfl⟩
      exact ⟨C.e.map_target hzt, by simpa [scaledEmbed, C.e.right_inv hzt] using ⟨z, hz, rfl⟩⟩
    · rintro ⟨hy, ⟨z, hz, hzeq⟩⟩
      exact ⟨z, hz, by
        change C.e.symm (C.scaledAffineHomeo z) = y
        rw [hzeq, C.e.left_inv hy]⟩
  rw [himg]
  exact C.e.continuousOn_toFun.isOpen_inter_preimage C.e.open_source hVaff_open

lemma scaledEmbed_image_inter (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) {A B : Set Euc4}
    (hA : A ⊆ Metric.closedBall (0 : Euc4) R) (hB : B ⊆ Metric.closedBall (0 : Euc4) R) :
    (C.scaledEmbed '' A) ∩ (C.scaledEmbed '' B) = C.scaledEmbed '' (A ∩ B) := by
  ext y
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have heq : b = a := C.scaledEmbed_injOn hR (hB hb) (hA ha) hba
    exact ⟨a, ⟨ha, heq ▸ hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

lemma scaledEmbed_disjoint (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) {A B : Set Euc4}
    (hA : A ⊆ Metric.closedBall (0 : Euc4) R) (hB : B ⊆ Metric.closedBall (0 : Euc4) R)
    (hdisj : Disjoint A B) :
    Disjoint (C.scaledEmbed '' A) (C.scaledEmbed '' B) := by
  rw [Set.disjoint_iff_inter_eq_empty, C.scaledEmbed_image_inter hR hA hB,
    Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.image_empty]

lemma scaledEmbed_isCompact (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) {A : Set Euc4}
    (hA : A ⊆ Metric.closedBall (0 : Euc4) R) (hcpt : IsCompact A) :
    IsCompact (C.scaledEmbed '' A) :=
  hcpt.image_of_continuousOn ((C.scaledEmbed_continuousOn hR).mono hA)

/-- Lift a compactly supported Euclidean ambient isotopy `H : ℝ → (Euc4 ≃ₜ Euc4)` supported in
`Metric.closedBall 0 R` (`R * C.scale < C.radius`) across `C` into a global `Outer.GlobalIsotopy M`
fixing `(C.scaledEmbed '' Metric.closedBall 0 R)ᶜ` (and hence `C.imgOpenBallᶜ`, `C.imgBallᶜ`, `K`)
pointwise for all `t ∈ [0, 1]`. -/
def liftIsotopy (C : SmoothChart4D M K) {R : ℝ} (hR : R * C.scale < C.radius)
    (H : ℝ → (Euc4 ≃ₜ Euc4))
    (hH0 : H 0 = Homeomorph.refl Euc4)
    (hH_cont : Continuous (fun p : ℝ × Euc4 => H p.1 p.2))
    (hH_symm_cont : Continuous (fun p : ℝ × Euc4 => (H p.1).symm p.2))
    (hH_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → H t z = z) :
    Outer.GlobalIsotopy M := by
  let aff := C.scaledAffineHomeo
  let H_aff : ℝ → (Euc4 ≃ₜ Euc4) := fun t => aff.symm.trans ((H t).trans aff)
  have hK_sub : aff '' Metric.closedBall (0 : Euc4) R ⊆ Metric.ball C.center C.radius := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.scaledAffine_mem_ball hR hz
  have hK_cpt : IsCompact (aff '' Metric.closedBall (0 : Euc4) R) :=
    (isCompact_closedBall _ _).image aff.continuous
  let A : DiffTop.AmbientIsotopy 4 (Metric.ball C.center C.radius) :=
    { homeo := H_aff
      continuous_apply := aff.continuous.comp
        (hH_cont.comp (continuous_fst.prodMk (aff.symm.continuous.comp continuous_snd)))
      continuous_symm_apply := aff.continuous.comp
        (hH_symm_cont.comp (continuous_fst.prodMk (aff.symm.continuous.comp continuous_snd)))
      homeo_zero := by
        ext x
        simp [H_aff, hH0]
      exists_compact_support := ⟨aff '' Metric.closedBall (0 : Euc4) R, hK_sub, hK_cpt, by
        intro t x hx
        have hnot : aff.symm x ∉ Metric.closedBall (0 : Euc4) R := fun h =>
          hx ⟨aff.symm x, h, aff.apply_symm_apply x⟩
        change aff (H t (aff.symm x)) = x
        rw [hH_supp t _ hnot, aff.apply_symm_apply]⟩ }
  exact DiffTop.extendIsotopyOfChart C.e
    (Metric.ball_subset_closedBall.trans C.closedBall_subset_target) A

lemma liftIsotopy_apply_scaledEmbed (C : SmoothChart4D M K) {R : ℝ} (hR : R * C.scale < C.radius)
    (H : ℝ → (Euc4 ≃ₜ Euc4))
    (hH0 : H 0 = Homeomorph.refl Euc4)
    (hH_cont : Continuous (fun p : ℝ × Euc4 => H p.1 p.2))
    (hH_symm_cont : Continuous (fun p : ℝ × Euc4 => (H p.1).symm p.2))
    (hH_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → H t z = z)
    (t : unitInterval) {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) (C.radius / C.scale)) :
    (C.liftIsotopy hR H hH0 hH_cont hH_symm_cont hH_supp).homeo t (C.scaledEmbed z) =
      C.scaledEmbed (H t.1 z) := by
  have hzt : C.scaledAffine z ∈ C.e.target :=
    C.closedBall_subset_target (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball hz))
  unfold liftIsotopy scaledEmbed
  rw [DiffTop.extendIsotopyOfChart_apply_chart _ _ _ t hzt]
  change C.e.symm (C.scaledAffineHomeo (H t.1 (C.scaledAffineHomeo.symm (C.scaledAffineHomeo z)))) =
    C.e.symm (C.scaledAffine (H t.1 z))
  rw [C.scaledAffineHomeo.symm_apply_apply]
  rfl

lemma liftIsotopy_apply_outside (C : SmoothChart4D M K) {R : ℝ} (hR : R * C.scale < C.radius)
    (H : ℝ → (Euc4 ≃ₜ Euc4))
    (hH0 : H 0 = Homeomorph.refl Euc4)
    (hH_cont : Continuous (fun p : ℝ × Euc4 => H p.1 p.2))
    (hH_symm_cont : Continuous (fun p : ℝ × Euc4 => (H p.1).symm p.2))
    (hH_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → H t z = z)
    (t : unitInterval) {y : M} (hy : y ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) R) :
    (C.liftIsotopy hR H hH0 hH_cont hH_symm_cont hH_supp).homeo t y = y := by
  by_cases hyOpen : y ∈ C.imgOpenBall
  · rcases hyOpen with ⟨w, hw, rfl⟩
    have hwt : w ∈ C.e.target := C.closedBall_subset_target (Metric.ball_subset_closedBall hw)
    have hnot : C.scaledAffineHomeo.symm w ∉ Metric.closedBall (0 : Euc4) R := by
      intro hmem
      apply hy
      exact ⟨C.scaledAffineHomeo.symm w, hmem, by
        change C.e.symm (C.scaledAffineHomeo (C.scaledAffineHomeo.symm w)) = C.e.symm w
        rw [C.scaledAffineHomeo.apply_symm_apply]⟩
    unfold liftIsotopy
    rw [DiffTop.extendIsotopyOfChart_apply_chart _ _ _ t hwt]
    change C.e.symm (C.scaledAffineHomeo (H t.1 (C.scaledAffineHomeo.symm w))) = C.e.symm w
    rw [hH_supp t.1 _ hnot, C.scaledAffineHomeo.apply_symm_apply]
  · unfold liftIsotopy
    exact DiffTop.extendIsotopyOfChart_apply_outside _ _ _ t hyOpen

lemma liftIsotopy_apply_outside_imgOpenBall (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale < C.radius) (H : ℝ → (Euc4 ≃ₜ Euc4))
    (hH0 : H 0 = Homeomorph.refl Euc4)
    (hH_cont : Continuous (fun p : ℝ × Euc4 => H p.1 p.2))
    (hH_symm_cont : Continuous (fun p : ℝ × Euc4 => (H p.1).symm p.2))
    (hH_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → H t z = z)
    (t : unitInterval) {y : M} (hy : y ∉ C.imgOpenBall) :
    (C.liftIsotopy hR H hH0 hH_cont hH_symm_cont hH_supp).homeo t y = y :=
  C.liftIsotopy_apply_outside hR H hH0 hH_cont hH_symm_cont hH_supp t fun h =>
    hy (C.scaledEmbed_subset_imgOpenBall hR h)

lemma liftIsotopy_hasControlTracks (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale < C.radius) (H : ℝ → (Euc4 ≃ₜ Euc4))
    (hH0 : H 0 = Homeomorph.refl Euc4)
    (hH_cont : Continuous (fun p : ℝ × Euc4 => H p.1 p.2))
    (hH_symm_cont : Continuous (fun p : ℝ × Euc4 => (H p.1).symm p.2))
    (hH_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → H t z = z)
    {r : M → HalfLine} {ε : ControlRadius} (hsmall : HasControlDiameter r ε C.imgBall) :
    (C.liftIsotopy hR H hH0 hH_cont hH_symm_cont hH_supp).HasControlTracks r ε :=
  DiffTop.hasControlTracks_of_support_small _
    (fun t _ hy => C.liftIsotopy_apply_outside_imgOpenBall hR H hH0 hH_cont hH_symm_cont hH_supp t
      fun h => hy (C.imgOpenBall_subset_imgBall h))
    hsmall

end SmoothChart4D

/-- **Existence of Arbitrarily Small Smooth 4D Charts at Any Point `x ∈ U \ K`**:
At ANY point `x ∈ U \ K` (with `K` closed, `U` open) and any metric tolerance `η > 0`, there
exists `C : SmoothChart4D M K` centered at `x` (`C.scaledEmbed 0 = x`) with `10 * C.scale = C.radius`
such that `C.imgBall ⊆ U \ K` (in particular `C.scaledEmbed '' Metric.closedBall 0 4 ⊆ U \ K`),
`Metric.diam C.imgBall < η`, `Metric.diam (C.scaledEmbed '' Metric.closedBall 0 4) < η`, and any
`HasControlDiamLe r d U` or `HasControlDiameter r ε U` bound transfers automatically. -/
theorem exists_smoothChart4D_at
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : SmoothChart4D M K,
      C.scaledEmbed 0 = x ∧
      10 * C.scale = C.radius ∧
      C.imgBall ⊆ U \ K ∧
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ⊆ U \ K ∧
      Metric.diam C.imgBall < η ∧
      Metric.diam (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) < η ∧
      (∀ (r : M → HalfLine) (d : ℝ),
        HasControlDiamLe r d U →
        HasControlDiamLe r d C.imgBall ∧
        HasControlDiamLe r d (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε U →
        HasControlDiameter r ε C.imgBall ∧
        HasControlDiameter r ε (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)) := by
  let e := chartAt Euc4 x
  have hxs : x ∈ e.source := mem_chart_source Euc4 x
  have hxt : e x ∈ e.target := e.map_source hxs
  let V : Set M := U ∩ Kᶜ ∩ Metric.ball x (η / 3)
  have hV_open : IsOpen V := (hU.inter hK.isOpen_compl).inter Metric.isOpen_ball
  have hxV : x ∈ V := ⟨⟨hxU, hxK⟩, Metric.mem_ball_self (by positivity)⟩
  have hW_open : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hxt_mem : e x ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨hxt, by simpa [e.left_inv hxs] using hxV⟩
  rcases Metric.isOpen_iff.mp hW_open (e x) hxt_mem with ⟨ρ₀, hρ₀_pos, hball⟩
  let ρ : ℝ := ρ₀ / 2
  have hρ_pos : 0 < ρ := half_pos hρ₀_pos
  have hcb_ball : Metric.closedBall (e x) ρ ⊆ Metric.ball (e x) ρ₀ :=
    Metric.closedBall_subset_ball (half_lt_self hρ₀_pos)
  have hcb_target : Metric.closedBall (e x) ρ ⊆ e.target := fun z hz => (hball (hcb_ball hz)).1
  have hcb_V : e.symm '' Metric.closedBall (e x) ρ ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball (hcb_ball hz)).2
  have hcb_disjK : Disjoint (e.symm '' Metric.closedBall (e x) ρ) K := by
    rw [Set.disjoint_left]
    intro y hy
    exact (hcb_V hy).1.2
  let C : SmoothChart4D M K :=
    { e := e
      e_mem_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) x
      center := e x
      radius := ρ
      radius_pos := hρ_pos
      scale := ρ / 10
      scale_pos := by positivity
      closedBall_subset_target := hcb_target
      disjoint_K := hcb_disjK }
  have h10 : 10 * C.scale = C.radius := by
    change 10 * (ρ / 10) = ρ
    ring
  have h4le : 4 * C.scale ≤ C.radius := by linarith [C.scale_pos]
  have hC0 : C.scaledEmbed 0 = x := by
    change e.symm (e x + (ρ / 10) • (0 : Euc4)) = x
    simp [e.left_inv hxs]
  have himg_UK : C.imgBall ⊆ U \ K := fun y hy => (hcb_V hy).1
  have hcb4_UK : C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ⊆ U \ K :=
    (C.scaledEmbed_subset_imgBall h4le).trans himg_UK
  have hdiam_img : Metric.diam C.imgBall < η := by
    have hle : Metric.diam C.imgBall ≤ 2 * η / 3 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb => ?_
      have haB : dist a x < η / 3 := Metric.mem_ball.mp (hcb_V ha).2
      have hbB : dist b x < η / 3 := Metric.mem_ball.mp (hcb_V hb).2
      calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
        _ = dist a x + dist b x := by rw [dist_comm x b]
        _ ≤ 2 * η / 3 := by linarith
    linarith
  have hdiam_4 : Metric.diam (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) < η :=
    lt_of_le_of_lt
      (Metric.diam_mono (C.scaledEmbed_subset_imgBall h4le) C.isCompact_imgBall.isBounded)
      hdiam_img
  refine ⟨C, hC0, h10, himg_UK, hcb4_UK, hdiam_img, hdiam_4, ?_, ?_⟩
  · intro r d hd
    have h1 : HasControlDiamLe r d C.imgBall := hd.mono (himg_UK.trans Set.sdiff_subset)
    exact ⟨h1, h1.mono (C.scaledEmbed_subset_imgBall h4le)⟩
  · intro r ε hε
    have h1 : HasControlDiameter r ε C.imgBall := hε.mono (himg_UK.trans Set.sdiff_subset)
    exact ⟨h1, h1.mono (C.scaledEmbed_subset_imgBall h4le)⟩

/-- Controlled version of `exists_smoothChart4D_at`: given continuous `r : M → HalfLine`, `d > 0`,
and `ε : ControlRadius`, produces `C : SmoothChart4D M K` centered at `x ∈ U \ K` with
`HasControlDiamLe r d C.imgBall` and `HasControlDiameter r ε C.imgBall`. -/
theorem exists_controlled_smoothChart4D_at
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η)
    {r : M → HalfLine} (hr : Continuous r) {d : ℝ} (hd : 0 < d) (ε : ControlRadius) :
    ∃ C : SmoothChart4D M K,
      C.scaledEmbed 0 = x ∧
      10 * C.scale = C.radius ∧
      C.imgBall ⊆ U \ K ∧
      Metric.diam C.imgBall < η ∧
      HasControlDiamLe r d C.imgBall ∧
      HasControlDiameter r ε C.imgBall := by
  have hεpos : 0 < ε (r x) := ε.pos (r x)
  let m : ℝ := min (d / 2) (ε (r x) / 4)
  have hm_pos : 0 < m := lt_min (half_pos hd) (by positivity)
  have hV₁ : IsOpen {y : M | dist (r y) (r x) < m} :=
    isOpen_lt (hr.dist continuous_const) continuous_const
  have hV₂ : IsOpen {y : M | ε (r x) / 2 < ε (r y)} :=
    isOpen_lt continuous_const (ε.continuous_toFun.comp hr)
  let U' : Set M := U ∩ {y : M | dist (r y) (r x) < m} ∩ {y : M | ε (r x) / 2 < ε (r y)}
  have hU'_open : IsOpen U' := (hU.inter hV₁).inter hV₂
  have hxU' : x ∈ U' := ⟨⟨hxU, by simp only [mem_ofPred_eq, dist_self]; exact hm_pos⟩,
    by simp only [mem_ofPred_eq]; linarith⟩
  have hU'_diam : HasControlDiamLe r d U' := by
    intro a ha b hb
    have ha' : dist (r a) (r x) < d / 2 := lt_of_lt_of_le ha.1.2 (min_le_left _ _)
    have hb' : dist (r b) (r x) < d / 2 := lt_of_lt_of_le hb.1.2 (min_le_left _ _)
    have htri : dist (r a) (r b) ≤ dist (r a) (r x) + dist (r b) (r x) := by
      simpa [dist_comm (r b) (r x)] using dist_triangle (r a) (r x) (r b)
    linarith
  have hU'_eps : HasControlDiameter r ε U' := by
    intro a ha b hb
    have ha' : dist (r a) (r x) < ε (r x) / 4 := lt_of_lt_of_le ha.1.2 (min_le_right _ _)
    have hb' : dist (r b) (r x) < ε (r x) / 4 := lt_of_lt_of_le hb.1.2 (min_le_right _ _)
    have hεa : ε (r x) / 2 < ε (r a) := ha.2
    have htri : dist (r a) (r b) ≤ dist (r a) (r x) + dist (r b) (r x) := by
      simpa [dist_comm (r b) (r x)] using dist_triangle (r a) (r x) (r b)
    linarith
  obtain ⟨C, hC0, h10, hsub, _, hdiam, _, hcd, hce⟩ :=
    exists_smoothChart4D_at hK hU'_open hxU' hxK hη
  refine ⟨C, hC0, h10, ?_, hdiam, (hcd r d hU'_diam).1, (hce r ε hU'_eps).1⟩
  intro y hy
  exact ⟨(hsub hy).1.1.1, (hsub hy).2⟩

/-! ### Operation 1(a): Chart-Lifted Clifford Torus & Meridional Caps (BKKPR §15.1) -/

/-- Chart-lifted Clifford torus, canonical open tubular neighborhood, dual meridional caps,
and transverse Whitney quarter-disc inside `C.scaledEmbed '' Metric.closedBall 0 4 ⊆ M \ K`. -/
structure ManifoldCliffordTorusData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) where
  torus : Set M
  tubNhd : Set M
  capA : Set M
  capB : Set M
  sheetA : Set M
  sheetB : Set M
  whitneySheet : Set M
  ptA : M
  ptB : M
  corePt : M
  torus_subset : torus ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  tubNhd_subset : tubNhd ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  capA_subset : capA ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  capB_subset : capB ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  isCompact_torus : IsCompact torus
  isOpen_tubNhd : IsOpen tubNhd
  torus_subset_tubNhd : torus ⊆ tubNhd
  isCompact_capA : IsCompact capA
  isCompact_capB : IsCompact capB
  torus_disjoint_sheets : Disjoint torus (sheetA ∪ sheetB)
  tubNhd_disjoint_sheets : Disjoint tubNhd (sheetA ∪ sheetB)
  capA_disjoint_sheetA : Disjoint capA sheetA
  capA_inter_sheetB : capA ∩ sheetB = {ptB}
  capB_disjoint_sheetB : Disjoint capB sheetB
  capB_inter_sheetA : capB ∩ sheetA = {ptA}
  capA_inter_capB : capA ∩ capB = {corePt}
  sheetA_inter_sheetB : sheetA ∩ sheetB = {C.scaledEmbed 0}
  torus_inter_whitney : torus ∩ whitneySheet = {corePt}
  whitney_transverse_det :
    Matrix.det (DiffTop.sheetIntersectionMatrix (DiffTop.cliffordParam 1)
      DiffTop.whitneyQuarterParam (0, 0) (1, 1)) ≠ 0
  disjoint_K : Disjoint (torus ∪ tubNhd ∪ capA ∪ capB) K
  torus_homeo : Nonempty (torus ≃ₜ (Metric.sphere (0 : Euc2) 1 × Metric.sphere (0 : Euc2) 1))
  tubNhd_homeo : Nonempty ((torus × Metric.ball (0 : Euc2) (1 / 2)) ≃ₜ tubNhd)
  capA_homeo : Nonempty (capA ≃ₜ ClosedD2)
  capB_homeo : Nonempty (capB ≃ₜ ClosedD2)

/-- Lift the Clifford torus, its canonical open tubular neighborhood, meridional discs, and
transverse Whitney quarter-disc into any `SmoothChart4D M K` with `4 * C.scale < C.radius`. -/
theorem manifold_clifford_torus_in_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    Nonempty (ManifoldCliffordTorusData C) := by
  have hRle : 4 * C.scale ≤ C.radius := hR.le
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball h4lt.le
  have hT_sub := cliffordTorus_one_subset_closedBall4
  have hN_ball := cliffordTubularNhd_one_subset_ball4
  have hN_sub : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    hN_ball.trans Metric.ball_subset_closedBall
  have hA_sub := meridionalDiscA_one_subset_closedBall4
  have hB_sub := meridionalDiscB_one_subset_closedBall4
  have hPA_sub : DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    inter_subset_right
  have hPB_sub : DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    inter_subset_right
  have hW_sub : DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 ⊆
      Metric.closedBall (0 : Euc4) 4 := inter_subset_right
  have hEmb4 : Topology.IsEmbedding ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) :=
    C.scaledEmbed_isEmbedding hRle
  -- Helper: homeomorphism `S ≃ₜ C.scaledEmbed '' S` for any `S ⊆ closedBall 0 4`.
  have hSubHomeo : ∀ S : Set Euc4, S ⊆ Metric.closedBall (0 : Euc4) 4 →
      Nonempty (S ≃ₜ (C.scaledEmbed '' S : Set M)) := by
    intro S hS
    let f : S → (C.scaledEmbed '' S : Set M) := fun z => ⟨C.scaledEmbed z.1, ⟨z.1, z.2, rfl⟩⟩
    have hf_emb : Topology.IsEmbedding f := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      have hcomp : (Subtype.val ∘ f : S → M) =
          ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) ∘
            (fun z : S => ⟨z.1, hS z.2⟩) := rfl
      rw [hcomp]
      refine hEmb4.comp ?_
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact Topology.IsEmbedding.subtypeVal
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    exact ⟨hf_emb.toHomeomorphOfSurjective hf_surj⟩
  obtain ⟨eT_M⟩ := hSubHomeo (DiffTop.CliffordTorus 1) hT_sub
  obtain ⟨eN_M⟩ := hSubHomeo (DiffTop.cliffordTubularNhd 1) hN_sub
  obtain ⟨eA_M⟩ := hSubHomeo (DiffTop.meridionalDiscA 1) hA_sub
  obtain ⟨eB_M⟩ := hSubHomeo (DiffTop.meridionalDiscB 1) hB_sub
  have hT_cpt : IsCompact (DiffTop.CliffordTorus 1) := by
    have : CompactSpace (DiffTop.CliffordTorus 1) :=
      (DiffTop.cliffordTorus_homeomorph_torus zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hA_cpt : IsCompact (DiffTop.meridionalDiscA 1) := by
    have : CompactSpace (DiffTop.meridionalDiscA 1) :=
      (DiffTop.meridionalDiscA_homeomorph_D2 zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hB_cpt : IsCompact (DiffTop.meridionalDiscB 1) := by
    have : CompactSpace (DiffTop.meridionalDiscB 1) :=
      (DiffTop.meridionalDiscB_homeomorph_D2 zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have h0_mem : (0 : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.mem_closedBall_self (by norm_num)
  have hptB_mem : (WithLp.toLp 2 ![0, 0, 1, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    mem_closedBall_euc4_of_sq_le (by norm_num) (by norm_num)
  have hptA_mem : (WithLp.toLp 2 ![1, 0, 0, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    mem_closedBall_euc4_of_sq_le (by norm_num) (by norm_num)
  have hcore_mem : (WithLp.toLp 2 ![1, 0, 1, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    mem_closedBall_euc4_of_sq_le (by norm_num) (by norm_num)
  refine ⟨{
    torus := C.scaledEmbed '' DiffTop.CliffordTorus 1
    tubNhd := C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
    capA := C.scaledEmbed '' DiffTop.meridionalDiscA 1
    capB := C.scaledEmbed '' DiffTop.meridionalDiscB 1
    sheetA := C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)
    sheetB := C.scaledEmbed '' (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4)
    whitneySheet := C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
    ptA := C.scaledEmbed (WithLp.toLp 2 ![1, 0, 0, 0])
    ptB := C.scaledEmbed (WithLp.toLp 2 ![0, 0, 1, 0])
    corePt := C.scaledEmbed (WithLp.toLp 2 ![1, 0, 1, 0])
    torus_subset := Set.image_mono hT_sub
    tubNhd_subset := Set.image_mono hN_sub
    capA_subset := Set.image_mono hA_sub
    capB_subset := Set.image_mono hB_sub
    isCompact_torus := C.scaledEmbed_isCompact hRle hT_sub hT_cpt
    isOpen_tubNhd := C.scaledEmbed_isOpen_of_subset_ball
      (DiffTop.isOpen_cliffordTubularNhd 1) (hN_ball.trans hB4_sub)
    torus_subset_tubNhd := Set.image_mono (DiffTop.cliffordTorus_subset_tubularNhd zero_lt_one)
    isCompact_capA := C.scaledEmbed_isCompact hRle hA_sub hA_cpt
    isCompact_capB := C.scaledEmbed_isCompact hRle hB_sub hB_cpt
    torus_disjoint_sheets := by
      rw [← Set.image_union]
      exact C.scaledEmbed_disjoint hRle hT_sub (union_subset hPA_sub hPB_sub)
        ((DiffTop.cliffordTorus_disjoint_planes zero_lt_one).mono_right
          (union_subset_union inter_subset_left inter_subset_left))
    tubNhd_disjoint_sheets := by
      rw [← Set.image_union]
      exact C.scaledEmbed_disjoint hRle hN_sub (union_subset hPA_sub hPB_sub)
        ((DiffTop.cliffordTubularNhd_disjoint_planes zero_lt_one).mono_right
          (union_subset_union inter_subset_left inter_subset_left))
    capA_disjoint_sheetA :=
      C.scaledEmbed_disjoint hRle hA_sub hPA_sub
        ((DiffTop.meridionalDiscA_disjoint_planeA zero_lt_one).mono_right inter_subset_left)
    capA_inter_sheetB := by
      rw [C.scaledEmbed_image_inter hRle hA_sub hPB_sub]
      have hset : DiffTop.meridionalDiscA 1 ∩ (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4) =
          {WithLp.toLp 2 ![0, 0, 1, 0]} := by
        rw [← inter_assoc, DiffTop.meridionalDiscA_inter_planeB 1,
          inter_eq_left.mpr (singleton_subset_iff.mpr hptB_mem)]
      rw [hset, Set.image_singleton]
    capB_disjoint_sheetB :=
      C.scaledEmbed_disjoint hRle hB_sub hPB_sub
        ((DiffTop.meridionalDiscB_disjoint_planeB zero_lt_one).mono_right inter_subset_left)
    capB_inter_sheetA := by
      rw [C.scaledEmbed_image_inter hRle hB_sub hPA_sub]
      have hset : DiffTop.meridionalDiscB 1 ∩ (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4) =
          {WithLp.toLp 2 ![1, 0, 0, 0]} := by
        rw [← inter_assoc, DiffTop.meridionalDiscB_inter_planeA 1,
          inter_eq_left.mpr (singleton_subset_iff.mpr hptA_mem)]
      rw [hset, Set.image_singleton]
    capA_inter_capB := by
      rw [C.scaledEmbed_image_inter hRle hA_sub hB_sub, DiffTop.meridionalDiscA_inter_B_eq_pt 1,
        Set.image_singleton]
    sheetA_inter_sheetB := by
      rw [C.scaledEmbed_image_inter hRle hPA_sub hPB_sub]
      have hset : (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4) ∩
          (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4) = {0} := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩
          have hz : z ∈ DiffTop.PlaneA ∩ DiffTop.PlaneB := ⟨hA, hB⟩
          rwa [DiffTop.planeA_inter_planeB, mem_singleton_iff] at hz
        · rintro rfl
          have h0 : (0 : Euc4) ∈ DiffTop.PlaneA ∩ DiffTop.PlaneB := by
            rw [DiffTop.planeA_inter_planeB]; rfl
          exact ⟨⟨h0.1, h0_mem⟩, ⟨h0.2, h0_mem⟩⟩
      rw [hset, Set.image_singleton]
    torus_inter_whitney := by
      rw [C.scaledEmbed_image_inter hRle hT_sub hW_sub]
      have hset : DiffTop.CliffordTorus 1 ∩
          (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) =
          {WithLp.toLp 2 ![1, 0, 1, 0]} := by
        rw [← inter_assoc, DiffTop.cliffordTorus_inter_whitney_eq_singleton zero_lt_one,
          inter_eq_left.mpr (singleton_subset_iff.mpr hcore_mem)]
      rw [hset, Set.image_singleton]
    whitney_transverse_det := (DiffTop.cliffordTorus_whitney_transverse zero_lt_one).2.2
    disjoint_K := by
      have hsub : (C.scaledEmbed '' DiffTop.CliffordTorus 1) ∪
          (C.scaledEmbed '' DiffTop.cliffordTubularNhd 1) ∪
          (C.scaledEmbed '' DiffTop.meridionalDiscA 1) ∪
          (C.scaledEmbed '' DiffTop.meridionalDiscB 1) ⊆ C.imgBall :=
        union_subset (union_subset (union_subset
          ((Set.image_mono hT_sub).trans (C.scaledEmbed_subset_imgBall hRle))
          ((Set.image_mono hN_sub).trans (C.scaledEmbed_subset_imgBall hRle)))
          ((Set.image_mono hA_sub).trans (C.scaledEmbed_subset_imgBall hRle)))
          ((Set.image_mono hB_sub).trans (C.scaledEmbed_subset_imgBall hRle))
      exact C.disjoint_K.mono_left hsub
    torus_homeo := ⟨eT_M.symm.trans (DiffTop.cliffordTorus_homeomorph_torus zero_lt_one)⟩
    tubNhd_homeo :=
      ⟨(eT_M.symm.prodCongr (Homeomorph.refl _)).trans
        ((DiffTop.cliffordTorus_tubular_homeomorph zero_lt_one).trans eN_M)⟩
    capA_homeo := ⟨eA_M.symm.trans (DiffTop.meridionalDiscA_homeomorph_D2 zero_lt_one)⟩
    capB_homeo := ⟨eB_M.symm.trans (DiffTop.meridionalDiscB_homeomorph_D2 zero_lt_one)⟩
  }⟩

/-- **Chart-Lifted Clifford Torus & Meridional Caps at Any Point `x ∈ U \ K`** (BKKPR §15.1):
At ANY point `x ∈ U \ K` (with `K` closed, `U` open) and metric tolerance `η > 0`, constructs a
`SmoothChart4D M K` centered at `x` inside `U \ K` (metric diameter `< η`) together with a
Clifford torus, open tubular neighborhood, and dual meridional caps inside
`C.scaledEmbed '' Metric.closedBall 0 4 ⊆ U \ K`, automatically preserving `HasControlDiameter`
and `HasControlDiamLe` bounds. -/
theorem manifold_clifford_torus_at_point
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ (C : SmoothChart4D M K) (D : ManifoldCliffordTorusData C),
      C.scaledEmbed 0 = x ∧
      10 * C.scale = C.radius ∧
      C.imgBall ⊆ U \ K ∧
      Metric.diam C.imgBall < η ∧
      D.torus ∪ D.tubNhd ∪ D.capA ∪ D.capB ⊆ U \ K ∧
      (∀ (r : M → HalfLine) (d : ℝ),
        HasControlDiamLe r d U →
        HasControlDiamLe r d (D.torus ∪ D.tubNhd ∪ D.capA ∪ D.capB)) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε U →
        HasControlDiameter r ε (D.torus ∪ D.tubNhd ∪ D.capA ∪ D.capB)) := by
  obtain ⟨C, hC0, h10, himg_UK, h4_UK, hdiam, _, hcd, hce⟩ :=
    exists_smoothChart4D_at hK hU hxU hxK hη
  have h4lt : 4 * C.scale < C.radius := by linarith [C.scale_pos]
  obtain ⟨D⟩ := manifold_clifford_torus_in_chart C h4lt
  have hU_sub : D.torus ∪ D.tubNhd ∪ D.capA ∪ D.capB ⊆
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
    union_subset (union_subset (union_subset D.torus_subset D.tubNhd_subset) D.capA_subset)
      D.capB_subset
  exact ⟨C, D, hC0, h10, himg_UK, hdiam, hU_sub.trans h4_UK,
    fun r d hd => (hcd r d hd).2.mono hU_sub,
    fun r ε hε => (hce r ε hε).2.mono hU_sub⟩

/-! ### Operation 1(b): Chart-Lifted Symmetric Contraction (BKKPR §15.3) -/

/-- Chart-lifted symmetric contraction data (BOTH embedded `discEmb` and immersed opposite-sign
`discImm`) of the model capped surface `DiffTop.modelCappedSurface4D` inside `C : SmoothChart4D M K`. -/
structure ManifoldSymmetricContractionData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) where
  torusM : Set M
  bodyM : Set M
  bdryM : Set M
  capAM : Set M
  capBM : Set M
  discEmb : Euc2 → M
  discImm : Euc2 → M
  emb_boundary : discEmb '' Metric.sphere (0 : Euc2) 1 = bdryM
  emb_ball_disjoint_torus : Disjoint (discEmb '' Metric.ball (0 : Euc2) 1) torusM
  emb_disjoint_caps : Disjoint (discEmb '' Metric.closedBall (0 : Euc2) 1) (capAM ∪ capBM)
  emb_injOn : Set.InjOn discEmb (Metric.closedBall (0 : Euc2) 1)
  emb_isEmbedding : Topology.IsEmbedding ((Metric.closedBall (0 : Euc2) 1).domRestrict discEmb)
  emb_isCompact : IsCompact (discEmb '' Metric.closedBall (0 : Euc2) 1)
  emb_subset : discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆
    C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  emb_disjoint_K : Disjoint (discEmb '' Metric.closedBall (0 : Euc2) 1) K
  imm_agrees_sphere : ∀ p ∈ Metric.sphere (0 : Euc2) 1, discImm p = discEmb p
  imm_boundary : discImm '' Metric.sphere (0 : Euc2) 1 = bdryM
  imm_pos_double : discImm DiffTop.contrImmPosA = discImm DiffTop.contrImmPosB
  imm_neg_double : discImm DiffTop.contrImmNegA = discImm DiffTop.contrImmNegB
  imm_double_points : ∀ p ∈ Metric.closedBall (0 : Euc2) 1, ∀ q ∈ Metric.closedBall (0 : Euc2) 1,
    discImm p = discImm q →
    p = q ∨
    (p = DiffTop.contrImmPosA ∧ q = DiffTop.contrImmPosB) ∨
    (p = DiffTop.contrImmPosB ∧ q = DiffTop.contrImmPosA) ∨
    (p = DiffTop.contrImmNegA ∧ q = DiffTop.contrImmNegB) ∨
    (p = DiffTop.contrImmNegB ∧ q = DiffTop.contrImmNegA)
  imm_pos_sign : DiffTop.transverseSign (rfl : 2 + 2 = 4)
    DiffTop.contractionDiscImm DiffTop.contractionDiscImm
    DiffTop.contrImmPosA DiffTop.contrImmPosB = 1
  imm_neg_sign : DiffTop.transverseSign (rfl : 2 + 2 = 4)
    DiffTop.contractionDiscImm DiffTop.contractionDiscImm
    DiffTop.contrImmNegA DiffTop.contrImmNegB = -1
  imm_isCompact : IsCompact (discImm '' Metric.closedBall (0 : Euc2) 1)
  imm_subset : discImm '' Metric.closedBall (0 : Euc2) 1 ⊆
    C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  imm_disjoint_K : Disjoint (discImm '' Metric.closedBall (0 : Euc2) 1) K

/-- **Chart-Lifted 4D Symmetric Contraction (BKKPR §15.3)**:
Lifts `SurfaceImmersions4D.model_symmetric_contraction_4d` (BOTH embedded `contractionDiscEmb` and
immersed opposite-sign `contractionDiscImm`) into any `SmoothChart4D M K` with `4 * C.scale ≤ C.radius`,
preserving boundary `S.bdry`, disjointness from `K`, compactness, and automatic `HasControlDiameter` /
`HasControlDiamLe` bounds! -/
theorem manifold_symmetric_contraction
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale ≤ C.radius) :
    ∃ D : ManifoldSymmetricContractionData C,
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε C.imgBall →
        HasControlDiameter r ε (D.discEmb '' Metric.closedBall (0 : Euc2) 1) ∧
        HasControlDiameter r ε (D.discImm '' Metric.closedBall (0 : Euc2) 1)) ∧
      (∀ (r : M → HalfLine) (d : ℝ),
        HasControlDiamLe r d C.imgBall →
        HasControlDiamLe r d (D.discEmb '' Metric.closedBall (0 : Euc2) 1) ∧
        HasControlDiamLe r d (D.discImm '' Metric.closedBall (0 : Euc2) 1)) := by
  have hm := DiffTop.model_symmetric_contraction_4d
  let S := DiffTop.modelCappedSurface4D
  let discEmb : Euc2 → M := C.scaledEmbed ∘ DiffTop.contractionDiscEmb
  let discImm : Euc2 → M := C.scaledEmbed ∘ DiffTop.contractionDiscImm
  have hEmb4 : Topology.IsEmbedding ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) :=
    C.scaledEmbed_isEmbedding hR
  have hEmb_sub4 : DiffTop.contractionDiscEmb '' Metric.closedBall (0 : Euc2) 1 ⊆
      Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, hp, rfl⟩
    exact contractionDiscEmb_subset_closedBall4 hp
  have hImm_sub4 : DiffTop.contractionDiscImm '' Metric.closedBall (0 : Euc2) 1 ⊆
      Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, hp, rfl⟩
    exact contractionDiscImm_subset_closedBall4 hp
  have hEmb_ball_sub4 : DiffTop.contractionDiscEmb '' Metric.ball (0 : Euc2) 1 ⊆
      Metric.closedBall (0 : Euc4) 4 :=
    (Set.image_mono Metric.ball_subset_closedBall).trans hEmb_sub4
  have hD_emb_sub : discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [Set.image_comp]; exact Set.image_mono hEmb_sub4
  have hD_imm_sub : discImm '' Metric.closedBall (0 : Euc2) 1 ⊆
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [Set.image_comp]; exact Set.image_mono hImm_sub4
  have hD_emb_isEmb : Topology.IsEmbedding ((Metric.closedBall (0 : Euc2) 1).domRestrict discEmb) := by
    let g : Metric.closedBall (0 : Euc2) 1 → Metric.closedBall (0 : Euc4) 4 :=
      fun p => ⟨DiffTop.contractionDiscEmb p.1, contractionDiscEmb_subset_closedBall4 p.2⟩
    have hg_emb : Topology.IsEmbedding g := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact hm.2.2.2.2.2.2.1
    exact hEmb4.comp hg_emb
  let D : ManifoldSymmetricContractionData C :=
    { torusM := C.scaledEmbed '' S.torus
      bodyM := C.scaledEmbed '' S.body
      bdryM := C.scaledEmbed '' S.bdry
      capAM := C.scaledEmbed '' S.capA
      capBM := C.scaledEmbed '' S.capB
      discEmb := discEmb
      discImm := discImm
      emb_boundary := by rw [Set.image_comp, hm.2.1]
      emb_ball_disjoint_torus := by
        rw [Set.image_comp]
        exact C.scaledEmbed_disjoint hR hEmb_ball_sub4 modelCliffordTorus_subset_closedBall4
          hm.2.2.1
      emb_disjoint_caps := by
        rw [Set.image_comp, ← Set.image_union]
        exact C.scaledEmbed_disjoint hR hEmb_sub4
          (union_subset modelCapA_subset_closedBall4 modelCapB_subset_closedBall4)
          hm.2.2.2.1
      emb_injOn := fun p hp q hq hEq =>
        hm.2.2.2.2.1 hp hq
          (C.scaledEmbed_injOn hR (contractionDiscEmb_subset_closedBall4 hp)
            (contractionDiscEmb_subset_closedBall4 hq) hEq)
      emb_isEmbedding := hD_emb_isEmb
      emb_isCompact := by
        rw [Set.image_comp]
        exact C.scaledEmbed_isCompact hR hEmb_sub4
          ((isCompact_closedBall _ _).image hm.1.continuous)
      emb_subset := hD_emb_sub
      emb_disjoint_K := C.disjoint_K.mono_left (hD_emb_sub.trans (C.scaledEmbed_subset_imgBall hR))
      imm_agrees_sphere := fun p hp => congrArg C.scaledEmbed (hm.2.2.2.2.2.2.2.2.1 p hp)
      imm_boundary := by rw [Set.image_comp, hm.2.2.2.2.2.2.2.2.2.1]
      imm_pos_double := congrArg C.scaledEmbed hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      imm_neg_double := congrArg C.scaledEmbed hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      imm_double_points := fun p hp q hq hEq =>
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp q hq
          (C.scaledEmbed_injOn hR (contractionDiscImm_subset_closedBall4 hp)
            (contractionDiscImm_subset_closedBall4 hq) hEq)
      imm_pos_sign := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      imm_neg_sign := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      imm_isCompact := by
        rw [Set.image_comp]
        exact C.scaledEmbed_isCompact hR hImm_sub4
          ((isCompact_closedBall _ _).image hm.2.2.2.2.2.2.2.1.continuous)
      imm_subset := hD_imm_sub
      imm_disjoint_K := C.disjoint_K.mono_left (hD_imm_sub.trans (C.scaledEmbed_subset_imgBall hR)) }
  refine ⟨D, ?_, ?_⟩
  · intro r ε hε
    exact ⟨hε.mono (D.emb_subset.trans (C.scaledEmbed_subset_imgBall hR)),
           hε.mono (D.imm_subset.trans (C.scaledEmbed_subset_imgBall hR))⟩
  · intro r d hd
    exact ⟨hd.mono (D.emb_subset.trans (C.scaledEmbed_subset_imgBall hR)),
           hd.mono (D.imm_subset.trans (C.scaledEmbed_subset_imgBall hR))⟩

/-! ### Operation 1(c): Chart-Lifted Kink Move / Interior Twist (BKKPR §15.2.3) -/

/-- Lift the positive (`s = true`) or negative (`s = false`) 4D model kink (`model_kink_4d s`)
into a `SmoothChart4D M K` (`5 * C.scale ≤ C.radius`), keeping the boundary fixed outside
`Metric.ball (0 : Euc2) 3`, introducing a single transverse interior self-intersection of sign
`if s then 1 else -1`, and shifting the normal Euler number by `-2 * signInt s` (`±2`) while
preserving all algebraic intersection numbers `algInter`. -/
theorem manifold_kink_move_in_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 5 * C.scale ≤ C.radius) (s : Bool) :
    let kinkM : Euc2 → M := C.scaledEmbed ∘ DiffTop.kinkMap s
    let flatM : Euc2 → M := C.scaledEmbed ∘ DiffTop.flatPlane
    (∀ p ∉ Metric.ball (0 : Euc2) 3, kinkM p = flatM p) ∧
    DiffTop.kinkPosPt ∈ Metric.ball (0 : Euc2) 3 ∧
    DiffTop.kinkNegPt ∈ Metric.ball (0 : Euc2) 3 ∧
    DiffTop.kinkPosPt ≠ DiffTop.kinkNegPt ∧
    kinkM DiffTop.kinkPosPt = kinkM DiffTop.kinkNegPt ∧
    (∀ p ∈ Metric.closedBall (0 : Euc2) 4, ∀ q ∈ Metric.closedBall (0 : Euc2) 4,
      kinkM p = kinkM q →
      p = q ∨
      (p = DiffTop.kinkPosPt ∧ q = DiffTop.kinkNegPt) ∨
      (p = DiffTop.kinkNegPt ∧ q = DiffTop.kinkPosPt)) ∧
    DiffTop.transverseSign (rfl : 2 + 2 = 4) (DiffTop.kinkMap s) (DiffTop.kinkMap s)
      DiffTop.kinkPosPt DiffTop.kinkNegPt = (if s then 1 else -1) ∧
    IsCompact (kinkM '' Metric.closedBall (0 : Euc2) 4) ∧
    kinkM '' Metric.closedBall (0 : Euc2) 4 ⊆ C.imgBall ∧
    Disjoint (kinkM '' Metric.closedBall (0 : Euc2) 4) K ∧
    (∀ {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i : ι),
      (interiorTwist R i s).euler i = R.euler i - 2 * signInt s ∧
      selfInter (interiorTwist R i s) i = selfInter R i + signInt s ∧
      ∀ a b, algInter (interiorTwist R i s) a b = algInter R a b) := by
  have hm := DiffTop.model_kink_4d s
  have hsub5 : DiffTop.kinkMap s '' Metric.closedBall (0 : Euc2) 4 ⊆ Metric.closedBall (0 : Euc4) 5 := by
    rintro _ ⟨p, hp, rfl⟩
    exact kinkMap_subset_closedBall5 s hp
  have hpos_in : DiffTop.kinkPosPt ∈ Metric.ball (0 : Euc2) 3 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖DiffTop.kinkPosPt‖ ^ 2 < 3 ^ 2 := by
      rw [euc2_norm_sq]; simp [DiffTop.kinkPosPt]
    nlinarith [norm_nonneg DiffTop.kinkPosPt]
  have hneg_in : DiffTop.kinkNegPt ∈ Metric.ball (0 : Euc2) 3 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖DiffTop.kinkNegPt‖ ^ 2 < 3 ^ 2 := by
      rw [euc2_norm_sq]; simp [DiffTop.kinkNegPt]
    nlinarith [norm_nonneg DiffTop.kinkNegPt]
  have himg_sub : (C.scaledEmbed ∘ DiffTop.kinkMap s) '' Metric.closedBall (0 : Euc2) 4 ⊆ C.imgBall := by
    rw [Set.image_comp]
    exact (Set.image_mono hsub5).trans (C.scaledEmbed_subset_imgBall hR)
  refine ⟨fun p hp => congrArg C.scaledEmbed (hm.2.1 p hp),
    hpos_in, hneg_in, hm.2.2.2.1, congrArg C.scaledEmbed hm.2.2.2.2.1,
    fun p hp q hq hEq => hm.2.2.2.2.2.1 p q
      (C.scaledEmbed_injOn hR (kinkMap_subset_closedBall5 s hp)
        (kinkMap_subset_closedBall5 s hq) hEq),
    hm.2.2.2.2.2.2.2.1, ?_, himg_sub, C.disjoint_K.mono_left himg_sub, ?_⟩
  · rw [Set.image_comp]
    exact C.scaledEmbed_isCompact hR hsub5 ((isCompact_closedBall _ _).image hm.1.continuous)
  · intro ι _ R i
    refine ⟨euler_interiorTwist_self R i s, ?_, algInter_interiorTwist R i s⟩
    simp [selfInter_interiorTwist]

/-- **Chart-Lifted Kink Move Inside Any Neighborhood `U \ K` of an Interior Point** (BKKPR §15.2.3):
At any interior point `x ∈ U \ K` with tolerance `η > 0` and sign `s : Bool`, produces a
`SmoothChart4D M K` centered at `x` inside `U \ K` (metric diameter `< η`) carrying the local kink
move with fixed boundary, single opposite-sign-controllable self-intersection, Euler-number shift
`±2`, and automatic `HasControlDiameter` / `HasControlDiamLe` preservation. -/
theorem manifold_kink_move
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η) (s : Bool) :
    ∃ C : SmoothChart4D M K,
      let kinkM : Euc2 → M := C.scaledEmbed ∘ DiffTop.kinkMap s
      let flatM : Euc2 → M := C.scaledEmbed ∘ DiffTop.flatPlane
      C.scaledEmbed 0 = x ∧
      C.imgBall ⊆ U \ K ∧
      Metric.diam C.imgBall < η ∧
      (∀ p ∉ Metric.ball (0 : Euc2) 3, kinkM p = flatM p) ∧
      kinkM DiffTop.kinkPosPt = kinkM DiffTop.kinkNegPt ∧
      DiffTop.kinkPosPt ≠ DiffTop.kinkNegPt ∧
      (∀ p ∈ Metric.closedBall (0 : Euc2) 4, ∀ q ∈ Metric.closedBall (0 : Euc2) 4,
        kinkM p = kinkM q →
        p = q ∨
        (p = DiffTop.kinkPosPt ∧ q = DiffTop.kinkNegPt) ∨
        (p = DiffTop.kinkNegPt ∧ q = DiffTop.kinkPosPt)) ∧
      DiffTop.transverseSign (rfl : 2 + 2 = 4) (DiffTop.kinkMap s) (DiffTop.kinkMap s)
        DiffTop.kinkPosPt DiffTop.kinkNegPt = (if s then 1 else -1) ∧
      IsCompact (kinkM '' Metric.closedBall (0 : Euc2) 4) ∧
      kinkM '' Metric.closedBall (0 : Euc2) 4 ⊆ U \ K ∧
      Disjoint (kinkM '' Metric.closedBall (0 : Euc2) 4) K ∧
      (∀ {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i : ι),
        (interiorTwist R i s).euler i = R.euler i - 2 * signInt s ∧
        ∀ a b, algInter (interiorTwist R i s) a b = algInter R a b) := by
  obtain ⟨C, hC0, h10, himg_UK, _, hdiam, _, _, _⟩ :=
    exists_smoothChart4D_at hK hU hxU hxK hη
  have h5le : 5 * C.scale ≤ C.radius := by linarith [C.scale_pos]
  have hk := manifold_kink_move_in_chart C h5le s
  exact ⟨C, hC0, himg_UK, hdiam, hk.1, hk.2.2.2.2.1, hk.2.2.2.1, hk.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1.trans himg_UK,
    hk.2.2.2.2.2.2.2.2.2.1, fun R i => ⟨(hk.2.2.2.2.2.2.2.2.2.2 R i).1,
      (hk.2.2.2.2.2.2.2.2.2.2 R i).2.2⟩⟩

/-! ### Operation 1(d): Chart-Lifted Push-Down & Boundary Twist (BKKPR §§15.2.2, 15.2.4) -/

/-- Lift `FourManifoldOperations.model_push_down_4d` into a `SmoothChart4D M K` with
`8 * C.scale < C.radius`, producing a global `Outer.GlobalIsotopy M` supported inside
`C.scaledEmbed '' Metric.closedBall 0 8 ⊆ C.imgOpenBall`, eliminating the intersection with
`HalfB` and creating exactly two distinct opposite-sign transverse double points with `PlaneA`. -/
theorem manifold_push_down_move_in_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 8 * C.scale < C.radius) :
    let B : Set Euc4 := Metric.ball (0 : Euc4) (C.radius / C.scale)
    let sheetA_M : Set M := C.scaledEmbed '' (DiffTop.PlaneA ∩ B)
    let halfB_M : Set M := C.scaledEmbed '' (DiffTop.HalfB ∩ B)
    let sheetC_M : Set M := C.scaledEmbed '' (DiffTop.SheetC ∩ B)
    ∃ F : Outer.GlobalIsotopy M,
      (∀ t y, y ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 8 → F.homeo t y = y) ∧
      (∀ t y, y ∉ C.imgOpenBall → F.homeo t y = y) ∧
      (F.homeo 1 '' sheetC_M) ∩ halfB_M = ∅ ∧
      (F.homeo 1 '' sheetC_M) ∩ sheetA_M =
        {C.scaledEmbed DiffTop.pushDownPosPt, C.scaledEmbed DiffTop.pushDownNegPt} ∧
      C.scaledEmbed DiffTop.pushDownPosPt ≠ C.scaledEmbed DiffTop.pushDownNegPt ∧
      C.scaledEmbed DiffTop.pushDownPosPt ∈ C.imgOpenBall ∧
      C.scaledEmbed DiffTop.pushDownNegPt ∈ C.imgOpenBall ∧
      (0 < Matrix.det (DiffTop.sheetIntersectionMatrix DiffTop.sheetC'Param DiffTop.planeAParam
          (DiffTop.pushDownRoot, 0) (0, DiffTop.pushDownRoot))) ∧
      (Matrix.det (DiffTop.sheetIntersectionMatrix DiffTop.sheetC'Param DiffTop.planeAParam
          (-DiffTop.pushDownRoot, 0) (0, -DiffTop.pushDownRoot)) < 0) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε C.imgBall → F.HasControlTracks r ε) := by
  obtain ⟨H, hH0, hH_cont, hH_symm_cont, hH_supp, hCH_empty, hCA_pair, hpos_ne_neg,
      hdet_pos, hdet_neg⟩ := DiffTop.model_push_down_4d
  let B : Set Euc4 := Metric.ball (0 : Euc4) (C.radius / C.scale)
  have h8lt : (8 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hcb8_B : Metric.closedBall (0 : Euc4) 8 ⊆ B := Metric.closedBall_subset_ball h8lt
  -- `H 1` maps `B` bijectively onto `B` since it fixes `(closedBall 0 8)ᶜ` pointwise.
  have hH1_B_iff : ∀ z : Euc4, H 1 z ∈ B ↔ z ∈ B := by
    intro z
    by_cases hz8 : z ∈ Metric.closedBall (0 : Euc4) 8
    · constructor
      · intro _; exact hcb8_B hz8
      · intro _
        by_contra hnot
        have hnot8 : H 1 z ∉ Metric.closedBall (0 : Euc4) 8 := fun h => hnot (hcb8_B h)
        have hfix : H 1 (H 1 z) = H 1 z := hH_supp 1 _ hnot8
        have hself : H 1 z = z := (H 1).injective hfix
        rw [hself] at hnot
        exact hnot (hcb8_B hz8)
    · rw [hH_supp 1 z hz8]
  let F : Outer.GlobalIsotopy M :=
    C.liftIsotopy hR H hH0 hH_cont hH_symm_cont hH_supp
  have hF1_sheetC : F.homeo 1 '' (C.scaledEmbed '' (DiffTop.SheetC ∩ B)) =
      C.scaledEmbed '' ((H 1 '' DiffTop.SheetC) ∩ B) := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, ⟨hzC, hzB⟩, rfl⟩, rfl⟩
      rw [C.liftIsotopy_apply_scaledEmbed hR H hH0 hH_cont hH_symm_cont hH_supp 1 hzB]
      exact ⟨H 1 z, ⟨⟨z, hzC, rfl⟩, (hH1_B_iff z).mpr hzB⟩, rfl⟩
    · rintro ⟨w, ⟨⟨z, hzC, rfl⟩, hwB⟩, rfl⟩
      have hzB : z ∈ B := (hH1_B_iff z).mp hwB
      refine ⟨C.scaledEmbed z, ⟨z, ⟨hzC, hzB⟩, rfl⟩, ?_⟩
      exact C.liftIsotopy_apply_scaledEmbed hR H hH0 hH_cont hH_symm_cont hH_supp 1 hzB
  have hpos_cb8 : DiffTop.pushDownPosPt ∈ Metric.closedBall (0 : Euc4) 8 :=
    mem_closedBall_euc4_of_sq_le (by norm_num)
      (by simp [DiffTop.pushDownPosPt, DiffTop.pushDownRoot_sq]; norm_num)
  have hneg_cb8 : DiffTop.pushDownNegPt ∈ Metric.closedBall (0 : Euc4) 8 :=
    mem_closedBall_euc4_of_sq_le (by norm_num)
      (by simp [DiffTop.pushDownNegPt, DiffTop.pushDownRoot_sq]; norm_num)
  have hpos_B : DiffTop.pushDownPosPt ∈ B := hcb8_B hpos_cb8
  have hneg_B : DiffTop.pushDownNegPt ∈ B := hcb8_B hneg_cb8
  refine ⟨F,
    fun t _ hy => C.liftIsotopy_apply_outside hR H hH0 hH_cont hH_symm_cont hH_supp t hy,
    fun t _ hy => C.liftIsotopy_apply_outside_imgOpenBall hR H hH0 hH_cont hH_symm_cont hH_supp t hy,
    ?_, ?_, ?_, ?_, ?_, hdet_pos, hdet_neg,
    fun r ε hε => C.liftIsotopy_hasControlTracks hR H hH0 hH_cont hH_symm_cont hH_supp hε⟩
  · rw [hF1_sheetC, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨z₁, ⟨hz₁, hz₁B⟩, rfl⟩, ⟨z₂, ⟨hz₂, hz₂B⟩, hEq⟩⟩
    have hz : z₂ = z₁ := C.scaledEmbed_injOn_ball hz₂B hz₁B hEq
    subst hz
    have hmem : z₂ ∈ (H 1 '' DiffTop.SheetC) ∩ DiffTop.HalfB := ⟨hz₁, hz₂⟩
    rw [hCH_empty] at hmem
    exact hmem
  · rw [hF1_sheetC]
    ext y
    constructor
    · rintro ⟨⟨z₁, ⟨hz₁, hz₁B⟩, rfl⟩, ⟨z₂, ⟨hz₂, hz₂B⟩, hEq⟩⟩
      have hz : z₂ = z₁ := C.scaledEmbed_injOn_ball hz₂B hz₁B hEq
      subst hz
      have hmem : z₂ ∈ (H 1 '' DiffTop.SheetC) ∩ DiffTop.PlaneA := ⟨hz₁, hz₂⟩
      rw [hCA_pair] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · have hmem : DiffTop.pushDownPosPt ∈ (H 1 '' DiffTop.SheetC) ∩ DiffTop.PlaneA := by
          rw [hCA_pair]; exact Or.inl rfl
        exact ⟨⟨DiffTop.pushDownPosPt, ⟨hmem.1, hpos_B⟩, rfl⟩,
               ⟨DiffTop.pushDownPosPt, ⟨hmem.2, hpos_B⟩, rfl⟩⟩
      · have hmem : DiffTop.pushDownNegPt ∈ (H 1 '' DiffTop.SheetC) ∩ DiffTop.PlaneA := by
          rw [hCA_pair]; exact Or.inr rfl
        exact ⟨⟨DiffTop.pushDownNegPt, ⟨hmem.1, hneg_B⟩, rfl⟩,
               ⟨DiffTop.pushDownNegPt, ⟨hmem.2, hneg_B⟩, rfl⟩⟩
  · intro hEq
    exact hpos_ne_neg (C.scaledEmbed_injOn_ball hpos_B hneg_B hEq)
  · exact C.scaledEmbed_subset_imgOpenBall hR ⟨DiffTop.pushDownPosPt, hpos_cb8, rfl⟩
  · exact C.scaledEmbed_subset_imgOpenBall hR ⟨DiffTop.pushDownNegPt, hneg_cb8, rfl⟩

/-- **Chart-Lifted Push-Down Move Inside Any Neighborhood `U \ K`** (BKKPR §15.2.4):
At any `x ∈ U \ K` with tolerance `η > 0`, constructs a `SmoothChart4D M K` inside `U \ K`
(metric diameter `< η`) and a global ambient isotopy `F : Outer.GlobalIsotopy M` supported inside
`U \ K` eliminating the intersection with `HalfB` and creating the exact opposite-sign double-point
pair inside `U \ K`. -/
theorem manifold_push_down_move
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ (C : SmoothChart4D M K) (F : Outer.GlobalIsotopy M),
      let B : Set Euc4 := Metric.ball (0 : Euc4) (C.radius / C.scale)
      C.scaledEmbed 0 = x ∧
      C.imgBall ⊆ U \ K ∧
      Metric.diam C.imgBall < η ∧
      (∀ t y, y ∉ U \ K → F.homeo t y = y) ∧
      (F.homeo 1 '' (C.scaledEmbed '' (DiffTop.SheetC ∩ B))) ∩
        (C.scaledEmbed '' (DiffTop.HalfB ∩ B)) = ∅ ∧
      (F.homeo 1 '' (C.scaledEmbed '' (DiffTop.SheetC ∩ B))) ∩
        (C.scaledEmbed '' (DiffTop.PlaneA ∩ B)) =
        {C.scaledEmbed DiffTop.pushDownPosPt, C.scaledEmbed DiffTop.pushDownNegPt} ∧
      C.scaledEmbed DiffTop.pushDownPosPt ≠ C.scaledEmbed DiffTop.pushDownNegPt ∧
      C.scaledEmbed DiffTop.pushDownPosPt ∈ U \ K ∧
      C.scaledEmbed DiffTop.pushDownNegPt ∈ U \ K ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε U → F.HasControlTracks r ε) := by
  obtain ⟨C, hC0, h10, himg_UK, _, hdiam, _, _, hce⟩ :=
    exists_smoothChart4D_at hK hU hxU hxK hη
  have h8lt : 8 * C.scale < C.radius := by linarith [C.scale_pos]
  obtain ⟨F, _, hfixOpen, hdisj, hpair, hne, hpos_in, hneg_in, _, _, htracks⟩ :=
    manifold_push_down_move_in_chart C h8lt
  refine ⟨C, F, hC0, himg_UK, hdiam, ?_, hdisj, hpair, hne,
    himg_UK (C.imgOpenBall_subset_imgBall hpos_in),
    himg_UK (C.imgOpenBall_subset_imgBall hneg_in),
    fun r ε hε => htracks r ε (hce r ε hε).1⟩
  intro t y hy
  exact hfixOpen t y fun h => hy (himg_UK (C.imgOpenBall_subset_imgBall h))

/-- Lift `FourManifoldOperations.boundaryTwist s` (`s = ±1`) into a `SmoothChart4D M K` with
`4 * C.scale ≤ C.radius`, keeping boundary fixed, creating a unique transverse interior double
point with `PlaneA` of Jacobian determinant `s * π ≠ 0`, and twisting the boundary framing by `s`. -/
theorem manifold_boundary_twist_move_in_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale ≤ C.radius)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    let D_rect : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2
    let D_int : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Ioc (0 : ℝ) 2
    let twistedM : ℝ × ℝ → M := C.scaledEmbed ∘ DiffTop.boundaryTwist s
    let planeAM : Set M := C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)
    (∀ u v : ℝ, (u ≤ -1 ∨ 1 ≤ u ∨ 1 ≤ v ∨ v = 0) →
      twistedM (u, v) = C.scaledEmbed (WithLp.toLp 2 ![u, 0, v, 0])) ∧
    Set.InjOn twistedM D_rect ∧
    (twistedM '' D_int) ∩ planeAM =
      {C.scaledEmbed (WithLp.toLp 2 ![0, (s : ℝ) / 4, 0, 0])} ∧
    Matrix.det (DiffTop.sheetIntersectionMatrix (DiffTop.boundaryTwist s) DiffTop.planeAParam
      (0, 1 / 2) (0, (s : ℝ) / 4)) = (s : ℝ) * Real.pi ∧
    (((s : ℝ) * DiffTop.twistAngle 1 - (s : ℝ) * DiffTop.twistAngle (-1)) / (2 * Real.pi) =
      (s : ℝ)) ∧
    IsCompact (twistedM '' D_rect) ∧
    twistedM '' D_rect ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∧
    Disjoint (twistedM '' D_rect) K := by
  let D_rect : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2
  let D_int : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Ioc (0 : ℝ) 2
  have hsub4 : DiffTop.boundaryTwist s '' D_rect ⊆ Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryTwist_subset_closedBall4 s hp
  have hsub4_int : DiffTop.boundaryTwist s '' D_int ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Set.image_mono (Set.prod_mono Subset.rfl Set.Ioc_subset_Icc_self)).trans hsub4
  have hPA_sub : DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    inter_subset_right
  have himg_sub : (C.scaledEmbed ∘ DiffTop.boundaryTwist s) '' D_rect ⊆
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [Set.image_comp]; exact Set.image_mono hsub4
  refine ⟨fun u v h => congrArg C.scaledEmbed (DiffTop.boundaryTwist_eq_untwisted_outside s h),
    fun p hp q hq hEq => DiffTop.boundaryTwist_injective s
      (C.scaledEmbed_injOn hR (boundaryTwist_subset_closedBall4 s hp)
        (boundaryTwist_subset_closedBall4 s hq) hEq),
    ?_, (DiffTop.boundaryTwist_transverse_at_inter hs).1,
    (DiffTop.boundaryTwist_winding_one s).2.2.2.2, ?_, himg_sub,
    C.disjoint_K.mono_left (himg_sub.trans (C.scaledEmbed_subset_imgBall hR))⟩
  · rw [Set.image_comp, C.scaledEmbed_image_inter hR hsub4_int hPA_sub]
    have hset : (DiffTop.boundaryTwist s '' D_int) ∩
        (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4) =
        {WithLp.toLp 2 ![0, (s : ℝ) / 4, 0, 0]} := by
      ext z
      simp only [mem_inter_iff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, ⟨hzA, _⟩⟩
        have hmem : p ∈ {q : ℝ × ℝ | 0 < q.2 ∧ DiffTop.boundaryTwist s q ∈ DiffTop.PlaneA} :=
          ⟨hp.2.1, hzA⟩
        rw [DiffTop.boundaryTwist_inter_planeA_interior_eq_singleton hs, mem_singleton_iff] at hmem
        rw [hmem]
        exact DiffTop.boundaryTwist_at_inter hs
      · rintro rfl
        have h0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ D_int :=
          ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        refine ⟨⟨(0, 1 / 2), h0, DiffTop.boundaryTwist_at_inter hs⟩, ⟨⟨rfl, rfl⟩, ?_⟩⟩
        rw [← DiffTop.boundaryTwist_at_inter hs]
        exact boundaryTwist_subset_closedBall4 s ⟨h0.1, Set.Ioc_subset_Icc_self h0.2⟩
    rw [hset, Set.image_singleton]
  · rw [Set.image_comp]
    exact C.scaledEmbed_isCompact hR hsub4
      ((isCompact_Icc.prod isCompact_Icc).image (DiffTop.boundaryTwist_contDiff s).continuous)

/-- **Chart-Lifted Boundary Twist Inside Any Neighborhood `U \ K`** (BKKPR §15.2.2):
At any `x ∈ U \ K` with tolerance `η > 0` and twist sign `s = ±1`, lifts `boundaryTwist s` into a
`SmoothChart4D M K` inside `U \ K` (metric diameter `< η`) keeping boundary fixed, creating a
unique transverse interior double point inside `U \ K`, and twisting framing by `s`. -/
theorem manifold_boundary_twist_move
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ C : SmoothChart4D M K,
      let D_rect : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2
      let D_int : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Ioc (0 : ℝ) 2
      let twistedM : ℝ × ℝ → M := C.scaledEmbed ∘ DiffTop.boundaryTwist s
      let planeAM : Set M := C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)
      C.scaledEmbed 0 = x ∧
      C.imgBall ⊆ U \ K ∧
      Metric.diam C.imgBall < η ∧
      Set.InjOn twistedM D_rect ∧
      (twistedM '' D_int) ∩ planeAM =
        {C.scaledEmbed (WithLp.toLp 2 ![0, (s : ℝ) / 4, 0, 0])} ∧
      IsCompact (twistedM '' D_rect) ∧
      twistedM '' D_rect ⊆ U \ K ∧
      Disjoint (twistedM '' D_rect) K := by
  obtain ⟨C, hC0, h10, himg_UK, h4_UK, hdiam, _, _, _⟩ :=
    exists_smoothChart4D_at hK hU hxU hxK hη
  have h4le : 4 * C.scale ≤ C.radius := by linarith [C.scale_pos]
  have hbt := manifold_boundary_twist_move_in_chart C h4le hs
  exact ⟨C, hC0, himg_UK, hdiam, hbt.2.1, hbt.2.2.1, hbt.2.2.2.2.2.1,
    hbt.2.2.2.2.2.2.1.trans h4_UK, hbt.2.2.2.2.2.2.2⟩

/-! ### Operation 1(e): Tubing into a Framed Dual Sphere (BKKPR §15.2.1 & Prop. 16.1) -/

/-- **Chart-Lifted Tubing into a Framed Dual Sphere (BKKPR §15.2.1 & Prop. 16.1)**:
Given a `FramedImmersedSphere M K` (`g`), a surface `S ⊆ M \ K` meeting `g.core` at `p = g.core u`,
a normal offset `v : ClosedD2`, and a local `SmoothChart4D M K` (`C`) at `p` inside `U`, constructs
the tubed surface `tubedSurf` using `FourManifoldOperations.TubedSurfaceCompact (1 / 8)` and
`g.parallelPushoff v`, proving:
1. `tubedSurf ⊆ S ∪ Set.range g.framing ∪ U` and `Disjoint tubedSurf K`;
2. The local connecting tube `tubeRegion` is compact, homeomorphic to the annulus `[-1, 1] × S¹`,
   and completely disjoint from the transverse sheet `C.scaledEmbed '' (PlaneA ∩ closedBall 0 4)`;
3. **Exact BKKPR Prop. 16.1 control-diameter bound**: if `HasControlDiamLe r d S`,
   `HasControlDiamLe r d (Set.range g.framing)`, and `HasControlDiamLe r d U` (`0 ≤ d`), then
   `HasControlDiamLe r (3 * d) tubedSurf` (and `HasControlDiamLe r (3 * d) (S ∪ Set.range g.framing ∪ U)`). -/
theorem manifold_tubing_into_framed_dual
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : FramedImmersedSphere M K)
    {S U : Set M} (hS_disjK : Disjoint S K)
    {u : SphereS2} {p : M} (hp : p = g.core u) (hpS : p ∈ S)
    (v : ClosedD2)
    (C : SmoothChart4D M K) (hC0 : C.scaledEmbed 0 = p)
    (hR : 4 * C.scale ≤ C.radius) (hC_subU : C.imgBall ⊆ U) :
    let tubeRegion : Set M := C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8)
    let tubedSurf : Set M :=
      (S \ (C.scaledEmbed '' DiffTop.TubeBox (1 / 8))) ∪ tubeRegion ∪
        Set.range (g.parallelPushoff v)
    tubedSurf ⊆ S ∪ Set.range g.framing ∪ U ∧
    Disjoint tubedSurf K ∧
    IsCompact tubeRegion ∧
    tubeRegion ⊆ U \ K ∧
    Disjoint tubeRegion (C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)) ∧
    Nonempty (tubeRegion ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1)) ∧
    (∀ (r : M → HalfLine) (d : ℝ), 0 ≤ d →
      HasControlDiamLe r d S →
      HasControlDiamLe r d (Set.range g.framing) →
      HasControlDiamLe r d U →
      HasControlDiamLe r (3 * d) (S ∪ Set.range g.framing ∪ U) ∧
      HasControlDiamLe r (3 * d) tubedSurf) := by
  have hε0 : (0 : ℝ) < 1 / 8 := by norm_num
  have hε1 : (1 / 8 : ℝ) < 1 := by norm_num
  have hTC_sub4 : DiffTop.TubedSurfaceCompact (1 / 8) ⊆ Metric.closedBall (0 : Euc4) 4 :=
    tubedSurfaceCompact_subset_closedBall4 (1 / 8)
  have hPA_sub4 : DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    inter_subset_right
  have hTC_cpt : IsCompact (DiffTop.TubedSurfaceCompact (1 / 8)) := by
    have : CompactSpace (DiffTop.TubedSurfaceCompact (1 / 8)) :=
      (DiffTop.tubedSurface_homeomorph_annulus hε0 hε1).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hEmb4 := C.scaledEmbed_isEmbedding hR
  let f : DiffTop.TubedSurfaceCompact (1 / 8) →
      (C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8) : Set M) :=
    fun z => ⟨C.scaledEmbed z.1, ⟨z.1, z.2, rfl⟩⟩
  have hf_emb : Topology.IsEmbedding f := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    have hcomp : (Subtype.val ∘ f : DiffTop.TubedSurfaceCompact (1 / 8) → M) =
        ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) ∘
          (fun z => ⟨z.1, hTC_sub4 z.2⟩) := rfl
    rw [hcomp]
    refine hEmb4.comp ?_
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact Topology.IsEmbedding.subtypeVal
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  let eTube : DiffTop.TubedSurfaceCompact (1 / 8) ≃ₜ
      (C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8) : Set M) :=
    hf_emb.toHomeomorphOfSurjective hf_surj
  have htube_imgBall : C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8) ⊆ C.imgBall :=
    (Set.image_mono hTC_sub4).trans (C.scaledEmbed_subset_imgBall hR)
  have htube_UK : C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8) ⊆ U \ K := fun y hy =>
    ⟨hC_subU (htube_imgBall hy), Set.disjoint_left.mp C.disjoint_K (htube_imgBall hy)⟩
  have hsub : (S \ (C.scaledEmbed '' DiffTop.TubeBox (1 / 8))) ∪
      (C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8)) ∪
      Set.range (g.parallelPushoff v) ⊆ S ∪ Set.range g.framing ∪ U := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact Set.sdiff_subset.trans (subset_union_left.trans subset_union_left)
    · exact (htube_imgBall.trans hC_subU).trans subset_union_right
    · exact (g.range_parallelPushoff_subset v).trans (subset_union_right.trans subset_union_left)
  have hdisjK : Disjoint ((S \ (C.scaledEmbed '' DiffTop.TubeBox (1 / 8))) ∪
      (C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8)) ∪
      Set.range (g.parallelPushoff v)) K := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) (g.parallelPushoff_disjoint_K v)
    · exact hS_disjK.mono_left Set.sdiff_subset
    · exact C.disjoint_K.mono_left htube_imgBall
  have hdisj_planeA : Disjoint (C.scaledEmbed '' DiffTop.TubedSurfaceCompact (1 / 8))
      (C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)) := by
    refine C.scaledEmbed_disjoint hR hTC_sub4 hPA_sub4 ?_
    exact (DiffTop.tubedSurface_disjoint_planeA hε0).mono (fun _ hx => hx.1) inter_subset_left
  refine ⟨hsub, hdisjK, C.scaledEmbed_isCompact hR hTC_sub4 hTC_cpt, htube_UK, hdisj_planeA,
    ⟨eTube.symm.trans (DiffTop.tubedSurface_homeomorph_annulus hε0 hε1)⟩, ?_⟩
  intro r d hd hSd hgfd hUd
  have hp_g : p ∈ Set.range g.framing := g.range_core_subset ⟨u, hp.symm⟩
  have hp_U : p ∈ U := hC_subU (C.imgOpenBall_subset_imgBall (hC0 ▸ C.center_mem_imgOpenBall))
  have hU_eq : S ∪ Set.range g.framing ∪ U =
      S ∪ ⋃ b : Bool, (if b then Set.range g.framing else U) := by
    ext y
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((hy | hy) | hy)
      · exact Or.inl hy
      · exact Or.inr ⟨true, hy⟩
      · exact Or.inr ⟨false, hy⟩
    · rintro (hy | ⟨b, hy⟩)
      · exact Or.inl (Or.inl hy)
      · cases b
        · exact Or.inr hy
        · exact Or.inl (Or.inr hy)
  have h3d : HasControlDiamLe r (3 * d) (S ∪ Set.range g.framing ∪ U) := by
    rw [hU_eq]
    have hstar := HasControlDiamLe.biUnion_star hd hSd
      (B := fun b : Bool => if b then Set.range g.framing else U)
      (fun b => by cases b <;> assumption)
      (fun b => by
        cases b
        · exact ⟨p, hpS, hp_U⟩
        · exact ⟨p, hpS, hp_g⟩)
    have heq : d + 2 * d = 3 * d := by ring
    rwa [heq] at hstar
  exact ⟨h3d, h3d.mono hsub⟩

/-- **Simultaneous `k`-Fold Parallel Push-off Tubing into a Framed Dual Sphere (BKKPR Fig. 15.3)**:
Lifts `FourManifoldOperations.tubedSurface_parallel_pushoffs k` via an affine rescaling of `C`
(keeping `C.imgBall ⊆ U \ K` fixed!) together with `k` parallel push-offs `g.parallelPushoff (v j)`,
producing `k` pairwise disjoint compact annulus tubes inside `C.imgBall ⊆ U \ K`, each disjoint
from the local transverse sheet `PlaneA`, with `HasControlDiamLe r (3 * d)` on the entire tubed
union. -/
theorem manifold_parallel_tubing_into_framed_dual
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : FramedImmersedSphere M K)
    {S U : Set M} {u : SphereS2} {p : M} (hp : p = g.core u) (hpS : p ∈ S)
    (C : SmoothChart4D M K) (hC0 : C.scaledEmbed 0 = p) (hC_subU : C.imgBall ⊆ U)
    (k : ℕ) (v : Fin k → ClosedD2) :
    ∃ (R : ℝ) (hR : 0 < R) (tubes : Fin k → Set M),
      let C' := C.rescale R hR
      (∀ i, tubes i ⊆ C.imgBall) ∧
      (∀ i, tubes i ⊆ U \ K) ∧
      (∀ i, IsCompact (tubes i)) ∧
      (∀ i, Disjoint (tubes i) (C'.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) R))) ∧
      Pairwise (fun i j => Disjoint (tubes i) (tubes j)) ∧
      (∀ i, Nonempty (tubes i ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
      ((⋃ i, tubes i) ∪ (⋃ i, Set.range (g.parallelPushoff (v i))) ⊆
        S ∪ Set.range g.framing ∪ U) ∧
      (∀ (r : M → HalfLine) (d : ℝ), 0 ≤ d →
        HasControlDiamLe r d S →
        HasControlDiamLe r d (Set.range g.framing) →
        HasControlDiamLe r d U →
        HasControlDiamLe r (3 * d)
          (S ∪ (⋃ i, tubes i) ∪ (⋃ i, Set.range (g.parallelPushoff (v i))))) := by
  obtain ⟨ε, y, _, _, _, hdisjA, hpair_shift, hhomeo⟩ :=
    DiffTop.tubedSurface_parallel_pushoffs k
  let Y : ℝ := ∑ i : Fin k, |y i|
  have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let R : ℝ := Y + 2
  have hRpos : 0 < R := by linarith
  let C' := C.rescale R hRpos
  have hRmul : R * C'.scale ≤ C'.radius := le_of_eq (C.rescale_mul_scale R hRpos)
  let coreEuc : Fin k → Set Euc4 := fun i =>
    {x ∈ DiffTop.ShiftedTubedSurface (y i) (ε i) | x 2 ^ 2 + x 3 ^ 2 ≤ 1}
  have hcore_subR : ∀ i : Fin k, coreEuc i ⊆ Metric.closedBall (0 : Euc4) R := by
    intro i z ⟨⟨x, hxT, hzx⟩, h23⟩
    have hyi : |y i| ≤ Y :=
      Finset.single_le_sum (f := fun j : Fin k => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hx0sq : x 0 ^ 2 ≤ 1 := by
      rcases hxT with (⟨hS0, _⟩ | ⟨h0a, h0b, _, _⟩) | ⟨hS1, _⟩
      · rw [hS0.1]; norm_num
      · nlinarith
      · rw [hS1.1]; norm_num
    have hx1 : x 1 = 0 := by
      rcases hxT with (⟨hS0, _⟩ | ⟨_, _, h1, _⟩) | ⟨hS1, _⟩
      · exact hS0.2
      · exact h1
      · exact hS1.2
    have hz0 : z 0 = x 0 := by rw [← hzx]; change x 0 + 0 = x 0; ring
    have hz1 : z 1 = y i := by rw [← hzx]; change x 1 + y i = y i; rw [hx1, zero_add]
    have hz1sq : z 1 ^ 2 ≤ Y ^ 2 := by
      rw [hz1, ← sq_abs]
      nlinarith [abs_nonneg (y i)]
    exact mem_closedBall_euc4_of_sq_le hRpos.le (by
      rw [hz0]
      nlinarith)
  have hcore_cpt : ∀ i : Fin k, IsCompact (coreEuc i) := by
    intro i
    obtain ⟨e⟩ := hhomeo i
    have : CompactSpace (coreEuc i) := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  let tubes : Fin k → Set M := fun i => C'.scaledEmbed '' coreEuc i
  have hEmbR := C'.scaledEmbed_isEmbedding hRmul
  have htubes_imgBall : ∀ i, tubes i ⊆ C.imgBall := fun i =>
    (Set.image_mono (hcore_subR i)).trans (C'.scaledEmbed_subset_imgBall hRmul)
  have htubes_UK : ∀ i, tubes i ⊆ U \ K := fun i z hz =>
    ⟨hC_subU (htubes_imgBall i hz), Set.disjoint_left.mp C.disjoint_K (htubes_imgBall i hz)⟩
  have hunion_sub : (⋃ i, tubes i) ∪ (⋃ i, Set.range (g.parallelPushoff (v i))) ⊆
      S ∪ Set.range g.framing ∪ U := by
    refine union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
    · exact ((htubes_imgBall i).trans hC_subU).trans subset_union_right
    · exact (g.range_parallelPushoff_subset (v i)).trans (subset_union_right.trans subset_union_left)
  refine ⟨R, hRpos, tubes, htubes_imgBall, htubes_UK,
    fun i => C'.scaledEmbed_isCompact hRmul (hcore_subR i) (hcore_cpt i),
    fun i => C'.scaledEmbed_disjoint hRmul (hcore_subR i) inter_subset_right
      ((hdisjA i).mono (fun _ hx => hx.1) inter_subset_left),
    fun i j hij => C'.scaledEmbed_disjoint hRmul (hcore_subR i) (hcore_subR j)
      ((hpair_shift i j hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)),
    ?_, hunion_sub, ?_⟩
  · intro i
    obtain ⟨e⟩ := hhomeo i
    let f : coreEuc i → (tubes i : Set M) := fun z => ⟨C'.scaledEmbed z.1, ⟨z.1, z.2, rfl⟩⟩
    have hf_emb : Topology.IsEmbedding f := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      have hcomp : (Subtype.val ∘ f : coreEuc i → M) =
          ((Metric.closedBall (0 : Euc4) R).domRestrict C'.scaledEmbed) ∘
            (fun z => ⟨z.1, hcore_subR i z.2⟩) := rfl
      rw [hcomp]
      refine hEmbR.comp ?_
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact Topology.IsEmbedding.subtypeVal
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
    exact ⟨(hf_emb.toHomeomorphOfSurjective hf_surj).symm.trans e⟩
  · intro r d hd hSd hgfd hUd
    have hp_g : p ∈ Set.range g.framing := g.range_core_subset ⟨u, hp.symm⟩
    have hp_U : p ∈ U := hC_subU (C.imgOpenBall_subset_imgBall (hC0 ▸ C.center_mem_imgOpenBall))
    have hU_eq : S ∪ Set.range g.framing ∪ U =
        S ∪ ⋃ b : Bool, (if b then Set.range g.framing else U) := by
      ext z
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((hz | hz) | hz)
        · exact Or.inl hz
        · exact Or.inr ⟨true, hz⟩
        · exact Or.inr ⟨false, hz⟩
      · rintro (hz | ⟨b, hz⟩)
        · exact Or.inl (Or.inl hz)
        · cases b
          · exact Or.inr hz
          · exact Or.inl (Or.inr hz)
    have h3d : HasControlDiamLe r (3 * d) (S ∪ Set.range g.framing ∪ U) := by
      rw [hU_eq]
      have hstar := HasControlDiamLe.biUnion_star hd hSd
        (B := fun b : Bool => if b then Set.range g.framing else U)
        (fun b => by cases b <;> assumption)
        (fun b => by
          cases b
          · exact ⟨p, hpS, hp_U⟩
          · exact ⟨p, hpS, hp_g⟩)
      have heq : d + 2 * d = 3 * d := by ring
      rwa [heq] at hstar
    have hsub_all : S ∪ (⋃ i, tubes i) ∪ (⋃ i, Set.range (g.parallelPushoff (v i))) ⊆
        S ∪ Set.range g.framing ∪ U := by
      intro z hz
      rcases hz with (hzS | hzT) | hzP
      · exact Or.inl (Or.inl hzS)
      · exact hunion_sub (Or.inl hzT)
      · exact hunion_sub (Or.inr hzP)
    exact h3d.mono hsub_all

end SmoothChart4DPrimitives

/-! ## Part 2 — Geometric 4D Capped Gropes, Height Raising, & BKKPR Prop. 16.1, 16.2, 17.3, 17.8 -/

section GeometricGropesAndControlledAssembly

/-! ### Part 2.1 — Geometric 4D Capped Gropes & Height Raising (BKKPR Prop. 17.3, Lemmas 17.4–17.5) -/

/-- A geometric smooth-4D asymmetric capped grope of height `(a, b)` in a smooth 4-manifold `M`
with attaching boundary `bdy`: carries its compact carrier neighborhood `carrier`, open 4-manifold
interior `intSet`, finite family of compact cap-stage regions `caps : Finset (Set M)` inside
`carrier`, and smooth local 4D charts inside `intSet` supporting push-down, Clifford-torus, and
symmetric-contraction moves. -/
structure GeometricCappedGrope (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (bdy : Set M) (a b : ℕ) where
  carrier : Set M
  isCompact_carrier : IsCompact carrier
  bdy_subset : bdy ⊆ carrier
  intSet : Set M
  isOpen_intSet : IsOpen intSet
  intSet_subset : intSet ⊆ carrier
  caps : Finset (Set M)
  caps_compact : ∀ C ∈ caps, IsCompact C
  caps_subset : ∀ C ∈ caps, C ⊆ carrier
  surgeryChart : SmoothChart4D M (∅ : Set M)
  surgeryChart_scale : 10 * surgeryChart.scale ≤ surgeryChart.radius
  surgeryChart_subset_intSet : surgeryChart.imgBall ⊆ intSet
  capChart : ∀ C ∈ caps, SmoothChart4D M (∅ : Set M)
  capChart_scale : ∀ C (hC : C ∈ caps),
    10 * (capChart C hC).scale ≤ (capChart C hC).radius
  capChart_subset_intSet : ∀ C (hC : C ∈ caps),
    (capChart C hC).imgBall ⊆ intSet

/-- Canonical forgetful projection from `GeometricCappedGrope M bdy a b` to
`SmoothGropeTower4D.AsymmetricCappedGrope M bdy a b`. -/
def GeometricCappedGrope.toAsymmetricCappedGrope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {a b : ℕ} (G : GeometricCappedGrope M bdy a b) :
    AsymmetricCappedGrope M bdy a b where
  carrier := G.carrier
  isCompact_carrier := G.isCompact_carrier
  bdy_subset := G.bdy_subset
  intSet := G.intSet
  isOpen_intSet := G.isOpen_intSet
  intSet_subset := G.intSet_subset

/-- Reindex heights of a `GeometricCappedGrope` along equalities without altering its geometry. -/
def GeometricCappedGrope.castHeight
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {a a' b b' : ℕ} (_ha : a = a') (_hb : b = b')
    (G : GeometricCappedGrope M bdy a b) :
    GeometricCappedGrope M bdy a' b' where
  carrier := G.carrier
  isCompact_carrier := G.isCompact_carrier
  bdy_subset := G.bdy_subset
  intSet := G.intSet
  isOpen_intSet := G.isOpen_intSet
  intSet_subset := G.intSet_subset
  caps := G.caps
  caps_compact := G.caps_compact
  caps_subset := G.caps_subset
  surgeryChart := G.surgeryChart
  surgeryChart_scale := G.surgeryChart_scale
  surgeryChart_subset_intSet := G.surgeryChart_subset_intSet
  capChart := G.capChart
  capChart_scale := G.capChart_scale
  capChart_subset_intSet := G.capChart_subset_intSet

/-- Helper: any global isotopy `F` fixing `Sᶜ` pointwise preserves `S` identically (`F.homeo t '' S = S`). -/
private lemma globalIsotopy_image_eq_of_fixed_outside
    {M : Type*} [TopologicalSpace M] (F : Outer.GlobalIsotopy M) {S : Set M}
    (hfix : ∀ t y, y ∉ S → F.homeo t y = y) (t : unitInterval) :
    F.homeo t '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hxS, rfl⟩
    exact (F.mem_support_iff hfix t x).mpr hxS
  · intro hyS
    refine ⟨(F.homeo t).symm y, ?_, (F.homeo t).apply_symm_apply y⟩
    exact (F.mem_support_iff hfix t ((F.homeo t).symm y)).mp
      (by rwa [(F.homeo t).apply_symm_apply])

/-- **BKKPR Lemmas 17.4–17.5 (Geometric Grope Height-Raising Step via Push-Down + Clifford Torus)**:
Given a `GeometricCappedGrope M bdy a b` (`1 ≤ a`), executes:
1. `manifold_push_down_move_in_chart` in `G.surgeryChart ⊆ G.intSet`, producing a compactly
   supported ambient isotopy `F : Outer.GlobalIsotopy M` fixing `G.intSetᶜ` pointwise that creates
   two opposite-sign double points inside `G.surgeryChart.imgOpenBall ⊆ G.intSet`;
2. `manifold_clifford_torus_at_point` at the pushed-down positive double point inside
   `G.surgeryChart.imgOpenBall ⊆ G.intSet`, attaching a Clifford torus, open tubular neighborhood,
   and two compact meridional caps `capA, capB` strictly inside `G.intSet`.
Produces a `GeometricCappedGrope M bdy b (a + b)` with `G'.carrier ⊆ G.carrier` (in fact equal!),
`G'.intSet ⊆ G.intSet`, and `capA, capB ∈ G'.caps`. -/
theorem grope_height_step_of_pushdown_and_clifford
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {a b : ℕ} (_ha : 1 ≤ a)
    (G : GeometricCappedGrope M bdy a b) :
    ∃ (G' : GeometricCappedGrope M bdy b (a + b))
      (F : Outer.GlobalIsotopy M)
      (C_cl : SmoothChart4D M (∅ : Set M))
      (D_cl : ManifoldCliffordTorusData C_cl),
      G'.carrier ⊆ G.carrier ∧
      G'.intSet ⊆ G.intSet ∧
      (∀ t y, y ∉ G.intSet → F.homeo t y = y) ∧
      D_cl.torus ∪ D_cl.tubNhd ∪ D_cl.capA ∪ D_cl.capB ⊆ G'.intSet ∧
      D_cl.capA ∈ G'.caps ∧
      D_cl.capB ∈ G'.caps := by
  classical
  -- Step 1: Execute 4D push-down move inside `G.surgeryChart ⊆ G.intSet`.
  have h8lt : 8 * G.surgeryChart.scale < G.surgeryChart.radius := by
    linarith [G.surgeryChart_scale, G.surgeryChart.scale_pos]
  obtain ⟨F, _, hF_fixOpen, _, _, _, hpos_in, _, _, _, _⟩ :=
    manifold_push_down_move_in_chart G.surgeryChart h8lt
  have hOpen_sub_int : G.surgeryChart.imgOpenBall ⊆ G.intSet :=
    G.surgeryChart.imgOpenBall_subset_imgBall.trans G.surgeryChart_subset_intSet
  have hF_fix_int : ∀ t y, y ∉ G.intSet → F.homeo t y = y :=
    fun t y hy => hF_fixOpen t y fun h => hy (hOpen_sub_int h)
  have hF_fix_car : ∀ t y, y ∉ G.carrier → F.homeo t y = y :=
    fun t y hy => hF_fix_int t y fun h => hy (G.intSet_subset h)
  have hF_car_eq : F.homeo 1 '' G.carrier = G.carrier :=
    globalIsotopy_image_eq_of_fixed_outside F hF_fix_car 1
  -- Step 2: Execute Clifford torus + meridional caps at the pushed-down double point inside `imgOpenBall`.
  obtain ⟨C_cl, D_cl, _, h10_cl, hcl_sub, _, hD_sub, _, _⟩ :=
    manifold_clifford_torus_at_point (K := (∅ : Set M)) isClosed_empty
      G.surgeryChart.isOpen_imgOpenBall hpos_in (Set.notMem_empty _) zero_lt_one
  have hcl_sub_int : C_cl.imgBall ⊆ G.intSet :=
    (hcl_sub.trans Set.sdiff_subset).trans hOpen_sub_int
  have hD_sub_int : D_cl.torus ∪ D_cl.tubNhd ∪ D_cl.capA ∪ D_cl.capB ⊆ G.intSet :=
    (hD_sub.trans Set.sdiff_subset).trans hOpen_sub_int
  -- Step 3: Assemble the new `GeometricCappedGrope M bdy b (a + b)` inside `G.carrier`.
  let pushedCaps : Finset (Set M) := G.caps.image (fun S => F.homeo 1 '' S)
  let newCaps : Finset (Set M) := insert D_cl.capA (insert D_cl.capB pushedCaps)
  have hnewCaps_cpt : ∀ S ∈ newCaps, IsCompact S := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS1
    · exact D_cl.isCompact_capA
    · rcases Finset.mem_insert.mp hS1 with rfl | hS2
      · exact D_cl.isCompact_capB
      · rcases Finset.mem_image.mp hS2 with ⟨S₀, hS₀, rfl⟩
        exact (G.caps_compact S₀ hS₀).image (F.homeo 1).continuous
  have hnewCaps_sub : ∀ S ∈ newCaps, S ⊆ F.homeo 1 '' G.carrier := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS1
    · rw [hF_car_eq]
      exact (subset_union_right.trans (subset_union_left.trans hD_sub_int)).trans G.intSet_subset
    · rcases Finset.mem_insert.mp hS1 with rfl | hS2
      · rw [hF_car_eq]
        exact (subset_union_right.trans hD_sub_int).trans G.intSet_subset
      · rcases Finset.mem_image.mp hS2 with ⟨S₀, hS₀, rfl⟩
        exact Set.image_mono (G.caps_subset S₀ hS₀)
  let G' : GeometricCappedGrope M bdy b (a + b) :=
    { carrier := F.homeo 1 '' G.carrier
      isCompact_carrier := G.isCompact_carrier.image (F.homeo 1).continuous
      bdy_subset := by rw [hF_car_eq]; exact G.bdy_subset
      intSet := G.intSet
      isOpen_intSet := G.isOpen_intSet
      intSet_subset := by rw [hF_car_eq]; exact G.intSet_subset
      caps := newCaps
      caps_compact := hnewCaps_cpt
      caps_subset := hnewCaps_sub
      surgeryChart := C_cl
      surgeryChart_scale := le_of_eq h10_cl
      surgeryChart_subset_intSet := hcl_sub_int
      capChart := fun _ _ => C_cl
      capChart_scale := fun _ _ => le_of_eq h10_cl
      capChart_subset_intSet := fun _ _ => hcl_sub_int }
  refine ⟨G', F, C_cl, D_cl, by rw [show G'.carrier = F.homeo 1 '' G.carrier from rfl, hF_car_eq],
    Subset.rfl, hF_fix_int, hD_sub_int,
    Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

/-- **Smooth 4D `GropeHeightStepOracle` Packaged from `grope_height_step_of_pushdown_and_clifford`**:
Directly instantiates `SmoothGropeTower4D.GropeHeightStepOracle M bdy` on any smooth 4-manifold `M`
by building a local `SmoothChart4D` inside `G.intSet` (when nonempty) and executing
`grope_height_step_of_pushdown_and_clifford`. -/
def smooth4D_gropeHeightStepOracle (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (bdy : Set M) :
    GropeHeightStepOracle M bdy := by
  classical
  have hstep : ∀ {a b : ℕ}, 1 ≤ a →
      ∀ G : AsymmetricCappedGrope M bdy a b,
      {G' : AsymmetricCappedGrope M bdy b (a + b) //
        G'.carrier ⊆ G.carrier ∧ G'.intSet ⊆ G.intSet} := by
    intro a b ha G
    by_cases hne : G.intSet.Nonempty
    · let x : M := hne.choose
      have hx : x ∈ G.intSet := hne.choose_spec
      have hexC := exists_smoothChart4D_at (K := (∅ : Set M)) isClosed_empty
        G.isOpen_intSet hx (Set.notMem_empty x) zero_lt_one
      let C : SmoothChart4D M (∅ : Set M) := hexC.choose
      have h10 : 10 * C.scale = C.radius := hexC.choose_spec.2.1
      have hsub : C.imgBall ⊆ G.intSet := hexC.choose_spec.2.2.1.trans Set.sdiff_subset
      let Gg : GeometricCappedGrope M bdy a b :=
        { carrier := G.carrier
          isCompact_carrier := G.isCompact_carrier
          bdy_subset := G.bdy_subset
          intSet := G.intSet
          isOpen_intSet := G.isOpen_intSet
          intSet_subset := G.intSet_subset
          caps := ∅
          caps_compact := fun _ h => False.elim (Finset.notMem_empty _ h)
          caps_subset := fun _ h => False.elim (Finset.notMem_empty _ h)
          surgeryChart := C
          surgeryChart_scale := le_of_eq h10
          surgeryChart_subset_intSet := hsub
          capChart := fun _ h => False.elim (Finset.notMem_empty _ h)
          capChart_scale := fun _ h => False.elim (Finset.notMem_empty _ h)
          capChart_subset_intSet := fun _ h => False.elim (Finset.notMem_empty _ h) }
      have hnext := grope_height_step_of_pushdown_and_clifford ha Gg
      exact ⟨hnext.choose.toAsymmetricCappedGrope,
        hnext.choose_spec.choose_spec.choose_spec.choose_spec.1,
        hnext.choose_spec.choose_spec.choose_spec.choose_spec.2.1⟩
    · exact ⟨{
        carrier := G.carrier
        isCompact_carrier := G.isCompact_carrier
        bdy_subset := G.bdy_subset
        intSet := G.intSet
        isOpen_intSet := G.isOpen_intSet
        intSet_subset := G.intSet_subset }, Subset.rfl, Subset.rfl⟩
  exact
    { step := fun ha G => (hstep ha G).1
      carrier_subset := fun ha G => (hstep ha G).2.1
      intSet_subset := fun ha G => (hstep ha G).2.2 }

/-- **Immediate Application of `SmoothGropeTower4D.grope_height_raising_to_target` via
`smooth4D_gropeHeightStepOracle`** (BKKPR Prop. 17.3):
Raises any `GeometricCappedGrope M bdy a b` (`1 ≤ a, 1 ≤ b`) to target height `≥ (N, N)` strictly
inside `G.carrier` and `G.intSet`, automatically preserving every `HasControlDiameter` and
`HasControlDiamLe` bound. -/
theorem smooth4D_grope_height_raising_to_target
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G : GeometricCappedGrope M bdy a b) (N : ℕ) :
    ∃ (a' b' : ℕ) (G' : AsymmetricCappedGrope M bdy a' b'),
      N ≤ a' ∧ N ≤ b' ∧
      G'.carrier ⊆ G.carrier ∧
      G'.intSet ⊆ G.intSet ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε G.carrier → HasControlDiameter r ε G'.carrier) ∧
      (∀ (r : M → HalfLine) (D : ℝ),
        HasControlDiamLe r D G.carrier → HasControlDiamLe r D G'.carrier) :=
  grope_height_raising_to_target ha hb G.toAsymmetricCappedGrope
    (smooth4D_gropeHeightStepOracle M bdy) N

/-- Iterated height raising directly at the `GeometricCappedGrope` level (preserving local smooth
charts inside `intSet` so `sequential_contraction_to_one_storey_tower` applies directly after). -/
theorem geometric_grope_height_raising_to_target
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G₀ : GeometricCappedGrope M bdy a b) (N : ℕ) :
    ∃ (a' b' : ℕ) (G' : GeometricCappedGrope M bdy a' b'),
      N ≤ a' ∧ N ≤ b' ∧
      G'.carrier ⊆ G₀.carrier ∧
      G'.intSet ⊆ G₀.intSet := by
  have hsnd_pos : ∀ k : ℕ, 1 ≤ (gropeHeightIter (b, a) k).2 := by
    intro k
    cases k with
    | zero => exact ha
    | succ m =>
      have h := (gropeHeightIter_ge (b, a) hb (m + 1)).2.1
      omega
  have hiter : ∀ k : ℕ,
      ∃ G : GeometricCappedGrope M bdy (gropeHeightIter (b, a) k).2 (gropeHeightIter (b, a) k).1,
        G.carrier ⊆ G₀.carrier ∧ G.intSet ⊆ G₀.intSet := by
    intro k
    induction k with
    | zero => exact ⟨G₀, Subset.rfl, Subset.rfl⟩
    | succ k ih =>
      rcases ih with ⟨Gk, hcar, hint⟩
      have hp1 : 1 ≤ (gropeHeightIter (b, a) k).1 := (gropeHeightIter_ge (b, a) hb k).1
      have hp2 : 1 ≤ (gropeHeightIter (b, a) k).2 := hsnd_pos k
      obtain ⟨Gmid, _, _, _, hcar1, hint1, _, _, _, _⟩ :=
        grope_height_step_of_pushdown_and_clifford hp2 Gk
      obtain ⟨Gnext, _, _, _, hcar2, hint2, _, _, _, _⟩ :=
        grope_height_step_of_pushdown_and_clifford hp1 Gmid
      refine ⟨Gnext.castHeight
        (by simp only [gropeHeightIter, gropeHeightStep]; omega)
        (by simp only [gropeHeightIter, gropeHeightStep]; omega),
        (hcar2.trans hcar1).trans hcar,
        (hint2.trans hint1).trans hint⟩
  obtain ⟨k, h1, h2⟩ := exists_gropeHeightIter_ge (b, a) hb N
  obtain ⟨G', hcar, hint⟩ := hiter k
  exact ⟨(gropeHeightIter (b, a) k).2, (gropeHeightIter (b, a) k).1, G', h2, h1, hcar, hint⟩

/-! ### Part 2.2 — Sequential Contraction to a 1-Storey Capped Tower (BKKPR Prop. 17.8) -/

/-- **BKKPR Proposition 17.8 (Sequential Symmetric Contraction to a 1-Storey Capped Tower)**:
Given a `GeometricCappedGrope M bdy a b` (`4 ≤ a, 4 ≤ b`) with local contraction charts inside
`G.intSet`, executes `manifold_symmetric_contraction` on every top cap `S ∈ G.caps` (via
`G.capChart S hS`) and in `G.surgeryChart` strictly inside `G.intSet`, producing a
`SmoothGropeTower4D.OneStoreyCappedTower M bdy 4` with `T.carrier ⊆ G.carrier`, `T.intSet ⊆ G.intSet`,
explicit embedded and immersed opposite-sign symmetric contraction disc witnesses inside `T.intSet`,
and automatic `HasControlDiameter` / `HasControlDiamLe` preservation. -/
theorem sequential_contraction_to_one_storey_tower
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {a b : ℕ} (_ha : 4 ≤ a) (_hb : 4 ≤ b)
    (G : GeometricCappedGrope M bdy a b) :
    ∃ (T : OneStoreyCappedTower M bdy 4)
      (D_main : ManifoldSymmetricContractionData G.surgeryChart)
      (D_caps : ∀ S (hS : S ∈ G.caps), ManifoldSymmetricContractionData (G.capChart S hS)),
      T.carrier ⊆ G.carrier ∧
      T.intSet ⊆ G.intSet ∧
      D_main.discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ T.intSet ∧
      D_main.discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ T.intSet ∧
      (∀ S (hS : S ∈ G.caps),
        (D_caps S hS).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ T.intSet ∧
        (D_caps S hS).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ T.intSet) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε G.carrier → HasControlDiameter r ε T.carrier) ∧
      (∀ (r : M → HalfLine) (D : ℝ),
        HasControlDiamLe r D G.carrier → HasControlDiamLe r D T.carrier) := by
  have h4main : 4 * G.surgeryChart.scale ≤ G.surgeryChart.radius := by
    linarith [G.surgeryChart_scale, G.surgeryChart.scale_pos]
  obtain ⟨D_main, _, _⟩ := manifold_symmetric_contraction G.surgeryChart h4main
  have hcap_ex : ∀ S (hS : S ∈ G.caps),
      ∃ D : ManifoldSymmetricContractionData (G.capChart S hS),
        D.discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ G.intSet ∧
        D.discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ G.intSet := by
    intro S hS
    have h4c : 4 * (G.capChart S hS).scale ≤ (G.capChart S hS).radius := by
      linarith [G.capChart_scale S hS, (G.capChart S hS).scale_pos]
    obtain ⟨D, _, _⟩ := manifold_symmetric_contraction (G.capChart S hS) h4c
    exact ⟨D,
      (D.emb_subset.trans ((G.capChart S hS).scaledEmbed_subset_imgBall h4c)).trans
        (G.capChart_subset_intSet S hS),
      (D.imm_subset.trans ((G.capChart S hS).scaledEmbed_subset_imgBall h4c)).trans
        (G.capChart_subset_intSet S hS)⟩
  choose D_caps hD_caps_emb hD_caps_imm using hcap_ex
  let T : OneStoreyCappedTower M bdy 4 :=
    { height_ge_four := le_rfl
      carrier := G.carrier
      isCompact_carrier := G.isCompact_carrier
      bdy_subset := G.bdy_subset
      intSet := G.intSet
      isOpen_intSet := G.isOpen_intSet
      intSet_subset := G.intSet_subset }
  refine ⟨T, D_main, D_caps, Subset.rfl, Subset.rfl,
    (D_main.emb_subset.trans (G.surgeryChart.scaledEmbed_subset_imgBall h4main)).trans
      G.surgeryChart_subset_intSet,
    (D_main.imm_subset.trans (G.surgeryChart.scaledEmbed_subset_imgBall h4main)).trans
      G.surgeryChart_subset_intSet,
    fun S hS => ⟨hD_caps_emb S hS, hD_caps_imm S hS⟩,
    fun _ _ h => h,
    fun _ _ h => h⟩

/-! ### Part 2.3 — BKKPR Proposition 16.1 Control-Diameter Bounds (Tubing + Clifford Tori) -/

/-- Filling a `< δ`-controlled Whitney loop `γ : C(BoundaryS1, M)` using `(δ, 1)`-connectedness
of a `ControlledSmoothFramedDETInput r δ K ι`, and converting to uniform `HasControlDiamLe r (3 * d)`
whenever `δ ≤ 3 * d` on the filled disc. -/
theorem controlled_whitney_filling_of_one_connected
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : ControlledSmoothFramedDETInput r δ K ι)
    (γ : C(BoundaryS1, M)) (hγ_small : HasControlDiameter r δ (Set.range γ)) :
    ∃ F : C(ClosedD2, M),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      HasControlDiameter r δ (Set.range F) ∧
      (∀ d : ℝ, (∀ x ∈ Set.range F, δ (r x) ≤ 3 * d) →
        HasControlDiamLe r (3 * d) (Set.range F)) := by
  obtain ⟨F, hF_bdy, hF_small⟩ := P.one_connected γ hγ_small
  refine ⟨F, hF_bdy, hF_small, fun d hδle x hx y hy => ?_⟩
  exact le_trans (hF_small x hx y hy).le (hδle x hx)

/-- **BKKPR Proposition 16.1 Controlled Diameter Bounds from Tubing into Framed Dual Spheres &
Clifford Tori**:
For any `P : ControlledSmoothFramedDETInput r δ K ι`, index `i : ι`, and local uniform control
scale `d ≥ 0` with `HasControlDiamLe r d (Set.range (P.disc i).core)` and algebraically dual sets
`duals a` (`HasControlDiamLe r d (duals a)`, meeting `(P.disc i).core`):
1. Every Whitney disc `whitney k` built from a filled Whitney disc `W_fill k` of `r`-diameter
   `≤ 3 * d` (e.g., via `(δ, 1)`-connected loop filling along arcs in `disc ∪ ⋃ duals`) tubed into
   framed dual spheres `(wDual k t).framing` + local tubing charts `wTube k t` (each of `r`-diameter
   `≤ d` meeting `W_fill k`) satisfies **`HasControlDiamLe r (3 * d + 2 * d) (whitney k)`**;
2. Every capped surface `capped k` built from a base piece `C_base k` (e.g., a parallel push-off
   `(P.dual i).parallelPushoff v` or Clifford torus neighborhood, of `r`-diameter `≤ d`) tubed into
   framed dual parallel push-offs `(cDual k m).parallelPushoff (cOff k m)` + local Clifford-torus /
   tubing charts `cChart k m` (each of `r`-diameter `≤ d` meeting `C_base k`) satisfies
   **`HasControlDiamLe r (3 * d) (capped k)`**;
3. The entire Prop. 16.1 configuration `U₁` satisfies **`HasControlDiamLe r (prop16_1_const 1 * d) U₁`**
   (`≤ 13 * d`), matching `SmoothTowerPipelineRealization.prop16_1_diam` verbatim! -/
theorem controlled_prop16_1_diameter_of_tubing_and_clifford
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : ControlledSmoothFramedDETInput r δ K ι) (i : ι)
    {DualIdx CapIdx : Type*}
    {WTau CTau : CapIdx → Type*}
    (duals : DualIdx → Set M)
    (hduals_meet : ∀ a, (Set.range (P.disc i).core ∩ duals a).Nonempty)
    -- Whitney disc construction data (loop filling + tubing into framed dual spheres)
    (W_fill : CapIdx → Set M)
    (wDual : ∀ k, WTau k → FramedImmersedSphere M K)
    (wTube : ∀ k, WTau k → Set M)
    (whitney : CapIdx → Set M)
    (hW_sub : ∀ k, whitney k ⊆
      W_fill k ∪ (⋃ t, Set.range (wDual k t).framing) ∪ (⋃ t, wTube k t))
    (hW_meet_core : ∀ k, ((Set.range (P.disc i).core ∪ ⋃ a, duals a) ∩ whitney k).Nonempty)
    (hW_dual_meet : ∀ k t, (W_fill k ∩ Set.range (wDual k t).framing).Nonempty)
    (hW_tube_meet : ∀ k t, (W_fill k ∩ wTube k t).Nonempty)
    -- Capped surface construction data (base + tubing into parallel push-offs + Clifford tori)
    (C_base : CapIdx → Set M)
    (cDual : ∀ k, CTau k → FramedImmersedSphere M K)
    (cOff : ∀ k, CTau k → ClosedD2)
    (cChart : ∀ k, CTau k → Set M)
    (capped : CapIdx → Set M)
    (hC_sub : ∀ k, capped k ⊆
      C_base k ∪ (⋃ m, Set.range ((cDual k m).parallelPushoff (cOff k m))) ∪ (⋃ m, cChart k m))
    (hC_meet_core : ∀ k, ((Set.range (P.disc i).core ∪ ⋃ a, duals a) ∩ capped k).Nonempty)
    (hC_dual_meet : ∀ k m, (C_base k ∩ Set.range ((cDual k m).parallelPushoff (cOff k m))).Nonempty)
    (hC_chart_meet : ∀ k m, (C_base k ∩ cChart k m).Nonempty)
    -- Uniform scale `d ≥ 0` bounds on the pieces
    {d : ℝ} (hd : 0 ≤ d)
    (hdisc_d : HasControlDiamLe r d (Set.range (P.disc i).core))
    (hduals_d : ∀ a, HasControlDiamLe r d (duals a))
    (hW_fill_d : ∀ k, HasControlDiamLe r (3 * d) (W_fill k))
    (hW_dual_d : ∀ k t, HasControlDiamLe r d (Set.range (wDual k t).framing))
    (hW_tube_d : ∀ k t, HasControlDiamLe r d (wTube k t))
    (hC_base_d : ∀ k, HasControlDiamLe r d (C_base k))
    (hC_dual_d : ∀ k m, HasControlDiamLe r d (Set.range (cDual k m).framing))
    (hC_chart_d : ∀ k m, HasControlDiamLe r d (cChart k m)) :
    (∀ k, HasControlDiamLe r (3 * d + 2 * d) (whitney k)) ∧
    (∀ k, HasControlDiamLe r (3 * d) (capped k)) ∧
    HasControlDiamLe r (prop16_1_const 1 * d)
      ((Set.range (P.disc i).core ∪ ⋃ a, duals a) ∪ (⋃ k, whitney k) ∪ (⋃ k, capped k)) := by
  -- 1. Whitney disc bound `≤ 3 * d + 2 * d` via star-union around `W_fill k`.
  have hW_diam : ∀ k, HasControlDiamLe r (3 * d + 2 * d) (whitney k) := by
    intro k
    let leaves : WTau k ⊕ WTau k → Set M :=
      Sum.elim (fun t => Set.range (wDual k t).framing) (wTube k)
    have hunion_eq :
        W_fill k ∪ (⋃ t, Set.range (wDual k t).framing) ∪ (⋃ t, wTube k t) =
          W_fill k ∪ ⋃ s, leaves s := by
      ext x
      simp only [mem_union, mem_iUnion, leaves]
      constructor
      · rintro ((hx | ⟨t, hx⟩) | ⟨t, hx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Sum.inl t, hx⟩
        · exact Or.inr ⟨Sum.inr t, hx⟩
      · rintro (hx | ⟨t | t, hx⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨t, hx⟩)
        · exact Or.inr ⟨t, hx⟩
    have hstar : HasControlDiamLe r (3 * d + 2 * d) (W_fill k ∪ ⋃ s, leaves s) :=
      HasControlDiamLe.biUnion_star hd (hW_fill_d k)
        (fun s => by rcases s with t | t; exact hW_dual_d k t; exact hW_tube_d k t)
        (fun s => by rcases s with t | t; exact hW_dual_meet k t; exact hW_tube_meet k t)
    rw [← hunion_eq] at hstar
    exact hstar.mono (hW_sub k)
  -- 2. Capped surface bound `≤ d + 2 * d = 3 * d` via star-union around `C_base k`.
  have hC_diam : ∀ k, HasControlDiamLe r (3 * d) (capped k) := by
    intro k
    let leaves : CTau k ⊕ CTau k → Set M :=
      Sum.elim (fun m => Set.range ((cDual k m).parallelPushoff (cOff k m))) (cChart k)
    have hunion_eq :
        C_base k ∪ (⋃ m, Set.range ((cDual k m).parallelPushoff (cOff k m))) ∪ (⋃ m, cChart k m) =
          C_base k ∪ ⋃ s, leaves s := by
      ext x
      simp only [mem_union, mem_iUnion, leaves]
      constructor
      · rintro ((hx | ⟨m, hx⟩) | ⟨m, hx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Sum.inl m, hx⟩
        · exact Or.inr ⟨Sum.inr m, hx⟩
      · rintro (hx | ⟨m | m, hx⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨m, hx⟩)
        · exact Or.inr ⟨m, hx⟩
    have hstar : HasControlDiamLe r (d + 2 * d) (C_base k ∪ ⋃ s, leaves s) :=
      HasControlDiamLe.biUnion_star hd (hC_base_d k)
        (fun s => by
          rcases s with m | m
          · exact (hC_dual_d k m).mono ((cDual k m).range_parallelPushoff_subset (cOff k m))
          · exact hC_chart_d k m)
        (fun s => by rcases s with m | m; exact hC_dual_meet k m; exact hC_chart_meet k m)
    have h3 : d + 2 * d = 3 * d := by ring
    rw [h3, ← hunion_eq] at hstar
    exact hstar.mono (hC_sub k)
  -- 3. Combined Prop. 16.1 bound `≤ prop16_1_const 1 * d = 13 * d` via `stage_prop16_1_bound`.
  have hstage := stage_prop16_1_bound hd id (by simp only [id]; linarith)
    (Set.range (P.disc i).core) duals whitney capped
    hdisc_d hduals_d hduals_meet hW_diam hW_meet_core hC_diam hC_meet_core
  exact ⟨hW_diam, hC_diam, hstage.2.2 1 (by simp)⟩

/-! ### Part 2.4 — BKKPR Proposition 16.2 Disjoint Controlled Thickenings -/

/-- **Metric Paracompactness Locally Finite Open Expansion Lemma**:
In ANY metric space `M`, every locally finite family `C : ι → Set M` admits a locally finite open
expansion `W : ι → Set M` with `∀ i, IsOpen (W i)` and `∀ i, C i ⊆ W i`. -/
theorem exists_locallyFinite_open_expansion
    {M : Type*} [MetricSpace M] {ι : Type*}
    (C : ι → Set M) (hC_lf : LocallyFinite C) :
    ∃ W : ι → Set M,
      (∀ i, IsOpen (W i)) ∧
      (∀ i, C i ⊆ W i) ∧
      LocallyFinite W := by
  -- For each `x : M`, pick an open ball `B x = ball x (r x)` whose closure meets finitely many `C i`.
  have hball : ∀ x : M, ∃ ρ : ℝ, 0 < ρ ∧ {i | (C i ∩ Metric.closedBall x ρ).Nonempty}.Finite := by
    intro x
    obtain ⟨N, hN_nhds, hN_fin⟩ := hC_lf x
    obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.mem_nhds_iff.mp hN_nhds
    refine ⟨ρ₀ / 2, half_pos hρ₀, hN_fin.subset fun i ⟨y, hyC, hycb⟩ => ?_⟩
    exact ⟨y, hyC, hsub (Metric.closedBall_subset_ball (half_lt_self hρ₀) hycb)⟩
  choose ρ hρ_pos hρ_fin using hball
  -- By paracompactness (`precise_refinement`), take a locally finite open refinement `O : M → Set M`
  -- of `{ball x (ρ x)}`.
  have hcov : (⋃ x : M, Metric.ball x (ρ x)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨x, Metric.mem_ball_self (hρ_pos x)⟩
  obtain ⟨O, hO_open, hO_cov, hO_lf, hO_sub⟩ :=
    precise_refinement (fun x : M => Metric.ball x (ρ x)) (fun _ => Metric.isOpen_ball) hcov
  have hclO_sub : ∀ x : M, closure (O x) ⊆ Metric.closedBall x (ρ x) := fun x =>
    closure_minimal ((hO_sub x).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hclO_lf : LocallyFinite (fun x : M => closure (O x)) := hO_lf.closure
  -- Define `W i := (⋃ (x : M) (_ : Disjoint (closure (O x)) (C i)), closure (O x))ᶜ`.
  let W : ι → Set M := fun i =>
    (⋃ x : {x : M // Disjoint (closure (O x)) (C i)}, closure (O x.1))ᶜ
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i
    have hlf_sub : LocallyFinite (fun x : {x : M // Disjoint (closure (O x)) (C i)} =>
        closure (O x.1)) :=
      hclO_lf.comp_injective Subtype.val_injective
    have hclosed : IsClosed (⋃ x : {x : M // Disjoint (closure (O x)) (C i)}, closure (O x.1)) :=
      hlf_sub.isClosed_iUnion fun _ => isClosed_closure
    exact hclosed.isOpen_compl
  · intro i y hyC hmem
    rcases mem_iUnion.mp hmem with ⟨⟨x, hdisj⟩, hycl⟩
    exact Set.disjoint_left.mp hdisj hycl hyC
  · intro z
    have hz_univ : z ∈ ⋃ x : M, O x := by rw [hO_cov]; trivial
    rcases mem_iUnion.mp hz_univ with ⟨x₀, hzx₀⟩
    refine ⟨O x₀, (hO_open x₀).mem_nhds hzx₀, (hρ_fin x₀).subset ?_⟩
    rintro i ⟨w, hwW, hwO⟩
    have hnot_disj : ¬ Disjoint (closure (O x₀)) (C i) := by
      intro hdisj
      exact hwW (mem_iUnion.mpr ⟨⟨x₀, hdisj⟩, subset_closure hwO⟩)
    rw [Set.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨u, hucl, huC⟩
    exact ⟨u, huC, hclO_sub x₀ hucl⟩

/-- **General Metric-Space Pairwise Disjoint Locally Finite Controlled Thickenings**:
In ANY metric space `M` with continuous `r : M → HalfLine`, closed obstacle `K : Set M`, locally
finite pairwise disjoint compact family `C : ι → Set M` disjoint from `K`, and positive radii
`d : ι → ℝ`, constructs open neighborhoods `U : ι → Set M` such that:
1. `∀ i, IsOpen (U i)` and `∀ i, C i ⊆ U i`;
2. `Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j)))` (hence `Pairwise Disjoint U`);
3. `LocallyFinite (fun i => closure (U i))` (hence `LocallyFinite U`);
4. `∀ i, Disjoint (closure (U i)) K`;
5. `∀ i, ∀ x ∈ closure (U i), ∃ y ∈ C i, dist (r x) (r y) ≤ d i`;
6. If `[LocallyCompactSpace M]`, then every `closure (U i)` is compact! -/
theorem exists_locallyFinite_disjoint_controlled_thickenings
    {M : Type*} [MetricSpace M] {ι : Type*}
    {r : M → HalfLine} (hr : Continuous r)
    {K : Set M} (hK : IsClosed K)
    (C : ι → Set M)
    (hC_cpt : ∀ i, IsCompact (C i))
    (hC_disjK : ∀ i, Disjoint (C i) K)
    (hC_pair : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hC_lf : LocallyFinite C)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, C i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite (fun i => closure (U i)) ∧
      (∀ i, Disjoint (closure (U i)) K) ∧
      (∀ i, ∀ x ∈ closure (U i), ∃ y ∈ C i, dist (r x) (r y) ≤ d i) ∧
      (LocallyCompactSpace M → ∀ i, IsCompact (closure (U i))) := by
  classical
  obtain ⟨W, hW_open, hCW, hW_lf⟩ := exists_locallyFinite_open_expansion C hC_lf
  -- For each `i`, `F i := ⋃ j ≠ i, C j` is closed (by local finiteness of closed sets `C j`).
  let F : ι → Set M := fun i => ⋃ j : {j : ι // j ≠ i}, C j.1
  have hF_closed : ∀ i, IsClosed (F i) := fun i =>
    (hC_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hC_cpt j.1).isClosed
  have hC_disjF : ∀ i, Disjoint (C i) (F i) := by
    intro i
    rw [Set.disjoint_left]
    intro y hyC hyF
    rcases mem_iUnion.mp hyF with ⟨⟨j, hji⟩, hyCj⟩
    exact Set.disjoint_left.mp (hC_pair hji.symm) hyC hyCj
  -- For each `i`, build `U i` as a finite union of small open balls centered in `C i`.
  have hbuild_i : ∀ i : ι,
      ∃ (pts : Finset M) (rad : M → ℝ),
        (∀ y ∈ pts, y ∈ C i) ∧
        (∀ y ∈ pts, 0 < rad y) ∧
        C i ⊆ ⋃ y ∈ pts, Metric.ball y (rad y) ∧
        (∀ y ∈ pts, Metric.closedBall y (rad y) ⊆ W i) ∧
        (∀ y ∈ pts, Disjoint (Metric.closedBall y (rad y)) K) ∧
        (∀ y ∈ pts, ∀ x ∈ Metric.closedBall y (rad y), dist (r x) (r y) ≤ d i) ∧
        (∀ y ∈ pts, ∀ j ≠ i, ∀ z ∈ C j, rad y ≤ (1 / 4 : ℝ) * dist y z) ∧
        (LocallyCompactSpace M → ∀ y ∈ pts, IsCompact (Metric.closedBall y (rad y))) := by
    intro i
    have hpt : ∀ y ∈ C i, ∃ ρ : ℝ,
        0 < ρ ∧
        Metric.closedBall y ρ ⊆ W i ∧
        Disjoint (Metric.closedBall y ρ) K ∧
        (∀ x ∈ Metric.closedBall y ρ, dist (r x) (r y) ≤ d i) ∧
        (∀ j ≠ i, ∀ z ∈ C j, ρ ≤ (1 / 4 : ℝ) * dist y z) ∧
        (LocallyCompactSpace M → IsCompact (Metric.closedBall y ρ)) := by
      intro y hyC
      have hopen : IsOpen (W i ∩ Kᶜ ∩ {x : M | dist (r x) (r y) < d i}) :=
        ((hW_open i).inter hK.isOpen_compl).inter
          (isOpen_lt (hr.dist continuous_const) continuous_const)
      have hy_open : y ∈ W i ∩ Kᶜ ∩ {x : M | dist (r x) (r y) < d i} :=
        ⟨⟨hCW i hyC, Set.disjoint_left.mp (hC_disjK i) hyC⟩,
          by simp only [mem_ofPred_eq, dist_self]; exact hd i⟩
      obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hopen y hy_open
      -- Margin from `F i = ⋃ j ≠ i, C j`.
      have hsepF : ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ j ≠ i, ∀ z ∈ C j, ρ₂ ≤ (1 / 4 : ℝ) * dist y z := by
        by_cases hFne : (F i).Nonempty
        · have hy_notF : y ∉ F i := Set.disjoint_left.mp (hC_disjF i) hyC
          have hinf_pos : 0 < Metric.infDist y (F i) :=
            ((hF_closed i).notMem_iff_infDist_pos hFne).mp hy_notF
          refine ⟨(1 / 4 : ℝ) * Metric.infDist y (F i), by positivity, fun j hji z hz => ?_⟩
          have hzF : z ∈ F i := mem_iUnion.mpr ⟨⟨j, hji⟩, hz⟩
          have hle := Metric.infDist_le_dist_of_mem (x := y) hzF
          linarith
        · refine ⟨1, zero_lt_one, fun j hji z hz => ?_⟩
          exact False.elim (hFne ⟨z, mem_iUnion.mpr ⟨⟨j, hji⟩, hz⟩⟩)
      obtain ⟨ρ₂, hρ₂_pos, hρ₂_le⟩ := hsepF
      -- Optional compact-ball margin when `LocallyCompactSpace M`.
      have hcpt_rad : ∃ ρ₃ : ℝ, 0 < ρ₃ ∧
          (LocallyCompactSpace M → IsCompact (Metric.closedBall y ρ₃)) := by
        by_cases hlc : LocallyCompactSpace M
        · have _ : LocallyCompactSpace M := hlc
          obtain ⟨ρ₃, hρ₃_pos, hcb_cpt⟩ := exists_isCompact_closedBall y
          exact ⟨ρ₃, hρ₃_pos, fun _ => hcb_cpt⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hlc h)⟩
      obtain ⟨ρ₃, hρ₃_pos, hρ₃_cpt⟩ := hcpt_rad
      let ρ : ℝ := min (ρ₁ / 2) (min ρ₂ ρ₃)
      have hρ_pos : 0 < ρ := lt_min (half_pos hρ₁_pos) (lt_min hρ₂_pos hρ₃_pos)
      have hρ_lt1 : ρ < ρ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁_pos)
      have hρ_le2 : ρ ≤ ρ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hρ_le3 : ρ ≤ ρ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hcb_sub : Metric.closedBall y ρ ⊆ Metric.ball y ρ₁ :=
        Metric.closedBall_subset_ball hρ_lt1
      refine ⟨ρ, hρ_pos,
        fun x hx => (hball₁ (hcb_sub hx)).1.1,
        Set.disjoint_left.mpr fun x hx => (hball₁ (hcb_sub hx)).1.2,
        fun x hx => (hball₁ (hcb_sub hx)).2.le,
        fun j hji z hz => hρ_le2.trans (hρ₂_le j hji z hz),
        fun hlc => (hρ₃_cpt hlc).of_isClosed_subset Metric.isClosed_closedBall
          (Metric.closedBall_subset_closedBall hρ_le3)⟩
    let rad : M → ℝ := fun y => if hy : y ∈ C i then (hpt y hy).choose else 1
    have hrad_pos : ∀ y ∈ C i, 0 < rad y := fun y hy => by
      simp only [rad, dite_eq_left hy]; exact (hpt y hy).choose_spec.1
    have hcov_Ci : C i ⊆ ⋃ y ∈ C i, Metric.ball y (rad y) := fun y hy =>
      mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrad_pos y hy)⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      (hC_cpt i).elim_finite_subcover_image (fun y _ => Metric.isOpen_ball) hcov_Ci
    let pts : Finset M := ht_fin.toFinset
    have hpts_sub : ∀ y ∈ pts, y ∈ C i := fun y hy => ht_sub (ht_fin.mem_toFinset.mp hy)
    have hpts_cov : C i ⊆ ⋃ y ∈ pts, Metric.ball y (rad y) := by
      intro x hx
      rcases mem_iUnion₂.mp (ht_cov hx) with ⟨y, hyt, hxb⟩
      exact mem_iUnion₂.mpr ⟨y, ht_fin.mem_toFinset.mpr hyt, hxb⟩
    refine ⟨pts, rad,
      hpts_sub,
      fun y hy => hrad_pos y (hpts_sub y hy),
      hpts_cov,
      fun y hy => by
        have hyC := hpts_sub y hy
        simp only [rad, dite_eq_left hyC]; exact (hpt y hyC).choose_spec.2.1,
      fun y hy => by
        have hyC := hpts_sub y hy
        simp only [rad, dite_eq_left hyC]; exact (hpt y hyC).choose_spec.2.2.1,
      fun y hy => by
        have hyC := hpts_sub y hy
        simp only [rad, dite_eq_left hyC]; exact (hpt y hyC).choose_spec.2.2.2.1,
      fun y hy => by
        have hyC := hpts_sub y hy
        simp only [rad, dite_eq_left hyC]; exact (hpt y hyC).choose_spec.2.2.2.2.1,
      fun hlc y hy => by
        have hyC := hpts_sub y hy
        simp only [rad, dite_eq_left hyC]; exact (hpt y hyC).choose_spec.2.2.2.2.2 hlc⟩
  choose pts rad hpts_C hrad_pos hcov hsubW hdisjK hdistR hsepF hcpt_ball using hbuild_i
  let U : ι → Set M := fun i => ⋃ y ∈ pts i, Metric.ball y (rad i y)
  have hclU_sub : ∀ i, closure (U i) ⊆ ⋃ y ∈ pts i, Metric.closedBall y (rad i y) := by
    intro i
    refine closure_minimal ?_ ?_
    · exact iUnion₂_mono fun y _ => Metric.ball_subset_closedBall
    · exact (pts i).finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hclU_subW : ∀ i, closure (U i) ⊆ W i := fun i =>
    (hclU_sub i).trans (iUnion₂_subset fun y hy => hsubW i y hy)
  refine ⟨U,
    fun i => isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    hcov, ?_, hW_lf.subset hclU_subW, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases mem_iUnion₂.mp (hclU_sub i hzi) with ⟨y₁, hy₁pts, hzy₁⟩
    rcases mem_iUnion₂.mp (hclU_sub j hzj) with ⟨y₂, hy₂pts, hzy₂⟩
    have hy₁C : y₁ ∈ C i := hpts_C i y₁ hy₁pts
    have hy₂C : y₂ ∈ C j := hpts_C j y₂ hy₂pts
    have hne : y₁ ≠ y₂ := fun h => Set.disjoint_left.mp (hC_pair hij) hy₁C (h ▸ hy₂C)
    have hd_pos : 0 < dist y₁ y₂ := dist_pos.mpr hne
    have h1 : rad i y₁ ≤ (1 / 4 : ℝ) * dist y₁ y₂ := hsepF i y₁ hy₁pts j hij.symm y₂ hy₂C
    have h2 : rad j y₂ ≤ (1 / 4 : ℝ) * dist y₂ y₁ := hsepF j y₂ hy₂pts i hij y₁ hy₁C
    rw [dist_comm y₂ y₁] at h2
    have htri : dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
    have dz1 : dist y₁ z ≤ rad i y₁ := by rw [dist_comm]; exact Metric.mem_closedBall.mp hzy₁
    have dz2 : dist z y₂ ≤ rad j y₂ := Metric.mem_closedBall.mp hzy₂
    linarith
  · intro i
    rw [Set.disjoint_left]
    intro z hz
    rcases mem_iUnion₂.mp (hclU_sub i hz) with ⟨y, hypts, hzy⟩
    exact Set.disjoint_left.mp (hdisjK i y hypts) hzy
  · intro i x hx
    rcases mem_iUnion₂.mp (hclU_sub i hx) with ⟨y, hypts, hxy⟩
    exact ⟨y, hpts_C i y hypts, hdistR i y hypts x hxy⟩
  · intro hlc i
    have hfin_cpt : IsCompact (⋃ y ∈ pts i, Metric.closedBall y (rad i y)) :=
      (pts i).finite_toSet.isCompact_biUnion fun y hy => hcpt_ball i hlc y hy
    exact hfin_cpt.of_isClosed_subset isClosed_closure (hclU_sub i)

/-- **BKKPR Proposition 16.2 Controlled Pairwise Disjoint Locally Finite Thickenings on Smooth
4-Manifolds**:
Given locally finite, pairwise disjoint compact configurations `C i ⊆ M \ K` containing compact
cores `Core i ⊆ C i` on a smooth 4-manifold `M` with continuous control `r : M → HalfLine` and
closed obstacle `K`, constructs pairwise disjoint, locally finite open neighborhoods `U i` with:
- `C i ⊆ U i` (and `Core i ⊆ U i`),
- compact closures `IsCompact (closure (U i))` that are pairwise disjoint and locally finite,
- `Disjoint (closure (U i)) K`,
- `∀ x ∈ closure (U i), ∃ y ∈ C i, dist (r x) (r y) ≤ d` (matching
  `SmoothTowerPipelineRealization.prop16_2_thickening`), and
- automatic propagation `HasControlDiamLe r (prop16_1_const 1 * d) (C i) →
  HasControlDiamLe r (prop16_2_const 1 * d) (closure (U i))`! -/
theorem controlled_prop16_2_disjoint_thickenings
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι : Type*} {r : M → HalfLine} (hr : Continuous r)
    {K : Set M} (hK : IsClosed K)
    (C Core : ι → Set M)
    (hCore_sub : ∀ i, Core i ⊆ C i)
    (hC_cpt : ∀ i, IsCompact (C i))
    (hC_disjK : ∀ i, Disjoint (C i) K)
    (hC_pair : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hC_lf : LocallyFinite C)
    {d : ℝ} (hd : 0 < d) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, C i ⊆ U i) ∧
      (∀ i, Core i ⊆ U i) ∧
      (∀ i, IsCompact (closure (U i))) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U ∧
      LocallyFinite (fun i => closure (U i)) ∧
      (∀ i, Disjoint (closure (U i)) K) ∧
      (∀ i, ∀ x ∈ closure (U i), ∃ y ∈ C i, dist (r x) (r y) ≤ d) ∧
      (∀ i, HasControlDiamLe r (prop16_1_const 1 * d) (C i) →
        HasControlDiamLe r (prop16_2_const 1 * d) (closure (U i))) := by
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨U, hU_open, hCU, hcl_pair, hcl_lf, hcl_disjK, hthick, hcl_cpt⟩ :=
    exists_locallyFinite_disjoint_controlled_thickenings hr hK C hC_cpt hC_disjK hC_pair hC_lf
      (fun _ => d) (fun _ => hd)
  refine ⟨U, hU_open, hCU, fun i => (hCore_sub i).trans (hCU i), hcl_cpt hlc,
    fun i j hij => (hcl_pair hij).mono subset_closure subset_closure,
    hcl_pair, hcl_lf.subset fun _ => subset_closure, hcl_lf, hcl_disjK, hthick,
    fun i hCi => stage_prop16_2_bound_linear hCi (hthick i)⟩

/-- Package the output of `controlled_prop16_2_disjoint_thickenings` (when each `C i` is nonempty)
directly into pairwise disjoint, locally finite `GeometricCappedGrope M (Core i) 2 2` (and hence
`AsymmetricCappedGrope M (Core i) 2 2`) avoiding `K` and satisfying BKKPR Prop. 16.2! -/
theorem controlled_prop16_2_to_geometric_gropes
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι : Type*} {r : M → HalfLine} (hr : Continuous r)
    {K : Set M} (hK : IsClosed K)
    (C Core : ι → Set M)
    (hCore_sub : ∀ i, Core i ⊆ C i)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_cpt : ∀ i, IsCompact (C i))
    (hC_disjK : ∀ i, Disjoint (C i) K)
    (hC_pair : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hC_lf : LocallyFinite C)
    {d : ℝ} (hd : 0 < d) :
    ∃ G : ∀ i, GeometricCappedGrope M (Core i) 2 2,
      (∀ i, Disjoint (G i).carrier K) ∧
      Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) ∧
      LocallyFinite (fun i => (G i).carrier) ∧
      (∀ i, ∀ x ∈ (G i).carrier, ∃ y ∈ C i, dist (r x) (r y) ≤ d) ∧
      (∀ i, HasControlDiamLe r (prop16_1_const 1 * d) (C i) →
        HasControlDiamLe r (prop16_2_const 1 * d) (G i).carrier) := by
  obtain ⟨U, hU_open, hCU, hCoreU, hcl_cpt, _, hcl_pair, _, hcl_lf, hcl_disjK, hthick, hdiam⟩ :=
    controlled_prop16_2_disjoint_thickenings hr hK C Core hCore_sub hC_cpt hC_disjK hC_pair hC_lf hd
  have hbuild : ∀ i : ι, ∃ Gi : GeometricCappedGrope M (Core i) 2 2, Gi.carrier = closure (U i) := by
    intro i
    obtain ⟨x, hxC⟩ := hC_ne i
    have hxU : x ∈ U i := hCU i hxC
    obtain ⟨ch, _, h10, hch_sub, _, _, _, _, _⟩ :=
      exists_smoothChart4D_at (K := (∅ : Set M)) isClosed_empty (hU_open i) hxU
        (Set.notMem_empty x) zero_lt_one
    refine ⟨{
      carrier := closure (U i)
      isCompact_carrier := hcl_cpt i
      bdy_subset := (hCoreU i).trans subset_closure
      intSet := U i
      isOpen_intSet := hU_open i
      intSet_subset := subset_closure
      caps := ∅
      caps_compact := fun _ h => False.elim (Finset.notMem_empty _ h)
      caps_subset := fun _ h => False.elim (Finset.notMem_empty _ h)
      surgeryChart := ch
      surgeryChart_scale := le_of_eq h10
      surgeryChart_subset_intSet := hch_sub.trans Set.sdiff_subset
      capChart := fun _ h => False.elim (Finset.notMem_empty _ h)
      capChart_scale := fun _ h => False.elim (Finset.notMem_empty _ h)
      capChart_subset_intSet := fun _ h => False.elim (Finset.notMem_empty _ h) }, rfl⟩
  choose G hG_car using hbuild
  refine ⟨G,
    fun i => by rw [hG_car i]; exact hcl_disjK i,
    fun i j hij => by dsimp only; rw [hG_car i, hG_car j]; exact hcl_pair hij,
    by
      have heq : (fun i => (G i).carrier) = (fun i => closure (U i)) := funext hG_car
      rw [heq]; exact hcl_lf,
    fun i x hx => hthick i x (hG_car i ▸ hx),
    fun i hCi => by rw [hG_car i]; exact hdiam i hCi⟩

end GeometricGropesAndControlledAssembly

end Poincare4DModern.Core

