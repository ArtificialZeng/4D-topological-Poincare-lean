import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09A_CapPairingAndClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09B1 — Engine 1: Collar-Preserving Normal Shears, Simultaneous `CrossGeneric_v4`, and Central-Supported Cap General Position

Provides the complete collar-preserving general-position perturbation engine for Frontier #2 v4
(`P1AWhitneyCompletionHyp_v4_canon`), fixing `{R k ≤ ‖u‖}` verbatim (in particular `R = 1/2` for
`capB_matches_model_collar` and `inner_match`, or `R = bandStart k` for the protected Whitney band):

1. **Section 1 — Collar-Preserving Normal-Bundle Shear (`collarShearMap4D`, `collarShearDisc`, `SmoothCap4D.collarShear`)**:
   - `collarNormalScaleFactor r₀ R` (`0 < r₀ < R ≤ 1`): smooth transition from `1/2` on `‖u‖ ≤ r₀`
     to `1` on `R ≤ ‖u‖`.
   - `collarShearDisc`: global `C^∞` normal-bundle perturbation supported inside `‖u‖ < R`, preserving
     `Set.range D'.framing ⊆ Set.range D.framing`, `handleInterior` inclusion, `bijective fderiv`,
     AND exact pointwise equality `D'.framing p = D.framing p` for ALL `R ≤ ‖p.1‖`!
   - Exact core identification with `normalShearDisc` (`collarShearDisc_core_eq_normalShearDisc`,
     `collarShearDisc_discCoreMap4D_eq_normalShearDisc`), transferring all `C¹` transverse stability
     theorems from `BKKPR15_16GlobalProp16Unconditional4D` in three lines.
   - `SmoothCap4D.collarShear`: lifts `collarShearDisc` to `SmoothCap4D b`.

2. **Section 2 — Collar-Preserving Single-Disc Perturbation Substeps (Arbitrarily Small + Closed-Obstacle Avoidance)**:
   - `swarmW09B_disc_make_self_transverse_collar`: makes ANY regular framed disc `D` (whose off-diagonal
     self-hits lie in `{‖u‖ < R}`, with NO prior finite-double-point assumption!) 100% self-transverse
     via ONE `C¹`-small `collarShearDisc` perturbation fixing `{R ≤ ‖p.1‖}` verbatim, preserving closed
     obstacle avoidance and fixed-sphere transverse sign bijections!
   - `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar`: makes a self-transverse disc
     simultaneously transverse to finitely many fixed discs `E j` and disjoint from a finite point
     obstacle `Z_avoid`, fixing `{R ≤ ‖p.1‖}` verbatim and staying arbitrarily `C¹`-small.
   - `swarmW09B_disc_eliminate_bad_self_dp_collar`: removes all triple points involving `D'` with
     itself, fixed spheres `S l`, or fixed discs `E j`, fixing `{R ≤ ‖p.1‖}` verbatim.

3. **Section 3 — Locally Finite Simultaneous `CrossGeneric_v4` & Central-Supported Cap General Position**:
   - `swarmW09B_countable_of_locallyFinite_nonempty`: proves `Countable κ` from
     `SecondCountableTopology M` and a locally finite family of nonempty sets.
   - `swarmW09B_exists_crossGeneric_v4_discFamily`: full locally finite simultaneous `CrossGeneric_v4`
     (mutual transversality, self-transversality, finite double points, zero triple points, central
     double-point preservation `‖x‖ < R k`, exact collar preservation `R k ≤ ‖p.1‖`, closed-set
     avoidance, finite point-set avoidance, fixed-sphere transversality & sign bijections, and
     arbitrary pointwise `ε k` proximity!).
   - `swarmW09B_exists_crossGeneric_v4_whitneyFamily`: direct specialization to Whitney disc families
     for `SwarmW09Stage3Package` (preserving collar/band agreement, cleanliness, control bounds,
     local finiteness, `BadCentral`, and yielding literal `whitney_transverse` + `whitney_no_triple`).
   - `swarmW09B_exists_tripleFree_transverse_capFamily_central`: companion locally-finite `SmoothCap4D`
     perturbation inside `{‖u‖ < 1/2}`, preserving Method (a) `capB_matches_model_collar` verbatim,
     `cap_inter_central`, `cap_int_disj_core`, clearances, and yielding full `cap_transverse` +
     triple-point-freeness!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Collar-Preserving Normal-Bundle Shear (`collarShearDisc`) -/

section CollarNormalShear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth radial normal-fiber scale factor for collar-preserving shear:
equals `1 / 2` for `‖u‖ ≤ r₀`, equals `1` for `R ≤ ‖u‖`, and stays in `[1 / 2, 1]` everywhere
whenever `0 < r₀ < R`. -/
def collarNormalScaleFactor (r₀ R : ℝ) (u : Euc 2) : ℝ :=
  (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.smoothTransition ((‖u‖ - r₀) / (R - r₀))

lemma contDiff_collarNormalScaleFactor {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) :
    ContDiff ℝ ∞ (collarNormalScaleFactor r₀ R) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hev : collarNormalScaleFactor r₀ R =ᶠ[𝓝 (0 : Euc 2)] fun _ => (1 / 2 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) (half_pos hr₀_pos)] with v hv
      have hnorm : ‖v‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
      unfold collarNormalScaleFactor
      have hden : 0 < R - r₀ := sub_pos.mpr hr₀_lt
      have hle : (‖v‖ - r₀) / (R - r₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      simp [Real.smoothTransition.zero_of_nonpos hle]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · unfold collarNormalScaleFactor
    exact contDiffAt_const.add (contDiffAt_const.mul
      (Real.smoothTransition.contDiff.contDiffAt.comp _
        (((contDiffAt_norm ℝ hu).sub contDiffAt_const).div_const (R - r₀))))

lemma collarNormalScaleFactor_bounds (r₀ R : ℝ) (u : Euc 2) :
    (1 / 2 : ℝ) ≤ collarNormalScaleFactor r₀ R u ∧ collarNormalScaleFactor r₀ R u ≤ 1 := by
  unfold collarNormalScaleFactor
  have h0 := Real.smoothTransition.nonneg ((‖u‖ - r₀) / (R - r₀))
  have h1 := Real.smoothTransition.le_one ((‖u‖ - r₀) / (R - r₀))
  constructor <;> linarith

lemma collarNormalScaleFactor_eq_half {r₀ R : ℝ} (hr₀_lt : r₀ < R) {u : Euc 2} (hu : ‖u‖ ≤ r₀) :
    collarNormalScaleFactor r₀ R u = 1 / 2 := by
  unfold collarNormalScaleFactor
  have hden : 0 < R - r₀ := sub_pos.mpr hr₀_lt
  have hle : (‖u‖ - r₀) / (R - r₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  simp [Real.smoothTransition.zero_of_nonpos hle]

lemma collarNormalScaleFactor_eq_one {r₀ R : ℝ} (hr₀_lt : r₀ < R) {u : Euc 2} (hu : R ≤ ‖u‖) :
    collarNormalScaleFactor r₀ R u = 1 := by
  unfold collarNormalScaleFactor
  have hden : 0 < R - r₀ := sub_pos.mpr hr₀_lt
  have hge : 1 ≤ (‖u‖ - r₀) / (R - r₀) := (one_le_div hden).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge]
  norm_num

/-- Global `C^∞` collar-preserving normal-bundle shear diffeomorphism of `Euc 4`:
`S_{r₀, R, φ}(u, v) = (u, collarNormalScaleFactor r₀ R u • v + φ u)`.
Equals the identity verbatim on `{R ≤ ‖u‖}` whenever `φ` vanishes for `‖u‖ > r₀`! -/
def collarShearMap4D (r₀ R : ℝ) (φ : Euc 2 → Euc 2) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  euc2ProdToEuc4 (uv.1, collarNormalScaleFactor r₀ R uv.1 • uv.2 + φ uv.1)

/-- Explicit global `C^∞` inverse of `collarShearMap4D`. -/
def collarShearMap4DInv (r₀ R : ℝ) (φ : Euc 2 → Euc 2) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  euc2ProdToEuc4 (uv.1, (collarNormalScaleFactor r₀ R uv.1)⁻¹ • (uv.2 - φ uv.1))

lemma collarShearMap4D_left_inv (r₀ R : ℝ) (φ : Euc 2 → Euc 2) (z : Euc4) :
    collarShearMap4DInv r₀ R φ (collarShearMap4D r₀ R φ z) = z := by
  have hs_ne : collarNormalScaleFactor r₀ R (euc4ToEuc2Prod z).1 ≠ 0 := by
    linarith [(collarNormalScaleFactor_bounds r₀ R (euc4ToEuc2Prod z).1).1]
  unfold collarShearMap4DInv collarShearMap4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hs_ne, one_smul]
  ext i; fin_cases i <;> rfl

lemma collarShearMap4D_right_inv (r₀ R : ℝ) (φ : Euc 2 → Euc 2) (z : Euc4) :
    collarShearMap4D r₀ R φ (collarShearMap4DInv r₀ R φ z) = z := by
  have hs_ne : collarNormalScaleFactor r₀ R (euc4ToEuc2Prod z).1 ≠ 0 := by
    linarith [(collarNormalScaleFactor_bounds r₀ R (euc4ToEuc2Prod z).1).1]
  unfold collarShearMap4DInv collarShearMap4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
    sub_add_cancel]
  ext i; fin_cases i <;> rfl

lemma contDiff_collarShearMap4D {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
    {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (collarShearMap4D r₀ R φ) := by
  unfold collarShearMap4D
  have hs := (contDiff_collarNormalScaleFactor hr₀_pos hr₀_lt).comp euc4FstCLM.contDiff
  have hφc := hφ.comp euc4FstCLM.contDiff
  exact euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk ((hs.smul euc4SndCLM.contDiff).add hφc))

lemma contDiff_collarShearMap4DInv {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
    {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (collarShearMap4DInv r₀ R φ) := by
  unfold collarShearMap4DInv
  have hs := (contDiff_collarNormalScaleFactor hr₀_pos hr₀_lt).comp euc4FstCLM.contDiff
  have hs_inv : ContDiff ℝ ∞ (fun z : Euc4 => (collarNormalScaleFactor r₀ R (euc4FstCLM z))⁻¹) :=
    hs.inv fun z => by
      dsimp only [Function.comp_apply]
      linarith [(collarNormalScaleFactor_bounds r₀ R (euc4FstCLM z)).1]
  have hφc := hφ.comp euc4FstCLM.contDiff
  exact euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk (hs_inv.smul (euc4SndCLM.contDiff.sub hφc)))

lemma bijective_fderiv_collarShearMap4D {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
    {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (collarShearMap4D r₀ R φ) z) := by
  have hd1 := (contDiff_collarShearMap4D hr₀_pos hr₀_lt hφ).differentiable (by simp) z
  have hd2 := (contDiff_collarShearMap4DInv hr₀_pos hr₀_lt hφ).differentiable (by simp)
    (collarShearMap4D r₀ R φ z)
  have hleft : (fderiv ℝ (collarShearMap4DInv r₀ R φ) (collarShearMap4D r₀ R φ z)).comp
      (fderiv ℝ (collarShearMap4D r₀ R φ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
    have hid : collarShearMap4DInv r₀ R φ ∘ collarShearMap4D r₀ R φ = id :=
      funext (collarShearMap4D_left_inv r₀ R φ)
    rw [hid, fderiv_id] at hcomp; exact hcomp.symm
  have hright : (fderiv ℝ (collarShearMap4D r₀ R φ) z).comp
      (fderiv ℝ (collarShearMap4DInv r₀ R φ) (collarShearMap4D r₀ R φ z)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have h1 : HasFDerivAt (collarShearMap4D r₀ R φ) (fderiv ℝ (collarShearMap4D r₀ R φ) z)
        (collarShearMap4DInv r₀ R φ (collarShearMap4D r₀ R φ z)) := by
      rw [collarShearMap4D_left_inv]; exact hd1.hasFDerivAt
    have hcomp := (h1.comp (collarShearMap4D r₀ R φ z) hd2.hasFDerivAt).fderiv
    have hid : collarShearMap4D r₀ R φ ∘ collarShearMap4DInv r₀ R φ = id :=
      funext (collarShearMap4D_right_inv r₀ R φ)
    rw [hid, fderiv_id] at hcomp; exact hcomp.symm
  refine ⟨fun v₁ v₂ hv => ?_, fun v => ⟨fderiv ℝ (collarShearMap4DInv r₀ R φ) (collarShearMap4D r₀ R φ z) v, ?_⟩⟩
  · have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hleft
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hleft
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hv]
  · change ((fderiv ℝ (collarShearMap4D r₀ R φ) z).comp
      (fderiv ℝ (collarShearMap4DInv r₀ R φ) (collarShearMap4D r₀ R φ z))) v = v
    rw [hright]; rfl

lemma collarShearMap4D_eq_self_of_norm_ge {r₀ R : ℝ} (hr₀_lt : r₀ < R)
    {φ : Euc 2 → Euc 2} (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    {u v : Euc 2} (hu : R ≤ ‖u‖) :
    collarShearMap4D r₀ R φ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := by
  unfold collarShearMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  rw [collarNormalScaleFactor_eq_one hr₀_lt hu, one_smul, hφ_supp u (lt_of_lt_of_le hr₀_lt hu), add_zero]

lemma collarShearMap4D_maps_handle {r₀ R : ℝ} (hr₀_lt : r₀ < R)
    {φ : Euc 2 → Euc 2}
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (p : StandardHandle) :
    ∃ q : StandardHandle,
      collarShearMap4D r₀ R φ (handleToEuc4 p) = handleToEuc4 q ∧
      q.1 = p.1 ∧
      (p ∈ handleInterior → q ∈ handleInterior) := by
  let v' : Euc 2 := collarNormalScaleFactor r₀ R (p.1 : Euc 2) • (p.2 : Euc 2) + φ (p.1 : Euc 2)
  have hv'_le : ‖v'‖ ≤ 1 := by
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ r₀
    · dsimp only [v']
      rw [collarNormalScaleFactor_eq_half hr₀_lt hle]
      have h1 : ‖(1 / 2 : ℝ) • (p.2 : Euc 2)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hp2 := mem_closedBall_zero_iff.mp p.2.2; linarith
      calc ‖(1 / 2 : ℝ) • (p.2 : Euc 2) + φ (p.1 : Euc 2)‖
          ≤ ‖(1 / 2 : ℝ) • (p.2 : Euc 2)‖ + ‖φ (p.1 : Euc 2)‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 4 := add_le_add h1 (hφ_norm _)
        _ ≤ 1 := by norm_num
    · have hgt : r₀ < ‖(p.1 : Euc 2)‖ := not_le.mp hle
      have h0 : φ (p.1 : Euc 2) = 0 := hφ_supp _ hgt
      change ‖collarNormalScaleFactor r₀ R (p.1 : Euc 2) • (p.2 : Euc 2) + φ (p.1 : Euc 2)‖ ≤ 1
      rw [h0, add_zero, norm_smul, Real.norm_eq_abs]
      have hb := collarNormalScaleFactor_bounds r₀ R (p.1 : Euc 2)
      rw [abs_of_pos (by linarith [hb.1])]
      have hp2 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [norm_nonneg (p.2 : Euc 2)]
  refine ⟨(p.1, ⟨v', mem_closedBall_zero_iff.mpr hv'_le⟩), ?_, rfl, ?_⟩
  · simp [collarShearMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
  · rintro ⟨hp1, hp2⟩
    refine ⟨hp1, mem_ball_zero_iff.mpr ?_⟩
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ r₀
    · change ‖collarNormalScaleFactor r₀ R (p.1 : Euc 2) • (p.2 : Euc 2) + φ (p.1 : Euc 2)‖ < 1
      rw [collarNormalScaleFactor_eq_half hr₀_lt hle]
      have h1 : ‖(1 / 2 : ℝ) • (p.2 : Euc 2)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have := mem_closedBall_zero_iff.mp p.2.2; linarith
      calc ‖(1 / 2 : ℝ) • (p.2 : Euc 2) + φ (p.1 : Euc 2)‖
          ≤ ‖(1 / 2 : ℝ) • (p.2 : Euc 2)‖ + ‖φ (p.1 : Euc 2)‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 4 := add_le_add h1 (hφ_norm _)
        _ < 1 := by norm_num
    · have hgt : r₀ < ‖(p.1 : Euc 2)‖ := not_le.mp hle
      have h0 : φ (p.1 : Euc 2) = 0 := hφ_supp _ hgt
      change ‖collarNormalScaleFactor r₀ R (p.1 : Euc 2) • (p.2 : Euc 2) + φ (p.1 : Euc 2)‖ < 1
      rw [h0, add_zero, norm_smul, Real.norm_eq_abs]
      have hb := collarNormalScaleFactor_bounds r₀ R (p.1 : Euc 2)
      rw [abs_of_pos (by linarith [hb.1])]
      have hp2_lt : ‖(p.2 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp2
      nlinarith [norm_nonneg (p.2 : Euc 2)]

/-- **Collar-Preserving Normal-Bundle Shear of a `CInfFramedDisc`**:
Pushes `D` along its normal bundle by `φ` supported in `closedBall 0 r₀` (`0 < r₀ < R ≤ 1`,
`‖φ‖ ≤ 1/4`), preserving `Set.range D'.framing ⊆ Set.range D.framing`, `handleInterior`,
`bijective fderiv`, AND keeping `D'.framing p = D.framing p` VERBATIM for ALL `R ≤ ‖p.1‖`! -/
def collarShearDisc {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    CInfFramedDisc b :=
  let E : Euc4 → M := D.extMap ∘ collarShearMap4D r₀ R φ
  have hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    D.contMDiff_extMap.comp (contDiff_collarShearMap4D hr₀_pos hr₀_lt hφ).contMDiff
  have hE_bdy : ∀ p : attachingRegion, E (handleToEuc4 p.1) = b.map p := fun p => by
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hS : collarShearMap4D r₀ R φ (handleToEuc4 p.1) = handleToEuc4 p.1 :=
      collarShearMap4D_eq_self_of_norm_ge hr₀_lt hφ_supp (by linarith)
    change D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p.1)) = b.map p
    rw [hS, D.extMap_eq p.1, D.agrees_boundary p]
  have hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K := by
    refine D.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    obtain ⟨q, hq, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p
    exact ⟨q, by change D.framing q = D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p)); rw [hq, D.extMap_eq]⟩
  have hE_imm : ∀ p : StandardHandle,
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        E (handleToEuc4 p) ∈ e.source ∧
        Function.Bijective (fderiv ℝ (e ∘ E) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, hq, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p
    let e := chartAt Euc4 (D.extMap (handleToEuc4 q))
    have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas _
    have hEq_pt : E (handleToEuc4 p) = D.extMap (handleToEuc4 q) := congrArg D.extMap hq
    refine ⟨e, he_max, hEq_pt.symm ▸ mem_chart_source Euc4 _, ?_⟩
    have hdD : DifferentiableAt ℝ (e ∘ D.extMap) (collarShearMap4D r₀ R φ (handleToEuc4 p)) := by
      rw [hq]
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hdS : DifferentiableAt ℝ (collarShearMap4D r₀ R φ) (handleToEuc4 p) :=
      (contDiff_collarShearMap4D hr₀_pos hr₀_lt hφ).differentiable (by simp) _
    have hfd : fderiv ℝ (e ∘ E) (handleToEuc4 p) =
        (fderiv ℝ (e ∘ D.extMap) (collarShearMap4D r₀ R φ (handleToEuc4 p))).comp
          (fderiv ℝ (collarShearMap4D r₀ R φ) (handleToEuc4 p)) :=
      (hdD.hasFDerivAt.comp (handleToEuc4 p) hdS.hasFDerivAt).fderiv
    rw [hfd, hq]
    exact (hD_bij q).comp (bijective_fderiv_collarShearMap4D hr₀_pos hr₀_lt hφ (handleToEuc4 p))
  cinfFramedDisc_of_global_immersion_4d b E hE_sm hE_bdy hE_disjK hE_imm

lemma collarShearDisc_range_subset {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    Set.range (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).framing ⊆
      Set.range D.framing := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p
  exact ⟨q, by
    change D.framing q = D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p))
    rw [hq, D.extMap_eq]⟩

lemma collarShearDisc_int_subset {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).framing '' handleInterior ⊆
      D.framing '' handleInterior := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, _, hqint⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p
  exact ⟨q, hqint hp, by
    change D.framing q = D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p))
    rw [hq, D.extMap_eq]⟩

lemma collarShearDisc_openBase_subset {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hq1, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p
  refine ⟨q, ?_, ?_⟩
  · show (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp
  · change D.framing q = D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p))
    rw [hq, D.extMap_eq]

lemma collarShearDisc_bijective_fderiv {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (p : StandardHandle) :
    let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p)) := by
  intro D'
  obtain ⟨q, hq, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p
  let e := chartAt Euc4 (D.extMap (handleToEuc4 q))
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hEq_pt : D'.extMap (handleToEuc4 p) = D.extMap (handleToEuc4 q) := congrArg D.extMap hq
  have hsrc : D'.extMap (handleToEuc4 p) ∈ e.source := hEq_pt.symm ▸ mem_chart_source Euc4 _
  -- Change chart from `chartAt Euc4 (D'.extMap ...)` to `e` via transition map:
  let e₀ := chartAt Euc4 (D'.extMap (handleToEuc4 p))
  have he₀_max : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc₀ : D'.extMap (handleToEuc4 p) ∈ e₀.source := mem_chart_source Euc4 _
  have hdD : DifferentiableAt ℝ (e ∘ D.extMap) (collarShearMap4D r₀ R φ (handleToEuc4 p)) := by
    rw [hq]
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  have hdS : DifferentiableAt ℝ (collarShearMap4D r₀ R φ) (handleToEuc4 p) :=
    (contDiff_collarShearMap4D hr₀_pos hr₀_lt hφ).differentiable (by simp) _
  have hfd_e : Function.Bijective (fderiv ℝ (e ∘ D'.extMap) (handleToEuc4 p)) := by
    have hfd : fderiv ℝ (e ∘ D'.extMap) (handleToEuc4 p) =
        (fderiv ℝ (e ∘ D.extMap) (collarShearMap4D r₀ R φ (handleToEuc4 p))).comp
          (fderiv ℝ (collarShearMap4D r₀ R φ) (handleToEuc4 p)) :=
      (hdD.hasFDerivAt.comp (handleToEuc4 p) hdS.hasFDerivAt).fderiv
    rw [hfd, hq]
    exact (hD_bij q).comp (bijective_fderiv_collarShearMap4D hr₀_pos hr₀_lt hφ (handleToEuc4 p))
  -- Transition `τ := e₀ ∘ e.symm` is a local diffeomorphism at `e (D'.extMap (handleToEuc4 p))`:
  have htrans_fwd : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) (e (D'.extMap (handleToEuc4 p))) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (D'.extMap (handleToEuc4 p))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hsrc))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (D'.extMap (handleToEuc4 p)) :=
      (contMDiffOn_of_mem_maximalAtlas he₀_max).contMDiffAt (e₀.open_source.mem_nhds hsrc₀)
    have he_inv : e.symm (e (D'.extMap (handleToEuc4 p))) = D'.extMap (handleToEuc4 p) := e.left_inv hsrc
    exact contMDiffAt_iff_contDiffAt.mp ((he_inv ▸ h2).comp _ h1)
  have htrans_bwd : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ (D'.extMap (handleToEuc4 p))) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ (D'.extMap (handleToEuc4 p))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₀_max).contMDiffAt
        (e₀.open_target.mem_nhds (e₀.map_source hsrc₀))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (D'.extMap (handleToEuc4 p)) :=
      (contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hsrc)
    have he₀_inv : e₀.symm (e₀ (D'.extMap (handleToEuc4 p))) = D'.extMap (handleToEuc4 p) := e₀.left_inv hsrc₀
    exact contMDiffAt_iff_contDiffAt.mp ((he₀_inv ▸ h2).comp _ h1)
  have hτ_bij : Function.Bijective (fderiv ℝ (e₀ ∘ e.symm) (e (D'.extMap (handleToEuc4 p)))) := by
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hmem : e (D'.extMap (handleToEuc4 p)) ∈ e.target ∩ e.symm ⁻¹' e₀.source :=
      ⟨e.map_source hsrc, by simpa [e.left_inv hsrc] using hsrc₀⟩
    have hev : (e ∘ e₀.symm) ∘ (e₀ ∘ e.symm) =ᶠ[𝓝 (e (D'.extMap (handleToEuc4 p)))] id := by
      filter_upwards [hopen.mem_nhds hmem] with y ⟨hy1, hy2⟩
      simp only [Function.comp_apply, id_eq]
      rw [e₀.left_inv hy2, e.right_inv hy1]
    have hval : (e₀ ∘ e.symm) (e (D'.extMap (handleToEuc4 p))) = e₀ (D'.extMap (handleToEuc4 p)) := by
      simp [e.left_inv hsrc]
    have hcomp := ((hval ▸ htrans_bwd.differentiableAt (by simp)).hasFDerivAt.comp _
      (htrans_fwd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ (e₀ ∘ e.symm) (e (D'.extMap (handleToEuc4 p)))) := by
      intro v₁ v₂ hv
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev_map : e₀ ∘ D'.extMap =ᶠ[𝓝 (handleToEuc4 p)] (e₀ ∘ e.symm) ∘ (e ∘ D'.extMap) := by
    filter_upwards [(e.open_source.preimage D'.contMDiff_extMap.continuous).mem_nhds hsrc] with z hz
    simp only [Function.comp_apply]
    rw [e.left_inv hz]
  rw [hev_map.fderiv_eq]
  have hd_eD : DifferentiableAt ℝ (e ∘ D'.extMap) (handleToEuc4 p) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hsrc)).comp _
        D'.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  rw [(htrans_fwd.differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p) hd_eD.hasFDerivAt |>.fderiv]
  exact hτ_bij.comp hfd_e

lemma collarShearDisc_framing_eq_of_norm_ge {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {p : StandardHandle} (hp : R ≤ ‖(p.1 : Euc 2)‖) :
    (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).framing p =
      D.framing p := by
  change D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p)) = D.framing p
  rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
    collarShearMap4D_eq_self_of_norm_ge hr₀_lt hφ_supp hp]
  exact D.extMap_eq p

lemma collarShearDisc_extMap_eq_of_norm_ge {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {u v : Euc 2} (hu : R ≤ ‖u‖) :
    (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).extMap (euc2ProdToEuc4 (u, v)) =
      D.extMap (euc2ProdToEuc4 (u, v)) := by
  change D.extMap (collarShearMap4D r₀ R φ (euc2ProdToEuc4 (u, v))) = _
  rw [collarShearMap4D_eq_self_of_norm_ge hr₀_lt hφ_supp hu]

lemma collarShearDisc_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (u : ClosedD2) :
    (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).core u =
      D.extMap (euc2ProdToEuc4 (u.1, φ u.1)) := by
  change D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
  simp [collarShearMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma collarShearDisc_discCoreMap4D_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij) =
      fun u => D.extMap (euc2ProdToEuc4 (u, φ u)) := by
  funext u
  simp [discCoreMap4D, collarShearDisc, cinfFramedDisc_of_global_immersion_4d,
    collarShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Exact core agreement between `collarShearDisc` and `normalShearDisc`, letting ALL `C¹` stability
theorems (`disc_pert_transverse_stability_*`) transfer immediately! -/
lemma collarShearDisc_core_eq_normalShearDisc {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij).core =
      (normalShearDisc D hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ hφ_supp hφ_norm hD_bij).core := by
  ext u
  rw [collarShearDisc_core_eq, normalShearDisc_core_eq]

lemma collarShearDisc_discCoreMap4D_eq_normalShearDisc {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm hD_bij) =
      discCoreMap4D (normalShearDisc D hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ hφ_supp hφ_norm hD_bij) := by
  funext u
  rw [collarShearDisc_discCoreMap4D_eq]
  simp [discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
    normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Lift `collarShearDisc` directly to `SmoothCap4D b`, preserving `bij_fderiv`, `open_disj_bdy`,
and exact collar agreement on `{R ≤ ‖p.1‖}`! -/
def SmoothCap4D.collarShear {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4) : SmoothCap4D b where
  disc := collarShearDisc C.disc hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm C.bij_fderiv
  bij_fderiv := collarShearDisc_bijective_fderiv C.disc hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm C.bij_fderiv
  open_disj_bdy := C.open_disj_bdy.mono_left
    (collarShearDisc_openBase_subset C.disc hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm C.bij_fderiv)

end CollarNormalShear

/-! ## Section 2: Collar-Preserving Single-Disc Perturbation Substeps -/

section CollarPerturbationSubsteps

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW09B_finset_fold_min {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    let ε := Finset.univ.fold min ε₀ f
    0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ s : Finset α, 0 < s.fold min ε₀ f := fun s => by
      induction s using Finset.induction with
      | empty => simpa using hε₀
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hf a) ih
    exact h Finset.univ
  · have h : ∀ s : Finset α, s.fold min ε₀ f ≤ ε₀ := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact h Finset.univ
  · intro i
    have h : ∀ s : Finset α, i ∈ s → s.fold min ε₀ f ≤ f i := fun s => by
      induction s using Finset.induction with
      | empty => intro hi; exact False.elim (Finset.notMem_empty _ hi)
      | insert a s _ ih =>
        intro hi; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs)
    exact h Finset.univ (Finset.mem_univ i)

private lemma swarmW09B_fderiv_smul_const_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : F) (x : E) :
    ‖fderiv ℝ (fun y => f y • c) x‖ ≤ ‖fderiv ℝ f x‖ * ‖c‖ := by
  have hd : HasFDerivAt (fun y => f y • c) ((fderiv ℝ f x).smulRight c) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.smul_const c
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |fderiv ℝ f x v| * ‖c‖
      ≤ (‖fderiv ℝ f x‖ * ‖v‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using (fderiv ℝ f x).le_opNorm v) (norm_nonneg c)
    _ = ‖fderiv ℝ f x‖ * ‖c‖ * ‖v‖ := by ring

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swarmW09B_compact_avoid_closed_of_c0_small {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {Z : Set M} (hZ : IsClosed Z)
    (hdisj : ∀ a : A, F (a, 0) ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ∀ v : Euc 2, ‖v‖ < ε → F (a, v) ∉ Z := by
  classical
  have hopen : IsOpen (F ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage hF
  have hpt : ∀ a : A, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ a' ∈ U, ∀ v : Euc 2, ‖v‖ < r → F (a', v) ∉ Z := by
    intro a
    have hmem : F ⁻¹' Zᶜ ∈ 𝓝 (a, (0 : Euc 2)) := hopen.mem_nhds (hdisj a)
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, haW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨W, hW_open, haW, r, hr_pos, fun a' ha' v hv => hsub ⟨hW_sub ha', hr_sub (mem_ball_zero_iff.mpr hv)⟩⟩
  choose U hU_open haU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set A)).elim_finite_subcover U hU_open
    (fun a _ => mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · let ε := t.inf' hne r
    refine ⟨ε, (Finset.lt_inf'_iff hne).mpr fun a _ => hr_pos a, fun a v hv => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, haU'⟩
    exact hr_spec b a haU' v (lt_of_lt_of_le hv (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swarmW09B_compact_compl_disjoint_of_c0_small {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {C : Set (A × B)} (hC : IsCompact C)
    (hne : ∀ z ∈ C, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (z.1, v₁) ≠ F₂ (z.2, v₂) := by
  classical
  let G₁ : (A × B) × Euc4 → M := fun q => F₁ (q.1.1, euc4FstCLM q.2)
  let G₂ : (A × B) × Euc4 → M := fun q => F₂ (q.1.2, euc4SndCLM q.2)
  have hG₁ : Continuous G₁ :=
    hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (euc4FstCLM.continuous.comp continuous_snd))
  have hG₂ : Continuous G₂ :=
    hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (euc4SndCLM.continuous.comp continuous_snd))
  have hopen : IsOpen {q : (A × B) × Euc4 | G₁ q ≠ G₂ q} :=
    (isClosed_eq hG₁ hG₂).isOpen_compl
  have hpt : ∀ z : C, ∃ U : Set (A × B), IsOpen U ∧ z.1 ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z' ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r → F₁ (z'.1, v₁) ≠ F₂ (z'.2, v₂) := by
    intro z
    have h0 : G₁ (z.1, 0) ≠ G₂ (z.1, 0) := by
      dsimp only [G₁, G₂]; rw [map_zero, map_zero]; exact hne z.1 z.2
    have hmem : {q : (A × B) × Euc4 | G₁ q ≠ G₂ q} ∈ 𝓝 (z.1, (0 : Euc4)) := hopen.mem_nhds h0
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨W, hW_open, hzW, r / 2, half_pos hr, fun z' hz' v₁ v₂ hv₁ hv₂ => ?_⟩
    have hnorm4 : ‖euc2ProdToEuc4 (v₁, v₂)‖ < r := by
      have hsq : ‖euc2ProdToEuc4 (v₁, v₂)‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (v₁, v₂)), norm_nonneg v₁, norm_nonneg v₂]
    have hmem_ball : euc2ProdToEuc4 (v₁, v₂) ∈ Metric.ball (0 : Euc4) r := by
      rw [Metric.mem_ball, dist_zero_right]; exact hnorm4
    have hmem_prod : (z', euc2ProdToEuc4 (v₁, v₂)) ∈ U ×ˢ V := ⟨hW_sub hz', hr_sub hmem_ball⟩
    have hres : G₁ (z', euc2ProdToEuc4 (v₁, v₂)) ≠ G₂ (z', euc2ProdToEuc4 (v₁, v₂)) := hsub hmem_prod
    have hfst : euc4FstCLM (euc2ProdToEuc4 (v₁, v₂)) = v₁ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (v₁, v₂))).1 = v₁; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (v₁, v₂)) = v₂ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (v₁, v₂))).2 = v₂; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa [G₁, G₂, hfst, hsnd] using hres
  choose U hU_open hzU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun z : C => U z) (fun z => hU_open z)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne_t : t.Nonempty
  · let ε := t.inf' hne_t r
    refine ⟨ε, (Finset.lt_inf'_iff hne_t).mpr fun z _ => hr_pos z, fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, hzU'⟩
    exact hr_spec b z hzU' v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le _ hbt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun z hz _ _ _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, _⟩
    exact False.elim (hne_t ⟨b, hbt⟩)

private lemma swarmW09B_compact_dist_small_of_c0_small {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ε_dist : ℝ} (hε : 0 < ε_dist) :
    ∃ ε_φ : ℝ, 0 < ε_φ ∧ ∀ (x : ClosedD2) (v : Euc 2), ‖v‖ < ε_φ →
      dist (D.extMap (euc2ProdToEuc4 (x.1, v))) (D.core x) < ε_dist := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let F : ClosedD2 × Euc 2 → ℝ := fun q => dist (D.extMap (euc2ProdToEuc4 (q.1.1, q.2))) (D.core q.1)
  have hF : Continuous F :=
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).dist
      (D.core.continuous.comp continuous_fst)
  have hopen : IsOpen {q : ClosedD2 × Euc 2 | F q < ε_dist} := isOpen_lt hF continuous_const
  have hpt : ∀ x : ClosedD2, ∃ U : Set ClosedD2, IsOpen U ∧ x ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x' ∈ U, ∀ v : Euc 2, ‖v‖ < r → F (x', v) < ε_dist := by
    intro x
    have hx0 : F (x, 0) < ε_dist := by
      dsimp only [F]
      have h0 : D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
        D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [h0, dist_self]; exact hε
    have hmem : {q : ClosedD2 × Euc 2 | F q < ε_dist} ∈ 𝓝 (x, (0 : Euc 2)) := hopen.mem_nhds hx0
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨W, hW_open, hxW, r, hr_pos, fun x' hx' v hv => hsub ⟨hW_sub hx', hr_sub (mem_ball_zero_iff.mpr hv)⟩⟩
  choose U hU_open hxU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).elim_finite_subcover U hU_open
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  by_cases hne : t.Nonempty
  · let ε_φ := t.inf' hne r
    refine ⟨ε_φ, (Finset.lt_inf'_iff hne).mpr fun x _ => hr_pos x, fun x v hv => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ x)) with ⟨b, hbt, hxU'⟩
    exact hr_spec b x hxU' v (lt_of_lt_of_le hv (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun x _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ x)) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

private lemma swarmW09B_disc_extMap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
  D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- **Compact `C¹`-Openness of Self-Transversality under Additive Normal Perturbations**:
If `u ↦ F (u, 0)` is transverse to itself on a compact set `P ⊆ ClosedD2 × ClosedD2`, then there
exists `ε > 0` such that EVERY `C¹`-small perturbation `ψ : Euc 2 → Euc 2` (`‖ψ‖ < ε`, `‖Dψ‖ < ε`
everywhere on `Euc 2`) keeps `u ↦ F (u, ψ u)` transverse to itself on ALL of `P`! -/
private lemma swarmW09B_transverse_open_c1_compact
    (orient : SmoothOrientation4D M)
    {F : Euc4 → M} (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    {P : Set (ClosedD2 × ClosedD2)} (hP : IsCompact P)
    (htr : ∀ p ∈ P, IsManifoldTransverseAt 4
      (fun u => F (euc2ProdToEuc4 (u, 0))) (fun v => F (euc2ProdToEuc4 (v, 0))) p.1.1 p.2.1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (ψ : Euc 2 → Euc 2), ContDiff ℝ ∞ ψ →
        (∀ u : Euc 2, ‖ψ u‖ < ε ∧ ‖fderiv ℝ ψ u‖ < ε) →
        ∀ p ∈ P, IsManifoldTransverseAt 4
          (fun u => F (euc2ProdToEuc4 (u, ψ u)))
          (fun v => F (euc2ProdToEuc4 (v, ψ v))) p.1.1 p.2.1 := by
  classical
  have hpt : ∀ p : P, ∃ U : Set (ClosedD2 × ClosedD2), IsOpen U ∧ p.1 ∈ U ∧ ∃ ε_p : ℝ, 0 < ε_p ∧
      ∀ (ψ : Euc 2 → Euc 2), ContDiff ℝ ∞ ψ →
        (∀ u : Euc 2, ‖ψ u‖ < ε_p ∧ ‖fderiv ℝ ψ u‖ < ε_p) →
        ∀ q ∈ U, IsManifoldTransverseAt 4
          (fun u => F (euc2ProdToEuc4 (u, ψ u)))
          (fun v => F (euc2ProdToEuc4 (v, ψ v))) q.1.1 q.2.1 := by
    intro p
    by_cases hEq : F (euc2ProdToEuc4 (p.1.1.1, 0)) = F (euc2ProdToEuc4 (p.1.2.1, 0))
    · have hsgn_ne : manifoldTransverseSign4D orient
          (fun u => F (euc2ProdToEuc4 (u, 0))) (fun v => F (euc2ProdToEuc4 (v, 0))) p.1.1.1 p.1.2.1 ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr (htr p.1 p.2)
      obtain ⟨ρ, ε_st, hρ_pos, hε_st_pos, hstab⟩ :=
        local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
          hF hF hEq hsgn_ne
      let U : Set (ClosedD2 × ClosedD2) :=
        {q | q.1.1 ∈ Metric.ball p.1.1.1 ρ ∧ q.2.1 ∈ Metric.ball p.1.2.1 ρ}
      have hU_open : IsOpen U :=
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
          (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd))
      have hpU : p.1 ∈ U := ⟨Metric.mem_ball_self hρ_pos, Metric.mem_ball_self hρ_pos⟩
      refine ⟨U, hU_open, hpU, ε_st, hε_st_pos, fun ψ hψ hψ_bd q hq hqEq => ?_⟩
      obtain ⟨p_u, _, _, _, hp_sgn, hp_uniq⟩ :=
        hstab ψ ψ hψ hψ (fun u _ => hψ_bd u) (fun v _ => hψ_bd v)
      have hqp : (q.1.1, q.2.1) = p_u :=
        hp_uniq (q.1.1, q.2.1) (Metric.ball_subset_closedBall hq.1) (Metric.ball_subset_closedBall hq.2) hqEq
      have hsgn_q : manifoldTransverseSign4D orient
          (fun u => F (euc2ProdToEuc4 (u, ψ u))) (fun v => F (euc2ProdToEuc4 (v, ψ v))) q.1.1 q.2.1 ≠ 0 := by
        have h1 : p_u.1 = q.1.1 := congrArg Prod.fst hqp.symm
        have h2 : p_u.2 = q.2.1 := congrArg Prod.snd hqp.symm
        rw [← h1, ← h2, hp_sgn]; exact hsgn_ne
      exact ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hsgn_q) hqEq
    · let G₁ : (ClosedD2 × ClosedD2) × Euc4 → M := fun r =>
        F (euc2ProdToEuc4 (r.1.1.1, euc4FstCLM r.2))
      let G₂ : (ClosedD2 × ClosedD2) × Euc4 → M := fun r =>
        F (euc2ProdToEuc4 (r.1.2.1, euc4SndCLM r.2))
      have hG₁ : Continuous G₁ :=
        hF.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk
            (euc4FstCLM.continuous.comp continuous_snd)))
      have hG₂ : Continuous G₂ :=
        hF.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_snd).comp continuous_fst).prodMk
            (euc4SndCLM.continuous.comp continuous_snd)))
      have hopen : IsOpen {r : (ClosedD2 × ClosedD2) × Euc4 | G₁ r ≠ G₂ r} :=
        (isClosed_eq hG₁ hG₂).isOpen_compl
      have h0 : G₁ (p.1, 0) ≠ G₂ (p.1, 0) := by
        dsimp only [G₁, G₂]; rw [map_zero, map_zero]; exact hEq
      have hmem : {r : (ClosedD2 × ClosedD2) × Euc4 | G₁ r ≠ G₂ r} ∈ 𝓝 (p.1, (0 : Euc4)) :=
        hopen.mem_nhds h0
      rw [nhds_prod_eq] at hmem
      obtain ⟨U0, hU0, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
      obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp hU0
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨U, hU_open, hpU, r / 2, half_pos hr, fun ψ _ hψ_bd q hq hqEq => False.elim ?_⟩
      have hnorm4 : ‖euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)‖ < r := by
        have hsq : ‖euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)‖ ^ 2 = ‖ψ q.1.1‖ ^ 2 + ‖ψ q.2.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
        have h1 := (hψ_bd q.1.1).1
        have h2 := (hψ_bd q.2.1).1
        nlinarith [norm_nonneg (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)), norm_nonneg (ψ q.1.1), norm_nonneg (ψ q.2.1)]
      have hmem_ball : euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1) ∈ Metric.ball (0 : Euc4) r := by
        rw [Metric.mem_ball, dist_zero_right]; exact hnorm4
      have hmem_prod : (q, euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) ∈ U0 ×ˢ V := ⟨hU_sub hq, hr_sub hmem_ball⟩
      have hres : G₁ (q, euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) ≠ G₂ (q, euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) := hsub hmem_prod
      have hfst : euc4FstCLM (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) = ψ q.1.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1))).1 = ψ q.1.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd : euc4SndCLM (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) = ψ q.2.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1))).2 = ψ q.2.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hne_q : F (euc2ProdToEuc4 (q.1.1, ψ q.1.1)) ≠ F (euc2ProdToEuc4 (q.2.1, ψ q.2.1)) := by
        simpa [G₁, G₂, hfst, hsnd] using hres
      exact hne_q hqEq
  choose U hU_open hpU ε_p hε_p hspec using hpt
  obtain ⟨t, ht_cov⟩ := hP.elim_finite_subcover (fun p : P => U p) (fun p => hU_open p)
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
  by_cases hne : t.Nonempty
  · let ε := t.inf' hne ε_p
    refine ⟨ε, (Finset.lt_inf'_iff hne).mpr fun p _ => hε_p p, fun ψ hψ hψ_bd p hp => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, hpU'⟩
    exact hspec b ψ hψ (fun u => ⟨lt_of_lt_of_le (hψ_bd u).1 (Finset.inf'_le _ hbt),
      lt_of_lt_of_le (hψ_bd u).2 (Finset.inf'_le _ hbt)⟩) p hpU'
  · refine ⟨1, zero_lt_one, fun _ _ _ p hp => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

/-- Helper: weaken any `CInfFramedDisc b` to obstacle `∅` with identical `framing` and `extMap`. -/
private def swarmW09B_weakenBoundaryEmpty {K : Set M} (b : FramedDiskBoundary M K) :
    FramedDiskBoundary M (∅ : Set M) where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := disjoint_empty _

private def swarmW09B_weakenDiscEmpty {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) : CInfFramedDisc (swarmW09B_weakenBoundaryEmpty b) where
  framing := D.framing
  agrees_boundary := D.agrees_boundary
  disjoint_K := disjoint_empty _
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

private def swarmW09B_weakenSphereEmpty {K : Set M} (G : CInfFramedSphere M K) :
    CInfFramedSphere M (∅ : Set M) where
  framing := G.framing
  disjoint_K := disjoint_empty _
  locally_injective := G.locally_injective
  extMap := G.extMap
  contMDiff_extMap := G.contMDiff_extMap
  extMap_eq := G.extMap_eq

/-- Transfer `disc_pert_transverse_stability_sphere` to `collarShearDisc` across arbitrary
obstacle sets `K` and `K_S`! -/
private lemma swarmW09B_collar_stability_sphere
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (G : CInfFramedSphere M K_S)
    (hdisj_bdy : Disjoint (Set.range G.framing) (Set.range b.map))
    (htransv : ∀ (x : ClosedD2) (y : SphereS2), D.core x = G.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G y)
        x.1 (sphereLocalCoord4D y) ≠ 0) :
    {p : ClosedD2 × SphereS2 | D.core p.1 = G.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × SphereS2 | D.core p.1 = G.core p.2} ≃
            {p : ClosedD2 × SphereS2 | D'.core p.1 = G.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D G (e p).1.2)
              (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2) := by
  let De := swarmW09B_weakenDiscEmpty D
  let Ge := swarmW09B_weakenSphereEmpty G
  have hDe_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (De.extMap (handleToEuc4 p)) ∘ De.extMap) (handleToEuc4 p)) := hD_bij
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_sphere orient orient.chartSign_locallyConstant
      De hDe_bij Ge hdisj_bdy htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hDe_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]; rfl
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hDe_bij) := by
    funext u; rw [collarShearDisc_discCoreMap4D_eq]
    simp [discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, De, swarmW09B_weakenDiscEmpty]
  dsimp only
  rw [hcore_eq, hmap_eq]
  exact ⟨e, he⟩

/-- Transfer `disc_pert_transverse_stability_disc` to `collarShearDisc` across arbitrary
obstacle sets `K₁, K₂`! -/
private lemma swarmW09B_collar_stability_disc
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (E : CInfFramedDisc b₂)
    (hint : ∀ (x y : ClosedD2), D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = E.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D E) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  let De := swarmW09B_weakenDiscEmpty D
  let Ee := swarmW09B_weakenDiscEmpty E
  have hDe_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (De.extMap (handleToEuc4 p)) ∘ De.extMap) (handleToEuc4 p)) := hD_bij
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      De hDe_bij Ee hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hDe_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]; rfl
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hDe_bij) := by
    funext u; rw [collarShearDisc_discCoreMap4D_eq]
    simp [discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, De, swarmW09B_weakenDiscEmpty]
  dsimp only
  rw [hcore_eq, hmap_eq]
  exact ⟨e, he⟩

/-- Transfer `disc_pert_transverse_stability_self` to `collarShearDisc`! -/
private lemma swarmW09B_collar_stability_self
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := by
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  dsimp only
  rw [collarShearDisc_core_eq_normalShearDisc, collarShearDisc_discCoreMap4D_eq_normalShearDisc]
  exact ⟨e, he⟩

/-- **Collar-Preserving Self-Transversality Engine (NO `hD_dp_fin` Needed!)**:
Given ANY regular framed disc `D : CInfFramedDisc b` with `0 < R ≤ 1`, whose off-diagonal
self-intersections satisfy `‖x‖ < R ∧ ‖y‖ < R`, avoiding a closed obstacle `ClosedAvoid` on
`{‖x‖ < R}`, transverse to finitely many fixed spheres `S l` (disjoint from `b.map`), and ANY
`ε_bound > 0`, constructs ONE `collarShearDisc` perturbation `D'` with `‖φ‖ < ε_bound`,
`‖fderiv ℝ φ‖ < ε_bound`, supported inside `{‖u‖ < R}`, such that:
- `D'.framing p = D.framing p` for ALL `R ≤ ‖p.1‖`,
- `D'` is **100% SELF-TRANSVERSE EVERYWHERE** (hence finite self-double points!),
- all off-diagonal self-intersections still satisfy `‖x‖ < R ∧ ‖y‖ < R`,
- `D'.core` still avoids `ClosedAvoid` on `{‖x‖ < R}`,
- `D' ∩ S l` admits a sign-preserving bijection for every `l`! -/
theorem swarmW09B_disc_make_self_transverse_collar
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoid)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    {ε_bound : ℝ} (hε_bound : 0 < ε_bound) :
    ∃ (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
      (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
      (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
      (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
      (∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound) ∧
      let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoid) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- 1. Uniform local injectivity of `D`: off-diagonal self-hits stay separated by `δ_inj`.
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  -- 2. All off-diagonal self-hits of `D` lie inside `closedBall 0 r_m` for some `0 < r_m < R`.
  let S_self : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ D.core p.1 = D.core p.2}
  have hS_self_cpt : IsCompact S_self :=
    ((isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)).inter
      (isClosed_eq (D.core.continuous.comp continuous_fst)
        (D.core.continuous.comp continuous_snd))).isCompact
  have hr_m_ex : ∃ r_m : ℝ, 0 < r_m ∧ r_m < R ∧
      ∀ p ∈ S_self, ‖(p.1 : Euc 2)‖ ≤ r_m ∧ ‖(p.2 : Euc 2)‖ ≤ r_m := by
    by_cases hne : S_self.Nonempty
    · let normMax : ClosedD2 × ClosedD2 → ℝ := fun p => max ‖(p.1 : Euc 2)‖ ‖(p.2 : Euc 2)‖
      have hnm_cont : Continuous normMax :=
        (continuous_subtype_val.comp continuous_fst).norm.max
          (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨pm, hpm_in, hpm_max⟩ := hS_self_cpt.exists_isMaxOn hne hnm_cont.continuousOn
      have hpm_ne : pm.1 ≠ pm.2 := fun h => by
        have hge : δ_inj ≤ ‖(pm.1 : Euc 2) - (pm.2 : Euc 2)‖ := hpm_in.1
        rw [h, sub_self, norm_zero] at hge; linarith
      have hpm_lt := hD_self_central pm.1 pm.2 hpm_ne hpm_in.2
      refine ⟨max (R / 2) (normMax pm), lt_of_lt_of_le (half_pos hR_pos) (le_max_left _ _),
        max_lt (by linarith) (max_lt hpm_lt.1 hpm_lt.2), fun p hp => ?_⟩
      have hle : normMax p ≤ normMax pm := hpm_max hp
      exact ⟨(le_max_left _ _).trans (hle.trans (le_max_right _ _)),
        (le_max_right _ _).trans (hle.trans (le_max_right _ _))⟩
    · refine ⟨R / 2, half_pos hR_pos, by linarith, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨r_m, hr_m_pos, hr_m_lt, hr_m_spec⟩ := hr_m_ex
  let r_buf : ℝ := (r_m + R) / 2
  have hr_buf_gt : r_m < r_buf := by dsimp only [r_buf]; linarith
  have hr_buf_lt : r_buf < R := by dsimp only [r_buf]; linarith
  have hr_buf_pos : 0 < r_buf := lt_trans hr_m_pos hr_buf_gt
  -- 3. `C⁰`-small threshold `ε_out` keeping all off-diagonal self-hits inside `ball 0 r_buf`.
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ (r_buf ≤ ‖(p.1 : Euc 2)‖ ∨ r_buf ≤ ‖(p.2 : Euc 2)‖)}
  have hK_out_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm))).isCompact
  have hK_out_ne : ∀ z ∈ K_out, D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    rw [swarmW09B_disc_extMap_core_eq, swarmW09B_disc_extMap_core_eq] at hEq
    have hmem : z ∈ S_self := ⟨hz.1, hEq⟩
    have hle := hr_m_spec z hmem
    rcases hz.2 with h1 | h2 <;> linarith
  obtain ⟨ε_out, hε_out_pos, hε_out_spec⟩ := swarmW09B_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_out_cpt hK_out_ne
  -- 4. Cover `closedBall 0 r_buf` by finitely many balls `Metric.ball (c j) ρ`, with `3 * ρ < R - r_buf`.
  let ρ : ℝ := min (δ_inj / 8) ((R - r_buf) / 8)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρ_le_inj : ρ ≤ δ_inj / 8 := min_le_left _ _
  have hρ_le_R : ρ ≤ (R - r_buf) / 8 := min_le_right _ _
  obtain ⟨s_cov, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) r_buf).elim_finite_subcover_image
    (c := fun x : Euc 2 => Metric.ball x ρ) (fun _ _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hρ_pos⟩)
  let _ : Fintype s_cov := hs_fin.fintype
  let N : ℕ := Fintype.card s_cov
  let eN : Fin N ≃ s_cov := (Fintype.equivFin s_cov).symm
  let c : Fin N → Euc 2 := fun j => (eN j).1
  have hc_mem : ∀ j : Fin N, ‖c j‖ ≤ r_buf := fun j => by
    have h := hs_sub (eN j).2
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have hc_cov : ∀ u : Euc 2, ‖u‖ ≤ r_buf → ∃ j : Fin N, u ∈ Metric.closedBall (c j) ρ := fun u hu => by
    have hmem : u ∈ Metric.closedBall (0 : Euc 2) r_buf := mem_closedBall_zero_iff.mpr hu
    obtain ⟨x, hxs, hux⟩ := mem_iUnion₂.mp (hs_cov hmem)
    refine ⟨eN.symm ⟨x, hxs⟩, Metric.ball_subset_closedBall ?_⟩
    simpa [c, Equiv.apply_symm_apply] using hux
  let r₀ : ℝ := r_buf + 3 * ρ
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt : r₀ < R := by dsimp only [r₀]; linarith
  have hball_sub_r₀ : ∀ j : Fin N, ∀ u : Euc 2, ‖u - c j‖ ≤ (9 / 4 : ℝ) * ρ → ‖u‖ ≤ r₀ := fun j u hu => by
    have htr := norm_add_le (u - c j) (c j); rw [sub_add_cancel] at htr
    have hcj := hc_mem j
    dsimp only [r₀]; linarith
  -- 5. `C⁰`-small threshold `ε_cl` preserving `ClosedAvoid` on `closedBall 0 r₀`.
  let CB : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀}
  have hCB_cpt : IsCompact CB := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have : CompactSpace CB := isCompact_iff_compactSpace.mp hCB_cpt
  obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmW09B_compact_avoid_closed_of_c0_small
    (F := fun zv : CB × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hCl_closed
    (fun x => by
      rw [swarmW09B_disc_extMap_core_eq]
      exact hCl_avoid x.1 (lt_of_le_of_lt x.2 hr₀_lt))
  -- 6. Stability thresholds for fixed spheres `S l`.
  choose _ ε_S hε_S_pos hstab_S using fun l : Fin mS =>
    swarmW09B_collar_stability_sphere orient D hD_bij (S l) (hS_bdy l) (htransv_S l)
  let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
  obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := swarmW09B_finset_fold_min (1 : ℝ) ε_S zero_lt_one hε_S_pos
  -- 7. Combined `C¹` budget `ε_max`.
  let ε_max : ℝ := min (min ε_bound (1 / 4)) (min (min ε_inj ε_out) (min ε_cl ε_S_all))
  have hε_max_pos : 0 < ε_max :=
    lt_min (lt_min hε_bound (by norm_num))
      (lt_min (lt_min hε_inj_pos hε_out_pos) (lt_min hε_cl_pos hε_S_all_pos))
  -- 8. Inductive construction of `φ_k` (`k ≤ N`) making `D` self-transverse on `⋃_{j < k} closedBall (c j) ρ`.
  let P_cov (k : ℕ) : Set (ClosedD2 × ClosedD2) :=
    {p | (∃ j : Fin N, j.1 < k ∧ p.1.1 ∈ Metric.closedBall (c j) ρ) ∧
      δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖}
  have hP_cpt : ∀ k : ℕ, IsCompact (P_cov k) := fun k => by
    have hcl1 : IsClosed {p : ClosedD2 × ClosedD2 | ∃ j : Fin N, j.1 < k ∧ p.1.1 ∈ Metric.closedBall (c j) ρ} := by
      have hEq : {p : ClosedD2 × ClosedD2 | ∃ j : Fin N, j.1 < k ∧ p.1.1 ∈ Metric.closedBall (c j) ρ} =
          ⋃ (j : {j : Fin N // j.1 < k}), (fun p : ClosedD2 × ClosedD2 => p.1.1) ⁻¹' Metric.closedBall (c j.1) ρ := by
        ext p; simp
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j =>
        Metric.isClosed_closedBall.preimage (continuous_subtype_val.comp continuous_fst)
    have hcl2 : IsClosed {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖} :=
      isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)
    exact (hcl1.inter hcl2).isCompact
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (φ : Euc 2 → Euc 2), ContDiff ℝ ∞ φ ∧
        (∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0) ∧
        (∀ u : Euc 2, ‖φ u‖ < ε_max ∧ ‖fderiv ℝ φ u‖ < ε_max) ∧
        (∀ p ∈ P_cov k, IsManifoldTransverseAt 4
          (fun u => D.extMap (euc2ProdToEuc4 (u, φ u)))
          (fun v => D.extMap (euc2ProdToEuc4 (v, φ v))) p.1.1 p.2.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, fun u => ?_, fun p hp => ?_⟩
      · simp [fderiv_const_apply, hε_max_pos]
      · rcases hp.1 with ⟨_, hlt, _⟩; exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφ_cd, hφ_supp, hφ_bd, hφ_tr⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin N := ⟨k, hk⟩
      -- Shifted ambient map `G(u, w) := D.extMap (u, φ u + w)`
      let shiftMap : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 (euc4FstCLM z, φ (euc4FstCLM z) + euc4SndCLM z)
      let shiftInv : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z - φ (euc4FstCLM z))
      have hsh_cd : ContDiff ℝ ∞ shiftMap :=
        euc2ProdToEuc4CLM.contDiff.comp
          (euc4FstCLM.contDiff.prodMk ((hφ_cd.comp euc4FstCLM.contDiff).add euc4SndCLM.contDiff))
      have hshi_cd : ContDiff ℝ ∞ shiftInv :=
        euc2ProdToEuc4CLM.contDiff.comp
          (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.sub (hφ_cd.comp euc4FstCLM.contDiff)))
      have hfst_eq : ∀ u v : Euc 2, euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := fun u v => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd_eq : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsh_linv : ∀ z, shiftInv (shiftMap z) = z := fun z => by
        dsimp only [shiftInv, shiftMap]
        rw [hfst_eq, hsnd_eq, add_sub_cancel_left]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hsh_rinv : ∀ z, shiftMap (shiftInv z) = z := fun z => by
        dsimp only [shiftInv, shiftMap]
        rw [hfst_eq, hsnd_eq, add_sub_cancel]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hsh_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ shiftMap z) := fun z => by
        have hd1 := hsh_cd.differentiable (by simp) z
        have hd2 := hshi_cd.differentiable (by simp) (shiftMap z)
        have hleft : (fderiv ℝ shiftInv (shiftMap z)).comp (fderiv ℝ shiftMap z) =
            ContinuousLinearMap.id ℝ Euc4 := by
          have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
          rw [show shiftInv ∘ shiftMap = id from funext hsh_linv, fderiv_id] at hcomp; exact hcomp.symm
        have hinj : Function.Injective (fderiv ℝ shiftMap z) := fun v₁ v₂ hv => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hleft
          have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hleft
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
          rw [← h1, ← h2, hv]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      let G : Euc4 → M := D.extMap ∘ shiftMap
      have hG_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G := D.contMDiff_extMap.comp hsh_cd.contMDiff
      have hG_eq : ∀ u w : Euc 2, G (euc2ProdToEuc4 (u, w)) = D.extMap (euc2ProdToEuc4 (u, φ u + w)) := fun u w => by
        dsimp only [G, shiftMap, Function.comp_apply, euc4FstCLM, euc4SndCLM]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hG_0 : (fun u => G (euc2ProdToEuc4 (u, 0))) = fun u => D.extMap (euc2ProdToEuc4 (u, φ u)) := by
        funext u; rw [hG_eq, add_zero]
      -- `G` has bijective `fderiv` at `(u, 0)` for all `u ∈ closedBall (c j₀) ρ`.
      have hG_bij : ∀ u ∈ Metric.closedBall (c j₀) ρ,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (G (euc2ProdToEuc4 (u, 0))) ∘ G)
            (euc2ProdToEuc4 (u, 0))) := fun u hu => by
        have hu_r₀ : ‖u‖ ≤ r₀ := hball_sub_r₀ j₀ u (by
          have h1 : ‖u - c j₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          linarith)
        have hu1 : ‖u‖ ≤ 1 := hu_r₀.trans (hr₀_lt.le.trans hR_le)
        have hφu1 : ‖φ u‖ ≤ 1 := by
          have h1 := (hφ_bd u).1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨φ u, mem_closedBall_zero_iff.mpr hφu1⟩)
        have hsh_eq : shiftMap (euc2ProdToEuc4 (u, 0)) = handleToEuc4 p_h := by
          dsimp only [shiftMap, handleToEuc4, p_h, euc4FstCLM, euc4SndCLM]
          simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hpt : G (euc2ProdToEuc4 (u, 0)) = D.extMap (handleToEuc4 p_h) := congrArg D.extMap hsh_eq
        let e := chartAt Euc4 (G (euc2ProdToEuc4 (u, 0)))
        have hdD : DifferentiableAt ℝ (e ∘ D.extMap) (shiftMap (euc2ProdToEuc4 (u, 0))) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
              (mem_chart_source Euc4 _)).comp _ D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        have hcomp := (hdD.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
          (hsh_cd.differentiable (by simp) _).hasFDerivAt).fderiv
        change Function.Bijective (fderiv ℝ ((e ∘ D.extMap) ∘ shiftMap) (euc2ProdToEuc4 (u, 0)))
        rw [hcomp, hsh_eq]
        have he_eq : e = chartAt Euc4 (D.extMap (handleToEuc4 p_h)) := congrArg (chartAt Euc4) hpt
        rw [he_eq]
        exact (hD_bij p_h).comp (hsh_bij (euc2ProdToEuc4 (u, 0)))
      -- Stability threshold `ε_prev` for already-transverse `P_cov k`.
      obtain ⟨ε_prev, hε_prev_pos, hε_prev_spec⟩ :=
        swarmW09B_transverse_open_c1_compact orient hG_sm (hP_cpt k) (by simpa [hG_0] using hφ_tr)
      -- Budget room `ε_rem > 0` keeping `‖φ + ψ‖ < ε_max` and `‖D(φ + ψ)‖ < ε_max`.
      have hroom_ex : ∃ ε_rem : ℝ, 0 < ε_rem ∧
          ∀ u : Euc 2, ‖φ u‖ + ε_rem ≤ ε_max ∧ ‖fderiv ℝ φ u‖ + ε_rem ≤ ε_max := by
        let K_supp : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (r₀ + 1)
        have hK_cpt : IsCompact K_supp := isCompact_closedBall _ _
        have hK_ne : K_supp.Nonempty := ⟨0, mem_closedBall_self (by linarith)⟩
        obtain ⟨u₀, _, hu₀⟩ := hK_cpt.exists_isMaxOn hK_ne hφ_cd.continuous.norm.continuousOn
        obtain ⟨u₁, _, hu₁⟩ := hK_cpt.exists_isMaxOn hK_ne ((hφ_cd.continuous_fderiv (by simp)).norm).continuousOn
        let ε_rem : ℝ := min ((ε_max - ‖φ u₀‖) / 2) ((ε_max - ‖fderiv ℝ φ u₁‖) / 2)
        have hrem_pos : 0 < ε_rem := lt_min (by linarith [(hφ_bd u₀).1]) (by linarith [(hφ_bd u₁).2])
        refine ⟨ε_rem, hrem_pos, fun u => ?_⟩
        by_cases hu : u ∈ K_supp
        · have h0 : ‖φ u‖ ≤ ‖φ u₀‖ := hu₀ hu
          have h1 : ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ φ u₁‖ := hu₁ hu
          have hr0 : ε_rem ≤ (ε_max - ‖φ u₀‖) / 2 := min_le_left _ _
          have hr1 : ε_rem ≤ (ε_max - ‖fderiv ℝ φ u₁‖) / 2 := min_le_right _ _
          exact ⟨by linarith [(hφ_bd u₀).1], by linarith [(hφ_bd u₁).2]⟩
        · have hgt : r₀ < ‖u‖ := by
            have : r₀ + 1 < ‖u‖ := by simpa [K_supp, Metric.mem_closedBall, dist_zero_right] using hu
            linarith
          have h0 : φ u = 0 := hφ_supp u hgt
          have hev : φ =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            exact hφ_supp w hw
          have h1 : fderiv ℝ φ u = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          have hr0 : ε_rem ≤ (ε_max - ‖φ u₀‖) / 2 := min_le_left _ _
          simp only [h0, h1, norm_zero, zero_add]
          exact ⟨by linarith [norm_nonneg (φ u₀), (hφ_bd u₀).1], by linarith [norm_nonneg (φ u₀), (hφ_bd u₀).1]⟩
      obtain ⟨ε_rem, hε_rem_pos, hε_rem_spec⟩ := hroom_ex
      -- Invoke Sard Engine A on `closedBall (c j₀) ρ` against `G(·, 0)` on `OpenD2 \ closedBall (c j₀) (3 * ρ)`.
      let ε_step : ℝ := min ε_prev ε_rem
      have hε_step_pos : 0 < ε_step := lt_min hε_prev_pos hε_rem_pos
      have h3ρ_pos : 0 < 3 * ρ := by linarith
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded (c j₀) h3ρ_pos
      let η : ℝ := min ε_step (ε_step / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hε_step_pos (div_pos hε_step_pos (by linarith))
      let V0 : Set (Euc 2) := OpenD2 \ Metric.closedBall (c j₀) (3 * ρ)
      have hV0_open : IsOpen V0 := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      have hsurf_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun u => G (euc2ProdToEuc4 (u, 0))) V0 :=
        (hG_sm.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
      obtain ⟨cv, hcv_lt, hcv_tr, _⟩ := exists_small_normal_shift_transverse_and_avoiding
        hG_sm (isCompact_closedBall (c j₀) ρ) hG_bij
        (m := 1) (V := fun _ => V0) (surf := fun _ => fun u => G (euc2ProdToEuc4 (u, 0)))
        (fun _ => hV0_open) (fun _ => hsurf_sm) Set.finite_empty hη_pos
      let ψ : Euc 2 → Euc 2 := fun u => radialBump2D (c j₀) (3 * ρ) u • cv
      have hψ_cd : ContDiff ℝ ∞ ψ := (radialBump2D_contDiff (c j₀) (3 * ρ)).smul contDiff_const
      have hψ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → ψ u = 0 := fun u hu => by
        have hge : (3 / 4 : ℝ) * (3 * ρ) ≤ ‖u - c j₀‖ := by
          by_contra hlt; push Not at hlt
          have hle := hball_sub_r₀ j₀ u (by linarith)
          linarith
        simp only [ψ, radialBump2D_zero_of_ge h3ρ_pos hge, zero_smul]
      have hψ_bd : ∀ u : Euc 2, ‖ψ u‖ < ε_step ∧ ‖fderiv ℝ ψ u‖ < ε_step := fun u => by
        constructor
        · have hIcc := radialBump2D_mem_Icc (c j₀) (3 * ρ) u
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
          have hc1 : ‖cv‖ < ε_step := lt_of_lt_of_le hcv_lt (min_le_left _ _)
          nlinarith [norm_nonneg cv]
        · have h1 := swarmW09B_fderiv_smul_const_norm_le (radialBump2D_contDiff (c j₀) (3 * ρ)) cv u
          have hc2 : ‖cv‖ < ε_step / (B_bump + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
          have hB1 : 0 < B_bump + 1 := by linarith
          calc ‖fderiv ℝ ψ u‖ ≤ ‖fderiv ℝ (radialBump2D (c j₀) (3 * ρ)) u‖ * ‖cv‖ := h1
            _ ≤ B_bump * ‖cv‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg cv)
            _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
            _ < (B_bump + 1) * (ε_step / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
            _ = ε_step := mul_div_cancel₀ _ hB1.ne'
      let φ' : Euc 2 → Euc 2 := fun u => φ u + ψ u
      have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.add hψ_cd
      have hφ'_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ' u = 0 := fun u hu => by
        simp [φ', hφ_supp u hu, hψ_supp u hu]
      have hφ'_bd : ∀ u : Euc 2, ‖φ' u‖ < ε_max ∧ ‖fderiv ℝ φ' u‖ < ε_max := fun u => by
        have hrm := hε_rem_spec u
        have hψ0 : ‖ψ u‖ < ε_rem := lt_of_lt_of_le (hψ_bd u).1 (min_le_right _ _)
        have hψ1 : ‖fderiv ℝ ψ u‖ < ε_rem := lt_of_lt_of_le (hψ_bd u).2 (min_le_right _ _)
        constructor
        · exact (norm_add_le (φ u) (ψ u)).trans_lt (by linarith)
        · have hfd : fderiv ℝ φ' u = fderiv ℝ φ u + fderiv ℝ ψ u :=
            ((hφ_cd.differentiable (by simp) u).hasFDerivAt.add
              (hψ_cd.differentiable (by simp) u).hasFDerivAt).fderiv
          rw [hfd]
          exact (norm_add_le _ _).trans_lt (by linarith)
      refine ⟨φ', hφ'_cd, hφ'_supp, hφ'_bd, fun p hp => ?_⟩
      rcases hp.1 with ⟨j, hj_lt, hp1_mem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj_prev | hj_eq
      · have hprev := hε_prev_spec ψ hψ_cd
          (fun u => ⟨lt_of_lt_of_le (hψ_bd u).1 (min_le_left _ _),
            lt_of_lt_of_le (hψ_bd u).2 (min_le_left _ _)⟩)
          p ⟨⟨j, hj_prev, hp1_mem⟩, hp.2⟩
        simpa only [hG_eq, φ'] using hprev
      · have hj_is : j = j₀ := Fin.ext hj_eq
        subst hj_is
        intro hEq
        -- `p.2` must have `‖p.2‖ < r_buf` (by `ε_out`!), hence `p.2 ∈ V0` and `ψ = 0` near `p.2`!
        have hp2_lt : ‖(p.2 : Euc 2)‖ < r_buf := by
          by_contra hge; push Not at hge
          have hK : p ∈ K_out := ⟨hp.2, Or.inr hge⟩
          exact hε_out_spec p hK (φ' p.1.1) (φ' p.2.1)
            (lt_of_lt_of_le (hφ'_bd p.1.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (lt_of_lt_of_le (hφ'_bd p.2.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            hEq
        have hp2_V0 : p.2.1 ∈ V0 := by
          refine ⟨mem_ball_zero_iff.mpr (lt_of_lt_of_le hp2_lt (hr_buf_lt.le.trans hR_le)), ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm]; push Not
          have h1 : ‖p.1.1 - c j₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp1_mem
          have htri := norm_add_le (p.1.1 - c j₀) (c j₀ - p.2.1)
          rw [sub_add_sub_cancel] at htri
          rw [norm_sub_rev (c j₀) p.2.1] at htri
          linarith [hp.2]
        have hp2_gt : 3 * ρ < ‖p.2.1 - c j₀‖ := by
          have := hp2_V0.2
          rw [Metric.mem_closedBall, dist_eq_norm] at this; exact not_le.mp this
        -- Near `p.1.1`: `radialBump2D (c j₀) (3 * ρ) = 1`, so `φ' = φ + cv`!
        have hev1 : (fun u => D.extMap (euc2ProdToEuc4 (u, φ' u))) =ᶠ[𝓝 p.1.1]
            fun u => G (euc2ProdToEuc4 (u, cv)) := by
          have hlt1 : ‖p.1.1 - c j₀‖ < (3 / 2 : ℝ) * ρ := by
            have h1 : ‖p.1.1 - c j₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp1_mem
            linarith
          filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt1]
            with u hu
          dsimp only [Pi.sub_apply, id_eq] at hu
          rw [hG_eq]; congr 2; dsimp only [φ', ψ]
          rw [radialBump2D_one_of_le h3ρ_pos (by linarith : ‖u - c j₀‖ ≤ (3 * ρ) / 2), one_smul]
        -- Near `p.2.1`: `radialBump2D (c j₀) (3 * ρ) = 0`, so `φ' = φ`!
        have hev2 : (fun v => D.extMap (euc2ProdToEuc4 (v, φ' v))) =ᶠ[𝓝 p.2.1]
            fun v => G (euc2ProdToEuc4 (v, 0)) := by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hp2_gt]
            with v hv
          dsimp only [Pi.sub_apply, id_eq] at hv
          rw [hG_eq, add_zero]; congr 2; dsimp only [φ', ψ]
          rw [radialBump2D_zero_of_ge h3ρ_pos (by linarith : (3 / 4 : ℝ) * (3 * ρ) ≤ ‖v - c j₀‖),
            zero_smul, add_zero]
        have hEqG : G (euc2ProdToEuc4 (p.1.1, cv)) = G (euc2ProdToEuc4 (p.2.1, 0)) :=
          (hev1.self_of_nhds).symm.trans (hEq.trans hev2.self_of_nhds)
        have htrG := hcv_tr 0 p.1.1 hp1_mem p.2.1 hp2_V0 hEqG
        -- Transfer `IsManifoldTransverseAt 4` along local equality `hev1`, `hev2`!
        let e := chartAt Euc4 (D.extMap (euc2ProdToEuc4 (p.1.1, φ' p.1.1)))
        have he_eq : e = chartAt Euc4 (G (euc2ProdToEuc4 (p.1.1, cv))) :=
          congrArg (chartAt Euc4) hev1.self_of_nhds
        change LinearMap.range (fderiv ℝ (e ∘ fun u => D.extMap (euc2ProdToEuc4 (u, φ' u))) p.1.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ fun v => D.extMap (euc2ProdToEuc4 (v, φ' v))) p.2.1).toLinearMap = ⊤
        rw [(hev1.fun_comp e).fderiv_eq, (hev2.fun_comp e).fderiv_eq, he_eq]
        exact htrG
  -- 9. Extract `φ := φ_N` and assemble `D' := collarShearDisc D ... φ`!
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_bd, hφ_tr⟩ := hind N le_rfl
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_bd u).1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hφ_eb : ∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound := fun u =>
    ⟨lt_of_lt_of_le (hφ_bd u).1 ((min_le_left _ _).trans (min_le_left _ _)),
     lt_of_lt_of_le (hφ_bd u).2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm hD_bij
  have hD'_sep : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → δ_inj ≤ ‖x.1 - y.1‖ := fun x y hne hEq => by
    by_contra hlt; push Not at hlt
    rw [hD'_core x, hD'_core y] at hEq
    exact hinj φ hφ_cd
      (fun u _ => lt_of_lt_of_le (hφ_bd u).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (fun u _ => lt_of_lt_of_le (hφ_bd u).2 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      x y hlt hne hEq
  have hD'_buf : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < r_buf ∧ ‖y.1‖ < r_buf := fun x y hne hEq => by
    have hsep := hD'_sep x y hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    constructor
    · by_contra hge; push Not at hge
      exact hε_out_spec (x, y) ⟨hsep, Or.inl hge⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_bd x.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        (lt_of_lt_of_le (hφ_bd y.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        hEq
    · by_contra hge; push Not at hge
      exact hε_out_spec (x, y) ⟨hsep, Or.inr hge⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_bd x.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        (lt_of_lt_of_le (hφ_bd y.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        hEq
  refine ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_norm, hφ_eb, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hb := hD'_buf x y hne hEq
    exact ⟨hb.1.trans hr_buf_lt, hb.2.trans hr_buf_lt⟩
  · intro x y hne hEq
    have hsep := hD'_sep x y hne hEq
    have hb := hD'_buf x y hne hEq
    obtain ⟨j, hj_mem⟩ := hc_cov x.1 hb.1.le
    have htr := hφ_tr (x, y) ⟨⟨j, j.2, hj_mem⟩, hsep⟩
    have hEq' : discCoreMap4D D' x.1 = discCoreMap4D D' y.1 := by
      rw [hD'_map]; dsimp only; rw [← hD'_core x, ← hD'_core y]; exact hEq
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq', hD'_map]
    exact htr
  · intro x hx
    by_cases hle : ‖x.1‖ ≤ r₀
    · rw [hD'_core x]
      exact hε_cl_spec ⟨x, hle⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_bd x.1).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · push Not at hle
      rw [hD'_core x, hφ_supp x.1 hle, swarmW09B_disc_extMap_core_eq]
      exact hCl_avoid x hx
  · intro l
    exact hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm fun u _ =>
      ⟨lt_of_lt_of_le (hφ_bd u).1 (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l)),
       lt_of_lt_of_le (hφ_bd u).2 (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l))⟩

/-- **Collar-Preserving Mutual Transversality & Point-Avoidance Engine**:
Collar-preserving `0 < R ≤ 1` version of `disc_make_transverse_to_discs_and_avoid` with arbitrary
`C¹`-smallness `ε_bound > 0`, closed-obstacle preservation on `{‖x‖ < R}`, and exact framing
preservation on `{R ≤ ‖p.1‖}`! -/
theorem swarmW09B_disc_make_transverse_to_discs_and_avoid_collar
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    (hZ_central : ∀ x : ClosedD2, D.core x ∈ Z_avoid → ‖x.1‖ < R)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    {ε_bound : ℝ} (hε_bound : 0 < ε_bound) :
    ∃ (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
      (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
      (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
      (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
      (∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound) ∧
      let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hD_open : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
    ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.trans_le hR_le⟩
  obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
    swarmW09B_collar_stability_self orient D hD_bij hD_open htransv_self
  choose _ ε_S hε_S_pos hstab_S using fun l : Fin mS =>
    swarmW09B_collar_stability_sphere orient D hD_bij (S l) (hS_bdy l) (htransv_S l)
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  -- 1. Bound ALL `D ∩ E j`, `D ∩ Z_avoid`, and `DP(D)` inside `closedBall 0 r_m` (`0 < r_m < R`).
  let B_col : Set ClosedD2 :=
    (⋃ j : Fin mE, D.core ⁻¹' Set.range (E j).core) ∪ (D.core ⁻¹' Z_avoid) ∪
      (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2})
  have hB_col_cpt : IsCompact B_col := by
    have hcl1 : IsClosed (⋃ j : Fin mE, D.core ⁻¹' Set.range (E j).core) :=
      isClosed_iUnion_of_finite fun j =>
        ((isCompact_range (E j).core.continuous).isClosed).preimage D.core.continuous
    have hcl2 : IsClosed (D.core ⁻¹' Z_avoid) := hZ_fin.isClosed.preimage D.core.continuous
    have hcl3 : IsClosed (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}) :=
      (hDP_fin.image Prod.fst).isClosed
    exact ((hcl1.union hcl2).union hcl3).isCompact
  have hB_col_lt : ∀ x ∈ B_col, ‖x.1‖ < R := fun x hx => by
    rcases hx with (hxE | hxZ) | ⟨p, hp, rfl⟩
    · obtain ⟨j, y, hyEq⟩ := Set.mem_iUnion.mp hxE
      exact (hD_E_central j x y hyEq.symm).1
    · exact hZ_central x hxZ
    · exact (hD_self_central p.1 p.2 hp.1 hp.2).1
  have hr_m_ex : ∃ r_m : ℝ, R / 2 ≤ r_m ∧ r_m < R ∧ ∀ x ∈ B_col, ‖x.1‖ ≤ r_m := by
    by_cases hne : B_col.Nonempty
    · obtain ⟨xm, hxm_in, hxm_max⟩ := hB_col_cpt.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
      exact ⟨max (R / 2) ‖xm.1‖, le_max_left _ _, max_lt (by linarith) (hB_col_lt xm hxm_in),
        fun x hx => (hxm_max hx).trans (le_max_right _ _)⟩
    · exact ⟨R / 2, le_rfl, by linarith, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨r_m, hr_m_ge, hr_m_lt, hr_m_spec⟩ := hr_m_ex
  let r₁ : ℝ := (r_m + R) / 2
  let r₂ : ℝ := (r_m + 3 * R) / 4
  let r₀ : ℝ := (r₂ + R) / 2
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr₂_lt_r₀ : r₂ < r₀ := by dsimp only [r₂, r₀]; linarith
  have hr₀_pos : 0 < r₀ := lt_trans hr₁_pos (hr₁_lt_r₂.trans hr₂_lt_r₀)
  have hr₀_lt : r₀ < R := by dsimp only [r₀, r₂]; linarith
  -- 2. Outer annulus `Col := {r₁ ≤ ‖x‖}` avoids `E j`, `Z_avoid`, and self-hits!
  let Col : Set ClosedD2 := {x : ClosedD2 | r₁ ≤ ‖x.1‖}
  have hCol_cpt : IsCompact Col := (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
  have : CompactSpace Col := isCompact_iff_compactSpace.mp hCol_cpt
  have hCol_notB : ∀ x : Col, x.1 ∉ B_col := fun x hx => by
    have hle := hr_m_spec x.1 hx
    have hge : r₁ ≤ ‖x.1.1‖ := x.2
    dsimp only [r₁] at hge; linarith
  choose ε_colE hε_colE_pos hε_colE_spec using fun j : Fin mE =>
    swarmW09B_compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Col × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
      (F₂ := fun zv : ClosedD2 × Euc 2 => (E j).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
      ((E j).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (isCompact_univ : IsCompact (Set.univ : Set (Col × ClosedD2)))
      (fun z _ hEq => by
        rw [swarmW09B_disc_extMap_core_eq, swarmW09B_disc_extMap_core_eq] at hEq
        exact hCol_notB z.1 (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, z.2, hEq.symm⟩))))
  obtain ⟨ε_colZ, hε_colZ_pos, hε_colZ_spec⟩ := swarmW09B_compact_avoid_closed_of_c0_small
    (F := fun zv : Col × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hZ_fin.isClosed
    (fun x hxZ => by
      rw [swarmW09B_disc_extMap_core_eq] at hxZ
      exact hCol_notB x (Or.inl (Or.inr hxZ)))
  let K_outSelf : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ (r₁ ≤ ‖(p.1 : Euc 2)‖ ∨ r₁ ≤ ‖(p.2 : Euc 2)‖)}
  have hK_outSelf_cpt : IsCompact K_outSelf :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm))).isCompact
  obtain ⟨ε_colSelf, hε_colSelf_pos, hε_colSelf_spec⟩ := swarmW09B_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_outSelf_cpt
    (fun z hz hEq => by
      rw [swarmW09B_disc_extMap_core_eq, swarmW09B_disc_extMap_core_eq] at hEq
      have hne : z.1 ≠ z.2 := fun h => by
        have hge : δ_inj ≤ ‖(z.1 : Euc 2) - (z.2 : Euc 2)‖ := hz.1
        rw [h, sub_self, norm_zero] at hge; linarith
      rcases hz.2 with h1 | h2
      · exact hCol_notB ⟨z.1, h1⟩ (Or.inr ⟨z, ⟨hne, hEq⟩, rfl⟩)
      · exact hCol_notB ⟨z.2, h2⟩ (Or.inr ⟨(z.2, z.1), ⟨hne.symm, hEq.symm⟩, rfl⟩))
  -- 3. `ClosedAvoid` on `closedBall 0 r₀`:
  let CB : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀}
  have hCB_cpt : IsCompact CB := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have : CompactSpace CB := isCompact_iff_compactSpace.mp hCB_cpt
  obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmW09B_compact_avoid_closed_of_c0_small
    (F := fun zv : CB × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hCl_closed
    (fun x => by
      rw [swarmW09B_disc_extMap_core_eq]
      exact hCl_avoid x.1 (lt_of_le_of_lt x.2 hr₀_lt))
  -- 4. Combine all thresholds and invoke Engine A on `closedBall 0 r₁`.
  let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
  obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := swarmW09B_finset_fold_min (1 : ℝ) ε_S zero_lt_one hε_S_pos
  let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_colE
  obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := swarmW09B_finset_fold_min (1 : ℝ) ε_colE zero_lt_one hε_colE_pos
  let ε_all : ℝ :=
    min (min (min ε_bound (1 / 4)) (min ε_self ε_S_all))
      (min (min ε_E_all ε_colZ) (min (min ε_inj ε_colSelf) ε_cl))
  have hε_all_pos : 0 < ε_all :=
    lt_min (lt_min (lt_min hε_bound (by norm_num)) (lt_min hε_self_pos hε_S_all_pos))
      (lt_min (lt_min hε_E_all_pos hε_colZ_pos) (lt_min (lt_min hε_inj_pos hε_colSelf_pos) hε_cl_pos))
  obtain ⟨B_bump, hB_pos, hB_le⟩ := discInteriorBump_fderiv_bounded hr₁_pos hr₁_lt_r₂
  let η : ℝ := min ε_all (ε_all / (B_bump + 1))
  have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
  have hK0_D2 : ∀ u ∈ Metric.closedBall (0 : Euc 2) r₁, u ∈ ClosedD2 := fun u hu => by
    rw [ClosedD2, mem_closedBall_zero_iff]
    have h1 : ‖u‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    linarith [hr₁_lt_r₂, hr₂_lt_r₀, hr₀_lt, hR_le]
  obtain ⟨c, hc_lt, hc_tr, hc_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
    D.contMDiff_extMap (isCompact_closedBall (0 : Euc 2) r₁)
    (fun u hu => hD_bij (⟨u, hK0_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
    (m := mE) (V := fun _ => OpenD2) (surf := fun j => discCoreMap4D (E j))
    (fun _ => Metric.isOpen_ball)
    (fun j => ((E j).contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
    hZ_fin hη_pos
  -- 5. Build `φ := discInteriorBump r₁ r₂ • c` and `D' := collarShearDisc D ... φ`.
  let φ : Euc 2 → Euc 2 := fun u => discInteriorBump r₁ r₂ u • c
  have hφ_cd : ContDiff ℝ ∞ φ := (discInteriorBump_contDiff r₁ r₂).smul contDiff_const
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by
    dsimp only [φ]; rw [discInteriorBump_zero_of_ge hr₁_pos hr₁_lt_r₂ (by linarith), zero_smul]
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
    have hIcc := discInteriorBump_mem_Icc r₁ r₂ u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
    have hc1 : ‖c‖ < ε_all := lt_of_lt_of_le hc_lt (min_le_left _ _)
    nlinarith [norm_nonneg c]
  have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
    have h1 := swarmW09B_fderiv_smul_const_norm_le (discInteriorBump_contDiff r₁ r₂) c u
    have hc2 : ‖c‖ < ε_all / (B_bump + 1) := lt_of_lt_of_le hc_lt (min_le_right _ _)
    have hB1 : 0 < B_bump + 1 := by linarith
    calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ (discInteriorBump r₁ r₂) u‖ * ‖c‖ := h1
      _ ≤ B_bump * ‖c‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg c)
      _ ≤ (B_bump + 1) * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
      _ < (B_bump + 1) * (ε_all / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
      _ = ε_all := mul_div_cancel₀ _ hB1.ne'
  have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_norm u).le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_sub := collarShearDisc_range_subset D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_E_lt : ∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < r₁ ∧ ‖y.1‖ < 1 := by
    intro j x y hEq
    constructor
    · by_contra hge; push Not at hge
      have hEq' : D.extMap (euc2ProdToEuc4 (x.1, φ x.1)) = (E j).extMap (euc2ProdToEuc4 (y.1, 0)) := by
        rw [← hD'_core x, hEq, swarmW09B_disc_extMap_core_eq]
      exact hε_colE_spec j (⟨x, hge⟩, y) (Set.mem_univ _) (φ x.1) 0
        (lt_of_lt_of_le (hφ_norm x.1) (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (hε_E_all_le j)))
        (by simp [hε_colE_pos j]) hEq'
    · by_contra hge
      have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp ((hD_bdy_E j).mono_left hD'_sub)
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ ⟨q_att, (hEq.trans ((E j).agrees_boundary q_att)).symm⟩
  refine ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd,
    fun u => ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hsep : δ_inj ≤ ‖x.1 - y.1‖ := by
      by_contra hlt; push Not at hlt
      rw [hD'_core x, hD'_core y] at hEq
      exact hinj φ hφ_cd
        (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
        (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
        x y hlt hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    have hlt1 : ‖x.1‖ < r₁ := by
      by_contra hge; push Not at hge
      exact hε_colSelf_spec (x, y) ⟨hsep, Or.inl hge⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        hEq
    have hlt2 : ‖y.1‖ < r₁ := by
      by_contra hge; push Not at hge
      exact hε_colSelf_spec (x, y) ⟨hsep, Or.inr hge⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        hEq
    exact ⟨hlt1.trans (hr₁_lt_r₂.trans (hr₂_lt_r₀.trans hr₀_lt)),
      hlt2.trans (hr₁_lt_r₂.trans (hr₂_lt_r₀.trans hr₀_lt))⟩
  · intro j x y hEq
    have h := hD'_E_lt j x y hEq
    exact ⟨h.1.trans (hr₁_lt_r₂.trans (hr₂_lt_r₀.trans hr₀_lt)), h.2⟩
  · intro x hx
    by_cases hle : ‖x.1‖ ≤ r₀
    · rw [hD'_core x]
      exact hε_cl_spec ⟨x, hle⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    · push Not at hle
      rw [hD'_core x, hφ_supp x.1 hle, swarmW09B_disc_extMap_core_eq]
      exact hCl_avoid x hx
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
    rw [hD'_core x] at hxZ
    by_cases hcol : r₁ ≤ ‖x.1‖
    · exact hε_colZ_spec ⟨x, hcol⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hxZ
    · push Not at hcol
      have hb1 : discInteriorBump r₁ r₂ x.1 = 1 := discInteriorBump_one_of_le hr₁_pos hr₁_lt_r₂ hcol.le
      simp only [φ, hb1, one_smul] at hxZ
      exact hc_avoid x.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hcol.le) hxZ
  · exact hstab_self hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
      ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
       lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  · intro l
    exact hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
      ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l)),
       lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l))⟩
  · intro j x y hEq
    obtain ⟨hx_lt, hy_lt⟩ := hD'_E_lt j x y hEq
    have hnhds : discCoreMap4D D' =ᶠ[𝓝 x.1] fun w => D.extMap (euc2ProdToEuc4 (w, c)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lt] with w hw
      rw [hD'_map]; dsimp only [φ]; rw [discInteriorBump_one_of_le hr₁_pos hr₁_lt_r₂ hw.le, one_smul]
    have hEq_map : discCoreMap4D D' x.1 = discCoreMap4D (E j) y.1 := by
      rw [hD'_map]; dsimp only; rw [← hD'_core x, hEq, discCoreMap4D, swarmW09B_disc_extMap_core_eq]
    have hEq_c : D.extMap (euc2ProdToEuc4 (x.1, c)) = discCoreMap4D (E j) y.1 :=
      (hnhds.self_of_nhds).symm.trans hEq_map
    have htr_c := hc_tr j x.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_lt.le)
      y.1 (mem_ball_zero_iff.mpr hy_lt) hEq_c
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map]
    intro _
    let e := chartAt Euc4 (discCoreMap4D D' x.1)
    have he_eq : e = chartAt Euc4 (D.extMap (euc2ProdToEuc4 (x.1, c))) :=
      congrArg (chartAt Euc4) hnhds.self_of_nhds
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D') x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (E j)) y.1).toLinearMap = ⊤
    rw [(hnhds.fun_comp e).fderiv_eq, he_eq]
    exact htr_c

/-- **Collar-Preserving Triple-Point Elimination Engine**:
Collar-preserving `0 < R ≤ 1` version of `disc_eliminate_bad_self_dp` with arbitrary `C⁰` distance
bound `ε_dist > 0`, closed-obstacle preservation on `{‖x‖ < R}`, and exact framing preservation on
`{R ≤ ‖p.1‖}`! -/
theorem swarmW09B_disc_eliminate_bad_self_dp_collar
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R : ℝ} (_hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoid)
    (hdisj_Z : Disjoint (Set.range D.core) Z_avoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (htransv_E : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ D' : CInfFramedDisc b,
      Set.range D'.framing ⊆ Set.range D.framing ∧
      D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      D'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2} ≃
          {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (l : Fin mS) (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (S l).core y) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  let isBad (Dc : CInfFramedDisc b) (p : ClosedD2 × ClosedD2) : Prop :=
    (p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2) ∧
      ((∃ x₃ : ClosedD2, x₃ ≠ p.1 ∧ x₃ ≠ p.2 ∧ Dc.core p.1 = Dc.core x₃) ∨
       (∃ (l : Fin mS) (y : SphereS2), Dc.core p.1 = (S l).core y) ∨
       (∃ (j : Fin mE) (y : ClosedD2), Dc.core p.1 = (E j).core y))
  have hmain : ∀ (k : ℕ) (Dc : CInfFramedDisc b) (ε_d : ℝ), 0 < ε_d →
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) →
      (∀ j : Fin mE, Disjoint (Set.range Dc.framing) (Set.range (bE j).map)) →
      (∀ x : ClosedD2, ‖x.1‖ < R → Dc.core x ∉ ClosedAvoid) →
      Disjoint (Set.range Dc.core) Z_avoid →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), Dc.core x = (S l).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (sphereLocalCoreMap4D (S l) y)
          x.1 (sphereLocalCoord4D y) ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      ∀ (hbad_fin : {p | isBad Dc p}.Finite), hbad_fin.toFinset.card ≤ k →
      ∃ D' : CInfFramedDisc b,
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        D'.framing '' handleInterior ⊆ Dc.framing '' handleInterior ∧
        D'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          Dc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
        (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = Dc.framing p) ∧
        (∀ x : ClosedD2, dist (D'.core x) (Dc.core x) < ε_d) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
        (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoid) ∧
        Disjoint (Set.range D'.core) Z_avoid ∧
        (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) p.1.1.1 p.1.2.1) ∧
        (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2} ≃
            {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
              (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (sphereLocalCoreMap4D (S l) p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
        (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (l : Fin mS) (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (S l).core y) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
    intro k
    induction k with
    | zero =>
      intro Dc ε_d hε_d hDc_bij hDc_selfC hDc_EC _ hDc_cl hDc_Z _ _ _ hbad_fin hcard0
      have hbad_empty : ∀ p, ¬ isBad Dc p := fun p hp => by
        have hpos : 0 < hbad_fin.toFinset.card := Finset.card_pos.mpr ⟨p, hbad_fin.mem_toFinset.mpr hp⟩
        omega
      refine ⟨Dc, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl,
        fun _ => by simpa [dist_self] using hε_d, hDc_bij, hDc_selfC, hDc_EC, hDc_cl, hDc_Z,
        ⟨Equiv.refl _, fun _ => rfl⟩, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩,
        fun l x₁ x₂ y h12 hEq12 hEqS =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr (Or.inl ⟨l, y, hEqS⟩)⟩,
        fun j x₁ x₂ y h12 hEq12 hEqE =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr (Or.inr ⟨j, y, hEqE⟩)⟩⟩
    | succ k ih =>
      intro Dc ε_d hε_d hDc_bij hDc_selfC hDc_EC hDc_bdyE hDc_cl hDc_Z hDc_self hDc_S hDc_E hbad_fin hcard_le
      by_cases hemp : hbad_fin.toFinset = ∅
      · exact ih Dc ε_d hε_d hDc_bij hDc_selfC hDc_EC hDc_bdyE hDc_cl hDc_Z hDc_self hDc_S hDc_E hbad_fin (by simp [hemp])
      obtain ⟨p₀, hp₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_bad : isBad Dc p₀ := hbad_fin.mem_toFinset.mp hp₀_mem
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have ⟨hp01_ltR, _⟩ := hDc_selfC p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2
      have hDc_open : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
        ⟨(hDc_selfC x y hne hEq).1.trans_le hR_le, (hDc_selfC x y hne hEq).2.trans_le hR_le⟩
      obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
        swarmW09B_collar_stability_self orient Dc hDc_bij hDc_open hDc_self
      choose hS_fin ε_S hε_S_pos hstab_S using fun l : Fin mS =>
        swarmW09B_collar_stability_sphere orient Dc hDc_bij (S l) (hS_bdy l) (hDc_S l)
      choose hE_fin ε_E hε_E_pos hstab_E using fun j : Fin mE =>
        swarmW09B_collar_stability_disc orient Dc hDc_bij (E j)
          (fun x y hEq => ⟨(hDc_EC j x y hEq).1.trans_le hR_le, (hDc_EC j x y hEq).2⟩) (hDc_E j)
      obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj Dc hDc_bij
      obtain ⟨ε_Z, hε_Z_pos, hε_Z_spec⟩ := swarmW09B_compact_avoid_closed_of_c0_small
        (F := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        hZ_fin.isClosed
        (fun x hxZ => Set.disjoint_left.mp hDc_Z ⟨x, (swarmW09B_disc_extMap_core_eq Dc x).symm⟩ hxZ)
      obtain ⟨ε_dist_φ, hε_dist_φ_pos, hε_dist_φ_spec⟩ :=
        swarmW09B_compact_dist_small_of_c0_small Dc (half_pos hε_d)
      -- Choose bump radius `r > 0` isolating `p₀.1` from all other `P_self \ {p₀.1}` and strictly inside `ball 0 R`!
      let DP : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2}
      let P_self : Set ClosedD2 := Prod.fst '' DP
      have hP_other_fin : (P_self \ {p₀.1}).Finite := (hDP_fin.image Prod.fst).sdiff
      have : Fintype (P_self \ {p₀.1} : Set ClosedD2) := hP_other_fin.fintype
      let r : ℝ := Finset.univ.fold min (min (δ_inj / 2) ((R - ‖(p₀.1 : Euc 2)‖) / 2))
        (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
      obtain ⟨hr_pos, hr_le_base, hr_le_other⟩ :=
        swarmW09B_finset_fold_min (min (δ_inj / 2) ((R - ‖(p₀.1 : Euc 2)‖) / 2))
          (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
          (lt_min (half_pos hδ_inj_pos) (by linarith))
          (fun x => half_pos (dist_pos.mpr (Ne.symm x.2.2)))
      have hr_le_inj : r ≤ δ_inj / 2 := hr_le_base.trans (min_le_left _ _)
      have hr_le_R : r ≤ (R - ‖(p₀.1 : Euc 2)‖) / 2 := hr_le_base.trans (min_le_right _ _)
      let r₀_supp : ℝ := ‖(p₀.1 : Euc 2)‖ + 3 / 4 * r
      have hr₀_pos : 0 < r₀_supp := by dsimp only [r₀_supp]; linarith [norm_nonneg (p₀.1 : Euc 2)]
      have hr₀_lt : r₀_supp < R := by dsimp only [r₀_supp]; linarith
      let r_box : ℝ := min (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)
      have hr_box_pos : 0 < r_box := lt_min (by linarith) (by linarith)
      -- Keep all moved double points inside `⋃ p ∈ DP, ball p r_box` and `r_box < R - ‖p.1‖`:
      let K_out : Set (ClosedD2 × ClosedD2) :=
        {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖z.1.1 - z.2.1‖} \ (⋃ p ∈ DP, Metric.ball p r_box)
      have hK_out_cpt : IsCompact K_out :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
          (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      obtain ⟨ε_box, hε_box_pos, hε_box_spec⟩ := swarmW09B_compact_compl_disjoint_of_c0_small
        (F₁ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (F₂ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        hK_out_cpt
        (fun z hz hEq => by
          have hne : z.1 ≠ z.2 := fun h => by
            have hge : δ_inj ≤ ‖z.1.1 - z.2.1‖ := hz.1
            rw [h, sub_self, norm_zero] at hge; linarith
          rw [swarmW09B_disc_extMap_core_eq, swarmW09B_disc_extMap_core_eq] at hEq
          exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, ⟨hne, hEq⟩, Metric.mem_ball_self hr_box_pos⟩))
      -- Also keep `Dc ∩ E j` inside `{‖x‖ < R}` (on `{r₀_supp ≤ ‖x‖}`, `φ x = 0`, so `Dc'` agrees with `Dc` there!):
      -- And keep `ClosedAvoid` avoided on `closedBall 0 r₀_supp`:
      let CB : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀_supp}
      have hCB_cpt : IsCompact CB := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
      have : CompactSpace CB := isCompact_iff_compactSpace.mp hCB_cpt
      obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmW09B_compact_avoid_closed_of_c0_small
        (F := fun zv : CB × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hCl_closed
        (fun x => by rw [swarmW09B_disc_extMap_core_eq]; exact hDc_cl x.1 (lt_of_le_of_lt x.2 hr₀_lt))
      -- Keep all double points away from `W_all` on `closedBall p₀.1 (r / 2)` and away from `W_dp` on transition annulus `A_tr`:
      let W_dp : Set M := (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' DP
      let W_S : Set M := ⋃ l : Fin mS, (fun p : ClosedD2 × SphereS2 => Dc.core p.1) ''
        {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2}
      let W_E : Set M := ⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2}
      let W_all : Set M := W_dp ∪ (W_S ∪ W_E)
      have hW_dp_fin : W_dp.Finite := hDP_fin.image _
      have hW_all_fin : W_all.Finite :=
        hW_dp_fin.union ((Set.finite_iUnion fun l => (hS_fin l).image _).union
          (Set.finite_iUnion fun j => (hE_fin j).image _))
      let A_tr : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - p₀.1.1‖ ∧ ‖x.1 - p₀.1.1‖ ≤ 3 / 4 * r}
      have hA_tr_cpt : IsCompact A_tr :=
        ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
          (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
      have : CompactSpace A_tr := isCompact_iff_compactSpace.mp hA_tr_cpt
      obtain ⟨ε_tr, hε_tr_pos, hε_tr_spec⟩ := swarmW09B_compact_avoid_closed_of_c0_small
        (F := fun zv : A_tr × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hW_dp_fin.isClosed
        (fun x hmem => by
          rw [swarmW09B_disc_extMap_core_eq] at hmem
          obtain ⟨q, hqDP, hqEq⟩ := hmem
          have hx_P : x.1 ∈ P_self := by
            by_cases hxq : x.1 = q.1
            · exact hxq ▸ ⟨q, hqDP, rfl⟩
            · exact ⟨(x.1, q.1), ⟨hxq, hqEq.symm⟩, rfl⟩
          by_cases h0 : x.1 = p₀.1
          · have hx1 : r / 2 ≤ ‖x.1.1 - p₀.1.1‖ := x.2.1
            rw [h0, sub_self, norm_zero] at hx1; linarith
          · have hle := hr_le_other ⟨x.1, hx_P, h0⟩
            have hdist : dist p₀.1 x.1 = ‖x.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
            linarith [x.2.2])
      -- Also keep self-double points outside `{‖x‖ ≥ R}`: since `r₀_supp < R`, for any `‖x‖ ≥ R`, `φ x = 0`!
      -- Wait: could `Dc'.core x = Dc'.core y` with `‖x‖ ≥ R` and `‖y‖ < r₀_supp`?
      -- By `hε_box_spec`, `(x, y) ∈ ball p r_box` for some `p ∈ DP`! So we ALSO shrink `r_box` below `R - ‖p.1‖` and `R - ‖p.2‖`!
      have : Fintype DP := hDP_fin.fintype
      let r_box2 : ℝ := Finset.univ.fold min r_box
        (fun p : DP => min (R - ‖(p.1.1 : Euc 2)‖) (R - ‖(p.1.2 : Euc 2)‖))
      obtain ⟨hr_box2_pos, hr_box2_le_box, hr_box2_le_p⟩ :=
        swarmW09B_finset_fold_min r_box
          (fun p : DP => min (R - ‖(p.1.1 : Euc 2)‖) (R - ‖(p.1.2 : Euc 2)‖))
          hr_box_pos
          (fun p => lt_min (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).1)
            (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).2))
      let K_out2 : Set (ClosedD2 × ClosedD2) :=
        {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖z.1.1 - z.2.1‖} \ (⋃ p ∈ DP, Metric.ball p r_box2)
      have hK_out2_cpt : IsCompact K_out2 :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
          (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      obtain ⟨ε_box2, hε_box2_pos, hε_box2_spec⟩ := swarmW09B_compact_compl_disjoint_of_c0_small
        (F₁ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (F₂ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        hK_out2_cpt
        (fun z hz hEq => by
          have hne : z.1 ≠ z.2 := fun h => by
            have hge : δ_inj ≤ ‖z.1.1 - z.2.1‖ := hz.1
            rw [h, sub_self, norm_zero] at hge; linarith
          rw [swarmW09B_disc_extMap_core_eq, swarmW09B_disc_extMap_core_eq] at hEq
          exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, ⟨hne, hEq⟩, Metric.mem_ball_self hr_box2_pos⟩))
      -- Combine thresholds and pick a tiny normal shift `c` avoiding `W_all` on `closedBall p₀.1 (r / 2)`!
      let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
      obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := swarmW09B_finset_fold_min (1 : ℝ) ε_S zero_lt_one hε_S_pos
      let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_E
      obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := swarmW09B_finset_fold_min (1 : ℝ) ε_E zero_lt_one hε_E_pos
      let ε_all : ℝ :=
        min (min (min ε_self ε_inj) (min ε_S_all ε_E_all))
          (min (min (min ε_Z ε_box2) (min ε_tr (1 / 4))) (min ε_cl ε_dist_φ))
      have hε_all_pos : 0 < ε_all :=
        lt_min (lt_min (lt_min hε_self_pos hε_inj_pos) (lt_min hε_S_all_pos hε_E_all_pos))
          (lt_min (lt_min (lt_min hε_Z_pos hε_box2_pos) (lt_min hε_tr_pos (by norm_num)))
            (lt_min hε_cl_pos hε_dist_φ_pos))
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded p₀.1.1 hr_pos
      let η : ℝ := min ε_all (ε_all / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
      have hK0_D2 : ∀ u ∈ Metric.closedBall p₀.1.1 (r / 2), u ∈ ClosedD2 := fun u hu => by
        rw [ClosedD2, mem_closedBall_zero_iff]
        have h1 : ‖u - p₀.1.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
        linarith [hr_le_R, hR_le]
      obtain ⟨cv, hcv_lt, _, hcv_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
        Dc.contMDiff_extMap (isCompact_closedBall p₀.1.1 (r / 2))
        (fun u hu => hDc_bij (⟨u, hK0_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        (m := 0) (V := Fin.elim0) (surf := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
        hW_all_fin hη_pos
      let φ : Euc 2 → Euc 2 := fun u => radialBump2D p₀.1.1 r u • cv
      have hφ_cd : ContDiff ℝ ∞ φ := (radialBump2D_contDiff p₀.1.1 r).smul contDiff_const
      have hφ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → φ u = 0 := fun u hu => by
        have hge : 3 / 4 * r ≤ ‖u - p₀.1.1‖ := by
          have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
          dsimp only [r₀_supp] at hu; linarith
        dsimp only [φ]
        rw [radialBump2D_zero_of_ge hr_pos hge, zero_smul]
      have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
        have hIcc := radialBump2D_mem_Icc p₀.1.1 r u
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
        have hc1 : ‖cv‖ < ε_all := lt_of_lt_of_le hcv_lt (min_le_left _ _)
        nlinarith [norm_nonneg cv]
      have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
        have h1 := swarmW09B_fderiv_smul_const_norm_le (radialBump2D_contDiff p₀.1.1 r) cv u
        have hc2 : ‖cv‖ < ε_all / (B_bump + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
        have hB1 : 0 < B_bump + 1 := by linarith
        calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ (radialBump2D p₀.1.1 r) u‖ * ‖cv‖ := h1
          _ ≤ B_bump * ‖cv‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg cv)
          _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
          _ < (B_bump + 1) * (ε_all / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
          _ = ε_all := mul_div_cancel₀ _ hB1.ne'
      have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
        (hφ_norm u).le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      let D₁ := collarShearDisc Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_core := collarShearDisc_core_eq Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_sub := collarShearDisc_range_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_int := collarShearDisc_int_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_openB := collarShearDisc_openBase_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_bij := collarShearDisc_bijective_fderiv Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = Dc.framing p :=
        fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij hp
      have hD₁_dist : ∀ x : ClosedD2, dist (D₁.core x) (Dc.core x) < ε_d / 2 := fun x => by
        rw [hD₁_core x]
        exact hε_dist_φ_spec x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      -- Stability bijections:
      obtain ⟨e1_self, he1_self⟩ := hstab_self hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
        ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
         lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
      choose e1_S he1_S using fun l : Fin mS => hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
        ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hε_S_all_le l)),
         lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hε_S_all_le l))⟩
      choose e1_E he1_E using fun j : Fin mE => hstab_E j hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
        ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_E_all_le j)),
         lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_E_all_le j))⟩
      -- Every off-diagonal self-hit of `D₁` lies inside `ball p r_box2` for some `p ∈ DP`!
      have hD₁_in_box : ∀ z : ClosedD2 × ClosedD2, z.1 ≠ z.2 → D₁.core z.1 = D₁.core z.2 →
          ∃ p ∈ DP, z ∈ Metric.ball p r_box2 := fun z hne hEq => by
        have hsep : δ_inj ≤ ‖z.1.1 - z.2.1‖ := by
          by_contra hlt; push Not at hlt
          rw [hD₁_core z.1, hD₁_core z.2] at hEq
          exact hinj φ hφ_cd
            (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            z.1 z.2 hlt hne hEq
        by_contra hnot
        have hzK : z ∈ K_out2 := ⟨hsep, fun hm => by
          obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hm; exact hnot ⟨p, hp, hzp⟩⟩
        rw [hD₁_core z.1, hD₁_core z.2] at hEq
        exact hε_box2_spec z hzK (φ z.1.1) (φ z.2.1)
          (lt_of_lt_of_le (hφ_norm z.1.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
          (lt_of_lt_of_le (hφ_norm z.2.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
          hEq
      have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R := fun x y hne hEq => by
        obtain ⟨p, hp, hzp⟩ := hD₁_in_box (x, y) hne hEq
        have hdist := Metric.mem_ball.mp hzp
        have hd1 : dist x.1 p.1.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) hdist
        have hd2 : dist y.1 p.2.1 < r_box2 := lt_of_le_of_lt (le_max_right _ _) hdist
        have hle := hr_box2_le_p ⟨p, hp⟩
        have htr1 : ‖x.1‖ ≤ ‖p.1.1‖ + dist x.1 p.1.1 := by
          rw [dist_eq_norm]; have := norm_add_le (x.1 - p.1.1) p.1.1; rw [sub_add_cancel] at this; linarith
        have htr2 : ‖y.1‖ ≤ ‖p.2.1‖ + dist y.1 p.2.1 := by
          rw [dist_eq_norm]; have := norm_add_le (y.1 - p.2.1) p.2.1; rw [sub_add_cancel] at this; linarith
        exact ⟨by linarith [le_trans hle (min_le_left _ _)], by linarith [le_trans hle (min_le_right _ _)]⟩
      have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 := fun j x y hEq => by
        constructor
        · by_contra hge; push Not at hge
          have hDc_x : D₁.core x = Dc.core x := hD₁_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          exact not_lt.mpr hge (hDc_EC j x y (hDc_x.symm.trans hEq)).1
        · by_contra hge
          have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
          let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
          exact Set.disjoint_left.mp ((hDc_bdyE j).mono_left hD₁_sub)
            ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ ⟨q_att, (hEq.trans ((E j).agrees_boundary q_att)).symm⟩
      have hD₁_cl : ∀ x : ClosedD2, ‖x.1‖ < R → D₁.core x ∉ ClosedAvoid := fun x hx => by
        by_cases hle : ‖x.1‖ ≤ r₀_supp
        · rw [hD₁_core x]
          exact hε_cl_spec ⟨x, hle⟩ (φ x.1)
            (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        · push Not at hle
          rw [hD₁_core x, hφ_supp x.1 hle, swarmW09B_disc_extMap_core_eq]
          exact hDc_cl x hx
      have hD₁_Z : Disjoint (Set.range D₁.core) Z_avoid := by
        rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
        rw [hD₁_core x] at hxZ
        exact hε_Z_spec x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))) hxZ
      have hD₁_self : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he1_self (e1_self.symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_self _ _ (e1_self.symm q).2.1 (e1_self.symm q).2.2
      have hD₁_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D₁.core x = (S l).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (sphereLocalCoreMap4D (S l) y)
            x.1 (sphereLocalCoord4D y) ≠ 0 := fun l x y hEq => by
        let q : {p : ClosedD2 × SphereS2 | D₁.core p.1 = (S l).core p.2} := ⟨(x, y), hEq⟩
        have h := he1_S l ((e1_S l).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_S l _ _ ((e1_S l).symm q).2
      have hD₁_E : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        let q : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = (E j).core p.2} := ⟨(x, y), hEq⟩
        have h := he1_E j ((e1_E j).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_E j _ _ ((e1_E j).symm q).2
      -- Key drop: `D₁` has strictly FEWER bad self-double points than `Dc`!
      have hD₁_out_eq : ∀ u : ClosedD2, 3 / 4 * r ≤ ‖u.1 - p₀.1.1‖ → D₁.core u = Dc.core u := fun u hu => by
        rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hu, zero_smul]
        exact swarmW09B_disc_extMap_core_eq Dc u
      have hD₁_moved_avoid_Wall : ∀ u : ClosedD2, ‖u.1 - p₀.1.1‖ ≤ r / 2 → D₁.core u ∉ W_all := fun u hu => by
        rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_one_of_le hr_pos hu, one_smul]
        exact hcv_avoid u.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      have hD₁_tr_avoid_Wdp : ∀ u : ClosedD2, r / 2 ≤ ‖u.1 - p₀.1.1‖ → ‖u.1 - p₀.1.1‖ ≤ 3 / 4 * r →
          D₁.core u ∉ W_dp := fun u h1 h2 => by
        rw [hD₁_core u]
        exact hε_tr_spec ⟨u, h1, h2⟩ (φ u.1)
          (lt_of_lt_of_le (hφ_norm u.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      -- Any `z` with `isBad D₁ z` must be an UNMOVED bad pair of `Dc` (neither coordinate near `p₀.1`),
      -- hence `isBad Dc z` AND `z ≠ p₀`!
      have hbad1_sub : {z | isBad D₁ z} ⊆ {p | isBad Dc p} \ {p₀} := by
        intro z hz
        obtain ⟨p, hpDP, hzp⟩ := hD₁_in_box z hz.1.1 hz.1.2
        have hdist_p := Metric.mem_ball.mp hzp
        have hd1 : ‖z.1.1 - p.1.1‖ < r / 4 := by
          have : dist z.1 p.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) hdist_p
          rw [Subtype.dist_eq, dist_eq_norm] at this
          linarith [hr_box2_le_box, min_le_left (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)]
        have hd2 : ‖z.2.1 - p.2.1‖ < r / 4 := by
          have : dist z.2 p.2 < r_box2 := lt_of_le_of_lt (le_max_right _ _) hdist_p
          rw [Subtype.dist_eq, dist_eq_norm] at this
          linarith [hr_box2_le_box, min_le_left (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)]
        -- First rule out `p.1 = p₀.1` or `p.2 = p₀.1`!
        have hnot_near : ∀ (a b : ClosedD2), a ≠ b → D₁.core a = D₁.core b →
            ‖a.1 - p₀.1.1‖ < r / 4 →
            ¬ ((∃ x₃ : ClosedD2, x₃ ≠ a ∧ x₃ ≠ b ∧ D₁.core a = D₁.core x₃) ∨
               (∃ (l : Fin mS) (y : SphereS2), D₁.core a = (S l).core y) ∨
               (∃ (j : Fin mE) (y : ClosedD2), D₁.core a = (E j).core y)) := by
          intro a b hab hEqab ha_near h3
          have hb_far : 3 / 4 * r ≤ ‖b.1 - p₀.1.1‖ := by
            have hsep : δ_inj ≤ ‖a.1 - b.1‖ := by
              by_contra hlt; push Not at hlt
              rw [hD₁_core a, hD₁_core b] at hEqab
              exact hinj φ hφ_cd
                (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                a b hlt hab hEqab
            have htri := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - b.1)
            rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 b.1] at htri
            linarith [hr_le_inj]
          have hDb : D₁.core b = Dc.core b := hD₁_out_eq b hb_far
          rcases h3 with ⟨x₃, hx3a, hx3b, hEq3⟩ | ⟨l, y, hEqS⟩ | ⟨j, y, hEqE⟩
          · -- `x₃` is also far from `p₀.1` (since `δ_inj ≤ ‖a - x₃‖`!), so `D₁.core x₃ = Dc.core x₃ = Dc.core b ∈ W_dp`!
            have hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖ := by
              have hsep : δ_inj ≤ ‖a.1 - x₃.1‖ := by
                by_contra hlt; push Not at hlt
                rw [hD₁_core a, hD₁_core x₃] at hEq3
                exact hinj φ hφ_cd
                  (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                  (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                  a x₃ hlt hx3a.symm hEq3
              have htri := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - x₃.1)
              rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 x₃.1] at htri
              linarith [hr_le_inj]
            have hDx3 : D₁.core x₃ = Dc.core x₃ := hD₁_out_eq x₃ hx3_far
            have hmem : D₁.core a ∈ W_dp := by
              rw [hEqab, hDb]
              exact ⟨(b, x₃), ⟨hx3b.symm, hDb.symm.trans (hEqab.symm.trans (hEq3.trans hDx3))⟩, rfl⟩
            exact hD₁_moved_avoid_Wall a (by linarith) (Or.inl hmem)
          · have hmem : D₁.core a ∈ W_S := by
              rw [hEqab, hDb]
              exact Set.mem_iUnion.mpr ⟨l, (b, y), hDb.symm.trans (hEqab.symm.trans hEqS), rfl⟩
            exact hD₁_moved_avoid_Wall a (by linarith) (Or.inr (Or.inl hmem))
          · have hmem : D₁.core a ∈ W_E := by
              rw [hEqab, hDb]
              exact Set.mem_iUnion.mpr ⟨j, (b, y), hDb.symm.trans (hEqab.symm.trans hEqE), rfl⟩
            exact hD₁_moved_avoid_Wall a (by linarith) (Or.inr (Or.inr hmem))
        have hp1_ne : p.1 ≠ p₀.1 := fun h => by
          rw [h] at hd1
          exact hnot_near z.1 z.2 hz.1.1 hz.1.2 hd1 hz.2
        have hp2_ne : p.2 ≠ p₀.1 := fun h => by
          rw [h] at hd2
          have h2' : (∃ x₃ : ClosedD2, x₃ ≠ z.2 ∧ x₃ ≠ z.1 ∧ D₁.core z.2 = D₁.core x₃) ∨
              (∃ (l : Fin mS) (y : SphereS2), D₁.core z.2 = (S l).core y) ∨
              (∃ (j : Fin mE) (y : ClosedD2), D₁.core z.2 = (E j).core y) := by
            rw [← hz.1.2]
            rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | hS | hE
            · exact Or.inl ⟨x₃, h2, h1, h3⟩
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr hE)
          exact hnot_near z.2 z.1 hz.1.1.symm hz.1.2.symm hd2 h2'
        -- Therefore BOTH `z.1` and `z.2` are OUTSIDE `closedBall p₀.1 (3/4 * r)`, so `D₁` agrees with `Dc` at `z.1, z.2`!
        have hz1_far : 3 / 4 * r ≤ ‖z.1.1 - p₀.1.1‖ := by
          have hsep := hr_le_other ⟨p.1, ⟨p, hpDP, rfl⟩, hp1_ne⟩
          have hdist : dist p₀.1 p.1 = ‖p.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          have htri := norm_add_le (p.1.1 - z.1.1) (z.1.1 - p₀.1.1)
          rw [sub_add_sub_cancel, norm_sub_rev p.1.1 z.1.1] at htri
          linarith
        have hz2_far : 3 / 4 * r ≤ ‖z.2.1 - p₀.1.1‖ := by
          have hsep := hr_le_other ⟨p.2, ⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp2_ne⟩
          have hdist : dist p₀.1 p.2 = ‖p.2.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          have htri := norm_add_le (p.2.1 - z.2.1) (z.2.1 - p₀.1.1)
          rw [sub_add_sub_cancel, norm_sub_rev p.2.1 z.2.1] at htri
          linarith
        have hDz1 : D₁.core z.1 = Dc.core z.1 := hD₁_out_eq z.1 hz1_far
        have hDz2 : D₁.core z.2 = Dc.core z.2 := hD₁_out_eq z.2 hz2_far
        have hzDP : z ∈ DP := ⟨hz.1.1, hDz1.symm.trans (hz.1.2.trans hDz2)⟩
        refine ⟨⟨hzDP, ?_⟩, fun hzp0 => by rw [hzp0, sub_self, norm_zero] at hz1_far; linarith⟩
        rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | ⟨l, y, hS⟩ | ⟨j, y, hE⟩
        · -- `x₃` cannot lie in `closedBall p₀.1 (3/4 * r)` because `D₁.core x₃ = Dc.core z.1 ∈ W_dp`!
          have hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖ := by
            by_contra hlt; push Not at hlt
            have hmem : D₁.core x₃ ∈ W_dp := ⟨z, hzDP, hDz1.symm.trans h3⟩
            by_cases hmid : ‖x₃.1 - p₀.1.1‖ ≤ r / 2
            · exact hD₁_moved_avoid_Wall x₃ hmid (Or.inl hmem)
            · push Not at hmid
              exact hD₁_tr_avoid_Wdp x₃ hmid.le hlt.le hmem
          exact Or.inl ⟨x₃, h1, h2, hDz1.symm.trans (h3.trans (hD₁_out_eq x₃ hx3_far))⟩
        · exact Or.inr (Or.inl ⟨l, y, hDz1.symm.trans hS⟩)
        · exact Or.inr (Or.inr ⟨j, y, hDz1.symm.trans hE⟩)
      have hbad1_fin : {z | isBad D₁ z}.Finite := (hbad_fin.subset Set.sdiff_subset).subset hbad1_sub
      have hcard1 : hbad1_fin.toFinset.card ≤ k := by
        have hss : hbad1_fin.toFinset ⊆ hbad_fin.toFinset.erase p₀ := fun z hz => by
          have hz1 : z ∈ {p | isBad Dc p} \ {p₀} := hbad1_sub (hbad1_fin.mem_toFinset.mp hz)
          exact Finset.mem_erase.mpr ⟨hz1.2, hbad_fin.mem_toFinset.mpr hz1.1⟩
        have hlt := (Finset.card_le_card hss).trans_lt (Finset.card_erase_lt_of_mem hp₀_mem)
        omega
      obtain ⟨D', hD'_sub, hD'_int, hD'_openB, hD'_col, hD'_dist, hD'_bij, hD'_selfC, hD'_EC,
          hD'_cl, hD'_Z, ⟨e2_self, he2_self⟩, hS2, hE2, hno3, hnoS, hnoE⟩ :=
        ih D₁ (ε_d / 2) (half_pos hε_d) hD₁_bij hD₁_selfC hD₁_EC
          (fun j => (hDc_bdyE j).mono_left hD₁_sub) hD₁_cl hD₁_Z hD₁_self hD₁_S hD₁_E hbad1_fin hcard1
      refine ⟨D', hD'_sub.trans hD₁_sub, hD'_int.trans hD₁_int, hD'_openB.trans hD₁_openB,
        fun p hp => (hD'_col p hp).trans (hD₁_col p hp),
        fun x => (dist_triangle (D'.core x) (D₁.core x) (Dc.core x)).trans_lt (by linarith [hD'_dist x, hD₁_dist x]),
        hD'_bij, hD'_selfC, hD'_EC, hD'_cl, hD'_Z,
        ⟨e1_self.trans e2_self, fun p => (he2_self (e1_self p)).trans (he1_self p)⟩,
        fun l => let ⟨e2_S, he2_S⟩ := hS2 l; ⟨(e1_S l).trans e2_S, fun p => (he2_S (e1_S l p)).trans (he1_S l p)⟩,
        fun j => let ⟨e2_E, he2_E⟩ := hE2 j; ⟨(e1_E j).trans e2_E, fun p => (he2_E (e1_E j p)).trans (he1_E j p)⟩,
        hno3, hnoS, hnoE⟩
  have hD_open : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
    ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.trans_le hR_le⟩
  have hDP0_fin := (swarmW09B_collar_stability_self orient D hD_bij hD_open htransv_self).1
  have hbad0_fin : {p | isBad D p}.Finite := hDP0_fin.subset (by exact fun p hp => hp.1)
  exact hmain hbad0_fin.toFinset.card D ε_dist hε_dist hD_bij hD_self_central hD_E_central
    hD_bdy_E hCl_avoid hdisj_Z htransv_self htransv_S htransv_E hbad0_fin le_rfl

end CollarPerturbationSubsteps


/-! ## Section 3: Locally Finite Simultaneous `CrossGeneric_v4` & Central-Supported Cap General Position -/

section LocallyFiniteCrossGeneric

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- In a second-countable topological space, any locally finite family of nonempty sets has a
countable index type! -/
theorem swarmW09B_countable_of_locallyFinite_nonempty {κ : Type*}
    {F : κ → Set M} (hlf : LocallyFinite F) (hne : ∀ k, (F k).Nonempty) :
    Countable κ := by
  classical
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis M
  let GoodB : Set (Set M) := {V ∈ B | {k : κ | (V ∩ F k).Nonempty}.Finite}
  have hGood_cnt : GoodB.Countable := hB_cnt.mono fun _ h => h.1
  have hcov : (Set.univ : Set κ) ⊆ ⋃ V ∈ GoodB, {k : κ | (V ∩ F k).Nonempty} := by
    intro k _
    obtain ⟨x, hxF⟩ := hne k
    obtain ⟨U, hU_nhds, hU_fin⟩ := hlf x
    obtain ⟨V, hVB, hxV, hVU⟩ := hB_basis.mem_nhds_iff.mp hU_nhds
    refine Set.mem_iUnion₂.mpr ⟨V, ⟨hVB, hU_fin.subset fun j hj => ?_⟩, x, hxV, hxF⟩
    rcases hj with ⟨y, hyV, hyF⟩
    exact ⟨y, hyF, hVU hyV⟩
  have huniv_cnt : (Set.univ : Set κ).Countable :=
    (hGood_cnt.biUnion fun V hV => hV.2.countable).mono hcov
  exact Set.countable_univ_iff.mp huniv_cnt

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swarmW09B_locallyFinite_finite_inter_compact {ι : Type*}
    {f : ι → Set M} (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : ι | (C ∩ f i).Nonempty}.Finite := by
  classical
  have hcov : ∀ x ∈ C, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : ι | (U ∩ f i).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
    obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hV_open, hxV, hU_fin.subset fun i hi =>
      Set.Nonempty.mono (s := V ∩ f i) (t := f i ∩ U) (fun z hz => ⟨hz.2, hVU hz.1⟩) hi⟩
  choose U hU_open hxU hU_fin using fun x : C => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hU_open x) fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
  rintro i ⟨y, hyC, hyf⟩
  obtain ⟨x, hx_s, hyUx⟩ := Set.mem_iUnion₂.mp (hs hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hx_s, y, hyUx, hyf⟩

/-- Internal induction state for locally-finite simultaneous `CrossGeneric_v4` perturbation
fixing `{R k ≤ ‖p.1‖}` verbatim. -/
private structure SwarmW09BCrossState
    (orient : SmoothOrientation4D M)
    {κ ιS : Type*} {K : κ → Set M} {K_S : Set M}
    {b : ∀ k : κ, FramedDiskBoundary M (K k)}
    (D₀ : ∀ k : κ, CInfFramedDisc (b k))
    (R : κ → ℝ) (ClosedAvoid : κ → Set M) (Z_pts : κ → Set M)
    (S : ιS → CInfFramedSphere M K_S) (ε : κ → ℝ) (enum : κ → ℕ) (n : ℕ) where
  D : ∀ k : κ, CInfFramedDisc (b k)
  sub : ∀ k, Set.range (D k).framing ⊆ Set.range (D₀ k).framing
  int_sub : ∀ k, (D k).framing '' handleInterior ⊆ (D₀ k).framing '' handleInterior
  openB_sub : ∀ k, (D k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
    (D₀ k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}
  collar_eq : ∀ k (p : StandardHandle), R k ≤ ‖(p.1 : Euc 2)‖ → (D k).framing p = (D₀ k).framing p
  dist_lt : ∀ k (x : ClosedD2), dist ((D k).core x) ((D₀ k).core x) < ε k
  bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D k).extMap (handleToEuc4 p)) ∘ (D k).extMap) (handleToEuc4 p))
  self_central : ∀ k (x y : ClosedD2), x ≠ y → (D k).core x = (D k).core y → ‖x.1‖ < R k ∧ ‖y.1‖ < R k
  cl_avoid : ∀ k (x : ClosedD2), ‖x.1‖ < R k → (D k).core x ∉ ClosedAvoid k
  Z_disj : ∀ k, enum k < n → Disjoint (Set.range (D k).core) (Z_pts k)
  S_equiv : ∀ k i, ∃ e : {p : ClosedD2 × SphereS2 | (D₀ k).core p.1 = (S i).core p.2} ≃
      {p : ClosedD2 × SphereS2 | (D k).core p.1 = (S i).core p.2},
    ∀ p, manifoldTransverseSign4D orient (discCoreMap4D (D k)) (sphereLocalCoreMap4D (S i) (e p).1.2)
        (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
      manifoldTransverseSign4D orient (discCoreMap4D (D₀ k)) (sphereLocalCoreMap4D (S i) p.1.2)
        p.1.1.1 (sphereLocalCoord4D p.1.2)
  self_tr : ∀ k, enum k < n → ∀ (x y : ClosedD2), x ≠ y → (D k).core x = (D k).core y →
    manifoldTransverseSign4D orient (discCoreMap4D (D k)) (discCoreMap4D (D k)) x.1 y.1 ≠ 0
  pair_tr : ∀ k l, enum k < n → enum l < n → k ≠ l → ∀ (x y : ClosedD2),
    (D k).core x = (D l).core y →
    manifoldTransverseSign4D orient (discCoreMap4D (D k)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  no_triple_DD : ∀ k l m (x y z : ClosedD2),
    enum k < n → enum l < n → enum m < n →
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (D k).core x = (D l).core y → (D k).core x ≠ (D m).core z
  no_triple_DS : ∀ k l i (x y : ClosedD2) (u : SphereS2),
    enum k < n → enum l < n → (k, x) ≠ (l, y) →
    (D k).core x = (D l).core y → (D k).core x ≠ (S i).core u
  init_ge : ∀ k, n ≤ enum k → D k = D₀ k

/-- **Master Locally Finite Collar-Preserving `CrossGeneric_v4` Engine**:
Given ANY locally finite family `D₀ : ∀ k : κ, CInfFramedDisc (b k)` of smooth regular framed discs
in a second-countable 4-manifold `M` (fixing collars `{R k ≤ ‖p.1‖}` verbatim for arbitrary
`0 < R k ≤ 1`), produces arbitrarily `C⁰`-small (`dist < ε k`) interior-supported perturbations
`D' : ∀ k, CInfFramedDisc (b k)` preserving framing containment, handle-interior containment, exact
outer collars `{R k ≤ ‖p.1‖}`, closed-obstacle avoidance on `{‖x‖ < R k}`, fixed-sphere transverse
sign bijections, AND achieving **FULL `CrossGeneric_v4`** across the entire locally finite family
(mutual transversality, self-transversality, finite double points, zero triple points, central
double points `‖x‖ < R k ∧ ‖y‖ < R l`, and finite point-set avoidance `Z_pts k`)! -/
theorem swarmW09B_exists_crossGeneric_v4_discFamily
    (orient : SmoothOrientation4D M)
    {κ ιS : Type*} {K : κ → Set M} {K_S : Set M}
    {b : ∀ k : κ, FramedDiskBoundary M (K k)}
    (D₀ : ∀ k : κ, CInfFramedDisc (b k))
    (R : κ → ℝ) (hR_pos : ∀ k, 0 < R k) (hR_le : ∀ k, R k ≤ 1)
    (hD_bij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D₀ k).extMap (handleToEuc4 p)) ∘ (D₀ k).extMap) (handleToEuc4 p)))
    (hD_lf : LocallyFinite (fun k => Set.range (D₀ k).framing))
    (hD_bdy_ne : ∀ k l, k ≠ l → Disjoint (Set.range (D₀ k).framing) (Set.range (b l).map))
    (hD_outer_clear : ∀ k l, k ≠ l →
      Disjoint ((D₀ k).core '' {x : ClosedD2 | R k ≤ ‖(x : Euc 2)‖}) (Set.range (D₀ l).framing))
    (hD_self_central : ∀ k (x y : ClosedD2), x ≠ y → (D₀ k).core x = (D₀ k).core y →
      ‖x.1‖ < R k ∧ ‖y.1‖ < R k)
    (ClosedAvoid : κ → Set M) (hCl_closed : ∀ k, IsClosed (ClosedAvoid k))
    (hCl_avoid : ∀ k (x : ClosedD2), ‖x.1‖ < R k → (D₀ k).core x ∉ ClosedAvoid k)
    (Z_pts : κ → Set M) (hZ_fin : ∀ k, (Z_pts k).Finite)
    (hZ_central : ∀ k (x : ClosedD2), (D₀ k).core x ∈ Z_pts k → ‖x.1‖ < R k)
    (S : ιS → CInfFramedSphere M K_S)
    (hS_lf : LocallyFinite (fun i => Set.range (S i).framing))
    (hS_bdy : ∀ k i, Disjoint (Set.range (S i).framing) (Set.range (b k).map))
    (hS_tr : ∀ k i (x : ClosedD2) (y : SphereS2), (D₀ k).core x = (S i).core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D₀ k)) (sphereLocalCoreMap4D (S i) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (ε : κ → ℝ) (hε_pos : ∀ k, 0 < ε k) :
    ∃ D' : ∀ k : κ, CInfFramedDisc (b k),
      (∀ k, Set.range (D' k).framing ⊆ Set.range (D₀ k).framing) ∧
      (∀ k, (D' k).framing '' handleInterior ⊆ (D₀ k).framing '' handleInterior) ∧
      (∀ k, (D' k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        (D₀ k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      (∀ k (p : StandardHandle), R k ≤ ‖(p.1 : Euc 2)‖ → (D' k).framing p = (D₀ k).framing p) ∧
      (∀ k (x : ClosedD2), dist ((D' k).core x) ((D₀ k).core x) < ε k) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((D' k).extMap (handleToEuc4 p)) ∘ (D' k).extMap) (handleToEuc4 p))) ∧
      (∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) → (D' k).core x = (D' l).core y →
        ‖x.1‖ < R k ∧ ‖y.1‖ < R l) ∧
      (∀ k (x : ClosedD2), ‖x.1‖ < R k → (D' k).core x ∉ ClosedAvoid k) ∧
      (∀ k, Disjoint (Set.range (D' k).core) (Z_pts k)) ∧
      (∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) →
        IsManifoldTransverseAt 4 (discCoreMap4D (D' k)) (discCoreMap4D (D' l)) x.1 y.1) ∧
      (∀ k l, {p : ClosedD2 × ClosedD2 | (k, p.1) ≠ (l, p.2) ∧
        (D' k).core p.1 = (D' l).core p.2}.Finite) ∧
      (∀ k l m (x y z : ClosedD2),
        (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
        (D' k).core x = (D' l).core y → (D' k).core x ≠ (D' m).core z) ∧
      (∀ k i, ∃ e : {p : ClosedD2 × SphereS2 | (D₀ k).core p.1 = (S i).core p.2} ≃
          {p : ClosedD2 × SphereS2 | (D' k).core p.1 = (S i).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D (D' k)) (sphereLocalCoreMap4D (S i) (e p).1.2)
            (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D (D₀ k)) (sphereLocalCoreMap4D (S i) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ k l i (x y : ClosedD2) (u : SphereS2), (k, x) ≠ (l, y) →
        (D' k).core x = (D' l).core y → (D' k).core x ≠ (S i).core u) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have hκ_cnt : Countable κ := swarmW09B_countable_of_locallyFinite_nonempty hD_lf fun k =>
    ⟨(D₀ k).core ⟨0, mem_closedBall_self zero_le_one⟩,
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat κ
  -- Helper: outer-collar central bound for ANY perturbed pair of distinct discs `k ≠ l`!
  have hPairCentral : ∀ {k l : κ} (hkne : k ≠ l)
      {Dk : CInfFramedDisc (b k)} {Dl : CInfFramedDisc (b l)},
      Set.range Dk.framing ⊆ Set.range (D₀ k).framing →
      Set.range Dl.framing ⊆ Set.range (D₀ l).framing →
      (∀ p : StandardHandle, R k ≤ ‖(p.1 : Euc 2)‖ → Dk.framing p = (D₀ k).framing p) →
      (∀ p : StandardHandle, R l ≤ ‖(p.1 : Euc 2)‖ → Dl.framing p = (D₀ l).framing p) →
      ∀ (x y : ClosedD2), Dk.core x = Dl.core y → ‖x.1‖ < R k ∧ ‖y.1‖ < R l := by
    intro k l hkne Dk Dl hsubk hsubl hcolk hcoll x y hEq
    constructor
    · by_contra hge; push Not at hge
      have hx0 : Dk.core x = (D₀ k).core x := hcolk (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      exact Set.disjoint_left.mp (hD_outer_clear k l hkne) ⟨x, hge, rfl⟩
        (hsubl ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm.trans hx0⟩)
    · by_contra hge; push Not at hge
      have hy0 : Dl.core y = (D₀ l).core y := hcoll (y, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      exact Set.disjoint_left.mp (hD_outer_clear l k hkne.symm) ⟨y, hge, rfl⟩
        (hsubk ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.trans hy0⟩)
  -- Initial state at `n = 0`:
  let st0 : SwarmW09BCrossState orient D₀ R ClosedAvoid Z_pts S ε enum 0 := {
    D := D₀
    sub := fun _ => Set.Subset.rfl
    int_sub := fun _ => Set.Subset.rfl
    openB_sub := fun _ => Set.Subset.rfl
    collar_eq := fun _ _ _ => rfl
    dist_lt := fun k x => by simpa [dist_self] using hε_pos k
    bij := hD_bij
    self_central := hD_self_central
    cl_avoid := hCl_avoid
    Z_disj := fun _ h => absurd h (Nat.not_lt_zero _)
    S_equiv := fun _ _ => ⟨Equiv.refl _, fun _ => rfl⟩
    self_tr := fun _ h => absurd h (Nat.not_lt_zero _)
    pair_tr := fun _ _ h => absurd h (Nat.not_lt_zero _)
    no_triple_DD := fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    no_triple_DS := fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    init_ge := fun _ _ => rfl }
  -- Single inductive step `n → n + 1`:
  have hstep : ∀ (n : ℕ) (st : SwarmW09BCrossState orient D₀ R ClosedAvoid Z_pts S ε enum n),
      ∃ st' : SwarmW09BCrossState orient D₀ R ClosedAvoid Z_pts S ε enum (n + 1),
        ∀ k : κ, enum k ≠ n → st'.D k = st.D k := by
    intro n st
    by_cases hex : ∃ k : κ, enum k = n
    · obtain ⟨k, hk_eq⟩ := hex
      have hDk_init : st.D k = D₀ k := st.init_ge k (le_of_eq hk_eq.symm)
      -- Neighbor sets (finite by `LocallyFinite`!):
      let NF : Set κ := {l : κ | (Set.range (D₀ k).framing ∩ Set.range (D₀ l).framing).Nonempty}
      have hNF_fin : NF.Finite :=
        swarmW09B_locallyFinite_finite_inter_compact hD_lf (isCompact_range (D₀ k).framing.continuous)
      let NE : Set κ := {l ∈ NF | enum l < n}
      have hNE_fin : NE.Finite := hNF_fin.subset (by exact fun _ h => h.1)
      let NS : Set ιS := {i : ιS | (Set.range (D₀ k).framing ∩ Set.range (S i).framing).Nonempty}
      have hNS_fin : NS.Finite :=
        swarmW09B_locallyFinite_finite_inter_compact hS_lf (isCompact_range (D₀ k).framing.continuous)
      let _ : Fintype NE := hNE_fin.fintype
      let _ : Fintype NS := hNS_fin.fintype
      let mE : ℕ := Fintype.card NE
      let mS : ℕ := Fintype.card NS
      let eE : Fin mE ≃ NE := (Fintype.equivFin NE).symm
      let eS : Fin mS ≃ NS := (Fintype.equivFin NS).symm
      have hNE_ne_k : ∀ j : Fin mE, (eE j).1 ≠ k := fun j h => by
        have := (eE j).2.2; rw [h, hk_eq] at this; exact lt_irrefl _ this
      have hS_tr_cur : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2),
          (st.D k).core x = (S (eS l).1).core y →
          manifoldTransverseSign4D orient (discCoreMap4D (st.D k))
            (sphereLocalCoreMap4D (S (eS l).1) y) x.1 (sphereLocalCoord4D y) ≠ 0 := by
        rw [hDk_init]; exact fun l x y hEq => hS_tr k (eS l).1 x y hEq
      -- Build finite forbidden point set `Z_all := Z_pts k ∪ (double points among NE and NS)`!
      have hE_self_fin : ∀ j : Fin mE,
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (st.D (eE j).1).core p.1 = (st.D (eE j).1).core p.2}.Finite :=
        fun j => (swarmW09B_collar_stability_self orient (st.D (eE j).1) (st.bij (eE j).1)
          (fun x y hne hEq => ⟨(st.self_central _ x y hne hEq).1.trans_le (hR_le _),
            (st.self_central _ x y hne hEq).2.trans_le (hR_le _)⟩)
          (st.self_tr (eE j).1 (eE j).2.2)).1
      have hE_pair_fin : ∀ (j₁ j₂ : Fin mE), (eE j₁).1 ≠ (eE j₂).1 →
          {p : ClosedD2 × ClosedD2 | (st.D (eE j₁).1).core p.1 = (st.D (eE j₂).1).core p.2}.Finite :=
        fun j₁ j₂ hne => (swarmW09B_collar_stability_disc orient (st.D (eE j₁).1) (st.bij (eE j₁).1)
          (st.D (eE j₂).1)
          (fun x y hEq =>
            have h := hPairCentral hne (st.sub _) (st.sub _) (st.collar_eq _) (st.collar_eq _) x y hEq
            ⟨h.1.trans_le (hR_le _), h.2.trans_le (hR_le _)⟩)
          (st.pair_tr (eE j₁).1 (eE j₂).1 (eE j₁).2.2 (eE j₂).2.2 hne)).1
      have hES_fin : ∀ (j : Fin mE) (l : Fin mS),
          {p : ClosedD2 × SphereS2 | (st.D (eE j).1).core p.1 = (S (eS l).1).core p.2}.Finite := by
        intro j l
        have htr : ∀ x y, (st.D (eE j).1).core x = (S (eS l).1).core y →
            manifoldTransverseSign4D orient (discCoreMap4D (st.D (eE j).1))
              (sphereLocalCoreMap4D (S (eS l).1) y) x.1 (sphereLocalCoord4D y) ≠ 0 := fun x y hEq => by
          obtain ⟨e, he⟩ := st.S_equiv (eE j).1 (eS l).1
          let q : {p : ClosedD2 × SphereS2 | (st.D (eE j).1).core p.1 = (S (eS l).1).core p.2} := ⟨(x, y), hEq⟩
          have h := he (e.symm q); rw [Equiv.apply_symm_apply] at h; rw [h]
          exact hS_tr (eE j).1 (eS l).1 _ _ (e.symm q).2
        exact (swarmW09B_collar_stability_sphere orient (st.D (eE j).1) (st.bij (eE j).1)
          (S (eS l).1) (hS_bdy (eE j).1 (eS l).1) htr).1
      let Z_EE_self : Set M := ⋃ j : Fin mE,
        (fun p : ClosedD2 × ClosedD2 => (st.D (eE j).1).core p.1) ''
          {p | p.1 ≠ p.2 ∧ (st.D (eE j).1).core p.1 = (st.D (eE j).1).core p.2}
      let Z_EE_pair : Set M := ⋃ j₁ : Fin mE, ⋃ j₂ : Fin mE,
        if (eE j₁).1 ≠ (eE j₂).1 then
          (fun p : ClosedD2 × ClosedD2 => (st.D (eE j₁).1).core p.1) ''
            {p | (st.D (eE j₁).1).core p.1 = (st.D (eE j₂).1).core p.2}
        else ∅
      let Z_ES : Set M := ⋃ j : Fin mE, ⋃ l : Fin mS,
        (fun p : ClosedD2 × SphereS2 => (st.D (eE j).1).core p.1) ''
          {p | (st.D (eE j).1).core p.1 = (S (eS l).1).core p.2}
      let Z_all : Set M := Z_pts k ∪ (Z_EE_self ∪ (Z_EE_pair ∪ Z_ES))
      have hZ_all_fin : Z_all.Finite :=
        (hZ_fin k).union ((Set.finite_iUnion fun j => (hE_self_fin j).image _).union
          ((Set.finite_iUnion fun j₁ => Set.finite_iUnion fun j₂ => by
            split_ifs with h; exact (hE_pair_fin j₁ j₂ h).image _; exact Set.finite_empty).union
            (Set.finite_iUnion fun j => Set.finite_iUnion fun l => (hES_fin j l).image _)))
      -- Helper: every `x` with `D₀ k.core x ∈ Z_all` has `‖x.1‖ < R k`!
      have hZ_all_central : ∀ (Dk : CInfFramedDisc (b k)),
          (∀ p : StandardHandle, R k ≤ ‖(p.1 : Euc 2)‖ → Dk.framing p = (D₀ k).framing p) →
          ∀ x : ClosedD2, Dk.core x ∈ Z_all → ‖x.1‖ < R k := fun Dk hcol x hxZ => by
        by_contra hge; push Not at hge
        have hx0 : Dk.core x = (D₀ k).core x := hcol (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hx0] at hxZ
        rcases hxZ with hz1 | (hz2 | (hz3 | hz4))
        · exact not_lt.mpr hge (hZ_central k x hz1)
        · obtain ⟨j, ⟨p, _, hpEq⟩⟩ := Set.mem_iUnion.mp hz2
          exact Set.disjoint_left.mp (hD_outer_clear k (eE j).1 (hNE_ne_k j).symm) ⟨x, hge, rfl⟩
            (st.sub (eE j).1 ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), hpEq⟩)
        · obtain ⟨j₁, hz3'⟩ := Set.mem_iUnion.mp hz3
          obtain ⟨j₂, hz3''⟩ := Set.mem_iUnion.mp hz3'
          split_ifs at hz3''
          · obtain ⟨p, _, hpEq⟩ := hz3''
            exact Set.disjoint_left.mp (hD_outer_clear k (eE j₁).1 (hNE_ne_k j₁).symm) ⟨x, hge, rfl⟩
              (st.sub (eE j₁).1 ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), hpEq⟩)
          · exact hz3''
        · obtain ⟨j, hz4'⟩ := Set.mem_iUnion.mp hz4
          obtain ⟨l, ⟨p, _, hpEq⟩⟩ := Set.mem_iUnion.mp hz4'
          exact Set.disjoint_left.mp (hD_outer_clear k (eE j).1 (hNE_ne_k j).symm) ⟨x, hge, rfl⟩
            (st.sub (eE j).1 ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), hpEq⟩)
      -- STEP 1: Self-transversality (`dist < ε k / 3`)!
      obtain ⟨ε1_φ, hε1_φ_pos, hε1_φ_spec⟩ :=
        swarmW09B_compact_dist_small_of_c0_small (st.D k) (show 0 < ε k / 3 by linarith [hε_pos k])
      obtain ⟨r1, hr1_pos, hr1_lt, φ1, hφ1_cd, hφ1_supp, hφ1_bd, hφ1_sm,
          hD1_selfC, hD1_selfTr, hD1_cl, h1_S⟩ :=
        swarmW09B_disc_make_self_transverse_collar orient (fun l : Fin mS => S (eS l).1)
          (fun l => hS_bdy k (eS l).1) (st.D k) (hR_pos k) (hR_le k) (st.bij k)
          (st.self_central k) (hCl_closed k) (st.cl_avoid k) hS_tr_cur hε1_φ_pos
      let D₁ := collarShearDisc (st.D k) hr1_pos hr1_lt (hR_le k) φ1 hφ1_cd hφ1_supp hφ1_bd (st.bij k)
      have hD1_sub : Set.range D₁.framing ⊆ Set.range (D₀ k).framing :=
        (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans (st.sub k)
      have hD1_int : D₁.framing '' handleInterior ⊆ (D₀ k).framing '' handleInterior :=
        (collarShearDisc_int_subset _ _ _ _ _ _ _ _ _).trans (st.int_sub k)
      have hD1_openB : D₁.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
        (collarShearDisc_openBase_subset _ _ _ _ _ _ _ _ _).trans (st.openB_sub k)
      have hD1_col : ∀ p : StandardHandle, R k ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = (D₀ k).framing p :=
        fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (st.collar_eq k p hp)
      have hD1_bij := collarShearDisc_bijective_fderiv (st.D k) hr1_pos hr1_lt (hR_le k) φ1 hφ1_cd hφ1_supp hφ1_bd (st.bij k)
      have hD1_dist : ∀ x : ClosedD2, dist (D₁.core x) ((D₀ k).core x) < ε k / 3 := fun x => by
        rw [← hDk_init, collarShearDisc_core_eq]
        exact hε1_φ_spec x (φ1 x.1) (hφ1_sm x.1).1
      have hD1_S_tr : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D₁.core x = (S (eS l).1).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (sphereLocalCoreMap4D (S (eS l).1) y)
            x.1 (sphereLocalCoord4D y) ≠ 0 := fun l x y hEq => by
        obtain ⟨e, he⟩ := h1_S l
        let q : {p : ClosedD2 × SphereS2 | D₁.core p.1 = (S (eS l).1).core p.2} := ⟨(x, y), hEq⟩
        have h := he (e.symm q); rw [Equiv.apply_symm_apply] at h; rw [h]
        exact hS_tr_cur l _ _ (e.symm q).2
      -- STEP 2: Mutual transversality to `NE` & avoidance of `Z_all` (`dist < ε k / 3`)!
      obtain ⟨ε2_φ, hε2_φ_pos, hε2_φ_spec⟩ :=
        swarmW09B_compact_dist_small_of_c0_small D₁ (show 0 < ε k / 3 by linarith [hε_pos k])
      obtain ⟨r2, hr2_pos, hr2_lt, φ2, hφ2_cd, hφ2_supp, hφ2_bd, hφ2_sm,
          hD2_selfC, hD2_EC, hD2_cl, hD2_Z, ⟨e2_self, he2_self⟩, h2_S, hD2_E_tr⟩ :=
        swarmW09B_disc_make_transverse_to_discs_and_avoid_collar orient
          (fun l : Fin mS => S (eS l).1) (fun j : Fin mE => st.D (eE j).1)
          hZ_all_fin D₁ (hR_pos k) (hR_le k) (fun l => hS_bdy k (eS l).1) hD1_bij
          hD1_selfC
          (fun j x y hEq =>
            have h := hPairCentral (hNE_ne_k j).symm hD1_sub (st.sub _) hD1_col (st.collar_eq _) x y hEq
            ⟨h.1, h.2.trans_le (hR_le _)⟩)
          (fun j => (hD_bdy_ne k (eE j).1 (hNE_ne_k j).symm).mono_left hD1_sub)
          (hZ_all_central D₁ hD1_col) (hCl_closed k) hD1_cl hD1_selfTr hD1_S_tr hε2_φ_pos
      let D₂ := collarShearDisc D₁ hr2_pos hr2_lt (hR_le k) φ2 hφ2_cd hφ2_supp hφ2_bd hD1_bij
      have hD2_sub : Set.range D₂.framing ⊆ Set.range (D₀ k).framing :=
        (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hD1_sub
      have hD2_int : D₂.framing '' handleInterior ⊆ (D₀ k).framing '' handleInterior :=
        (collarShearDisc_int_subset _ _ _ _ _ _ _ _ _).trans hD1_int
      have hD2_openB : D₂.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
        (collarShearDisc_openBase_subset _ _ _ _ _ _ _ _ _).trans hD1_openB
      have hD2_col : ∀ p : StandardHandle, R k ≤ ‖(p.1 : Euc 2)‖ → D₂.framing p = (D₀ k).framing p :=
        fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hD1_col p hp)
      have hD2_bij := collarShearDisc_bijective_fderiv D₁ hr2_pos hr2_lt (hR_le k) φ2 hφ2_cd hφ2_supp hφ2_bd hD1_bij
      have hD2_dist : ∀ x : ClosedD2, dist (D₂.core x) ((D₀ k).core x) < 2 * (ε k / 3) := fun x => by
        have h1 : dist (D₂.core x) (D₁.core x) < ε k / 3 := by
          rw [collarShearDisc_core_eq]; exact hε2_φ_spec x (φ2 x.1) (hφ2_sm x.1).1
        exact (dist_triangle (D₂.core x) (D₁.core x) ((D₀ k).core x)).trans_lt (by linarith [h1, hD1_dist x])
      have hD2_selfTr : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he2_self (e2_self.symm q); rw [Equiv.apply_symm_apply] at h; rw [h]
        exact hD1_selfTr _ _ (e2_self.symm q).2.1 (e2_self.symm q).2.2
      have hD2_S_tr : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D₂.core x = (S (eS l).1).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₂) (sphereLocalCoreMap4D (S (eS l).1) y)
            x.1 (sphereLocalCoord4D y) ≠ 0 := fun l x y hEq => by
        obtain ⟨e, he⟩ := h2_S l
        let q : {p : ClosedD2 × SphereS2 | D₂.core p.1 = (S (eS l).1).core p.2} := ⟨(x, y), hEq⟩
        have h := he (e.symm q); rw [Equiv.apply_symm_apply] at h; rw [h]
        exact hD1_S_tr l _ _ (e.symm q).2
      -- STEP 3: Triple-point elimination (`dist < ε k / 3`)!
      obtain ⟨D₃, hD3_sub, hD3_int, hD3_openB, hD3_col, hD3_dist, hD3_bij, hD3_selfC, _, hD3_cl,
          hD3_Z, ⟨e3_self, he3_self⟩, h3_S, h3_E, hno3_self, hnoS_self, hnoE_self⟩ :=
        swarmW09B_disc_eliminate_bad_self_dp_collar orient
          (fun l : Fin mS => S (eS l).1) (fun j : Fin mE => st.D (eE j).1)
          hZ_all_fin D₂ (hR_pos k) (hR_le k) (fun l => hS_bdy k (eS l).1) hD2_bij
          hD2_selfC hD2_EC (fun j => (hD_bdy_ne k (eE j).1 (hNE_ne_k j).symm).mono_left hD2_sub)
          (hCl_closed k) hD2_cl hD2_Z hD2_selfTr hD2_S_tr hD2_E_tr (show 0 < ε k / 3 by linarith [hε_pos k])
      have hD3_sub0 : Set.range D₃.framing ⊆ Set.range (D₀ k).framing := hD3_sub.trans hD2_sub
      have hD3_int0 : D₃.framing '' handleInterior ⊆ (D₀ k).framing '' handleInterior := hD3_int.trans hD2_int
      have hD3_openB0 : D₃.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := hD3_openB.trans hD2_openB
      have hD3_col0 : ∀ p : StandardHandle, R k ≤ ‖(p.1 : Euc 2)‖ → D₃.framing p = (D₀ k).framing p :=
        fun p hp => (hD3_col p hp).trans (hD2_col p hp)
      have hD3_dist0 : ∀ x : ClosedD2, dist (D₃.core x) ((D₀ k).core x) < ε k := fun x =>
        (dist_triangle (D₃.core x) (D₂.core x) ((D₀ k).core x)).trans_lt (by linarith [hD3_dist x, hD2_dist x])
      have hD3_selfTr : ∀ x y : ClosedD2, x ≠ y → D₃.core x = D₃.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he3_self (e3_self.symm q); rw [Equiv.apply_symm_apply] at h; rw [h]
        exact hD2_selfTr _ _ (e3_self.symm q).2.1 (e3_self.symm q).2.2
      -- Sphere sign bijections for ALL `i : ιS`:
      have he_S_all : ∀ i : ιS, ∃ e : {p : ClosedD2 × SphereS2 | (D₀ k).core p.1 = (S i).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D₃.core p.1 = (S i).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₃) (sphereLocalCoreMap4D (S i) (e p).1.2)
              (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D (D₀ k)) (sphereLocalCoreMap4D (S i) p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2) := fun i => by
        by_cases hi : i ∈ NS
        · let l : Fin mS := eS.symm ⟨i, hi⟩
          have hl : (eS l).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
          obtain ⟨e1, he1⟩ := h1_S l; obtain ⟨e2, he2⟩ := h2_S l; obtain ⟨e3, he3⟩ := h3_S l
          generalize hi' : (eS l).1 = i' at e1 he1 e2 he2 e3 he3 hl
          subst hl
          have h0_core : (st.D k).core = (D₀ k).core :=
            congrArg (fun d : CInfFramedDisc (b k) => d.core) hDk_init
          have h0_map : discCoreMap4D (st.D k) = discCoreMap4D (D₀ k) := congrArg discCoreMap4D hDk_init
          let e0 : {p : ClosedD2 × SphereS2 | (D₀ k).core p.1 = (S i').core p.2} ≃
              {p : ClosedD2 × SphereS2 | (st.D k).core p.1 = (S i').core p.2} :=
            { toFun := fun p => ⟨p.1, by rw [h0_core]; exact p.2⟩
              invFun := fun p => ⟨p.1, by rw [← h0_core]; exact p.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact ⟨e0.trans ((e1.trans e2).trans e3), fun p => by
            have h := (he3 (e2 (e1 (e0 p)))).trans ((he2 (e1 (e0 p))).trans (he1 (e0 p)))
            simpa [e0, h0_map] using h⟩
        · have hdisj : Disjoint (Set.range (D₀ k).framing) (Set.range (S i).framing) :=
            Set.disjoint_iff_inter_eq_empty.mpr <| Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hq1, hq2⟩ =>
              hi ⟨q, hq1, hq2⟩
          have hemp1 : {p : ClosedD2 × SphereS2 | (D₀ k).core p.1 = (S i).core p.2} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun p hp => Set.disjoint_left.mp hdisj
              ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
              ⟨(p.2, ⟨0, mem_closedBall_self zero_le_one⟩), hp.symm⟩
          have hemp2 : {p : ClosedD2 × SphereS2 | D₃.core p.1 = (S i).core p.2} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun p hp => Set.disjoint_left.mp hdisj
              (hD3_sub0 ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
              ⟨(p.2, ⟨0, mem_closedBall_self zero_le_one⟩), hp.symm⟩
          refine ⟨{ toFun := fun p => False.elim (by rw [hemp1] at p; exact p.2)
                    invFun := fun p => False.elim (by rw [hemp2] at p; exact p.2)
                    left_inv := fun p => False.elim (by rw [hemp1] at p; exact p.2)
                    right_inv := fun p => False.elim (by rw [hemp2] at p; exact p.2) },
            fun p => False.elim (by rw [hemp1] at p; exact p.2)⟩
      -- Mutual transversality of `D₃` against every `st.D l` with `enum l < n`:
      have hD3_pairTr : ∀ (l : κ), enum l < n → ∀ x y : ClosedD2, D₃.core x = (st.D l).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (st.D l)) x.1 y.1 ≠ 0 := by
        intro l hl_lt x y hEq
        have hlNF : l ∈ NF := ⟨D₃.core x,
          hD3_sub0 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
          st.sub l ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩⟩
        let j : Fin mE := eE.symm ⟨l, hlNF, hl_lt⟩
        have hj : (eE j).1 = l := congrArg Subtype.val (eE.apply_symm_apply ⟨l, hlNF, hl_lt⟩)
        obtain ⟨e3, he3⟩ := h3_E j
        have htr2 := hD2_E_tr j
        generalize hl' : (eE j).1 = l' at e3 he3 htr2 hj
        subst hj
        let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (st.D l').core p.2} := ⟨(x, y), hEq⟩
        have h := he3 (e3.symm q); rw [Equiv.apply_symm_apply] at h; rw [h]; exact htr2 _ _ (e3.symm q).2
      -- Updated family `D'`:
      let D' : ∀ j : κ, CInfFramedDisc (b j) := fun j => if h : j = k then h ▸ D₃ else st.D j
      have hD'_k : D' k = D₃ := by simp [D']
      have hD'_ne : ∀ {j : κ}, j ≠ k → D' j = st.D j := fun {j} h => by simp [D', h]
      -- Triple-freeness involving `k`:
      have hno3_with_k : ∀ (a b' : κ) (x y z : ClosedD2),
          enum a < n + 1 → enum b' < n + 1 →
          (k, x) ≠ (a, y) → (k, x) ≠ (b', z) → (a, y) ≠ (b', z) →
          (D' k).core x = (D' a).core y → (D' k).core x ≠ (D' b').core z := by
        intro a b' x y z ha_lt hb_lt hka hkb hab hE1 hE2
        rw [hD'_k] at hE1 hE2
        by_cases ha : a = k
        · rw [ha, hD'_k] at hE1; rw [ha] at hka hab
          have hxy : x ≠ y := fun h => hka (by rw [h])
          by_cases hb : b' = k
          · rw [hb, hD'_k] at hE2; rw [hb] at hkb hab
            exact hno3_self x y z hxy (fun h => hkb (by rw [h])) (fun h => hab (by rw [h])) hE1 hE2
          · rw [hD'_ne hb] at hE2
            have hb_lt' : enum b' < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hb_lt)
              (fun h => hb (henum_inj (h.trans hk_eq.symm)))
            have hbNF : b' ∈ NF := ⟨D₃.core x, hD3_sub0 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
              st.sub b' ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), hE2.symm⟩⟩
            let j : Fin mE := eE.symm ⟨b', hbNF, hb_lt'⟩
            have hj : (eE j).1 = b' := congrArg Subtype.val (eE.apply_symm_apply ⟨b', hbNF, hb_lt'⟩)
            exact hnoE_self j x y z hxy hE1 (by rw [hj]; exact hE2)
        · rw [hD'_ne ha] at hE1
          have ha_lt' : enum a < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha_lt)
            (fun h => ha (henum_inj (h.trans hk_eq.symm)))
          have haNF : a ∈ NF := ⟨D₃.core x, hD3_sub0 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
            st.sub a ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hE1.symm⟩⟩
          let ja : Fin mE := eE.symm ⟨a, haNF, ha_lt'⟩
          have hja : (eE ja).1 = a := congrArg Subtype.val (eE.apply_symm_apply ⟨a, haNF, ha_lt'⟩)
          by_cases hb : b' = k
          · rw [hb, hD'_k] at hE2; rw [hb] at hkb hab
            have hxz : x ≠ z := fun h => hkb (by rw [h])
            exact hnoE_self ja x z y hxz hE2 (by rw [hja]; exact hE1)
          · rw [hD'_ne hb] at hE2
            have hb_lt' : enum b' < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hb_lt)
              (fun h => hb (henum_inj (h.trans hk_eq.symm)))
            have hbNF : b' ∈ NF := ⟨D₃.core x, hD3_sub0 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
              st.sub b' ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), hE2.symm⟩⟩
            let jb : Fin mE := eE.symm ⟨b', hbNF, hb_lt'⟩
            have hjb : (eE jb).1 = b' := congrArg Subtype.val (eE.apply_symm_apply ⟨b', hbNF, hb_lt'⟩)
            have hmemZ : D₃.core x ∈ Z_all := by
              right
              by_cases hab' : a = b'
              · left
                have hyz : y ≠ z := fun h => hab (by rw [hab', h])
                rw [hab'] at hE1 hja
                exact Set.mem_iUnion.mpr ⟨ja, by rw [hja]; exact ⟨(y, z), ⟨hyz, hE1.symm.trans hE2⟩, hE1.symm⟩⟩
              · right; left
                refine Set.mem_iUnion.mpr ⟨ja, Set.mem_iUnion.mpr ⟨jb, ?_⟩⟩
                split_ifs with hne_jb
                · rw [hja, hjb]; exact ⟨(y, z), hE1.symm.trans hE2, hE1.symm⟩
                · exact False.elim (hne_jb (by rw [hja, hjb]; exact hab'))
            exact Set.disjoint_left.mp hD3_Z ⟨x, rfl⟩ hmemZ
      have hnoDS_with_k : ∀ (a : κ) (i : ιS) (x y : ClosedD2) (u : SphereS2),
          enum a < n + 1 → (k, x) ≠ (a, y) →
          (D' k).core x = (D' a).core y → (D' k).core x ≠ (S i).core u := by
        intro a i x y u ha_lt hka hE1 hE2
        rw [hD'_k] at hE1 hE2
        have hiNS : i ∈ NS := ⟨D₃.core x, hD3_sub0 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hE2.symm⟩⟩
        let li : Fin mS := eS.symm ⟨i, hiNS⟩
        have hli : (eS li).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hiNS⟩)
        by_cases ha : a = k
        · rw [ha, hD'_k] at hE1; rw [ha] at hka
          exact hnoS_self li x y u (fun h => hka (by rw [h])) hE1 (by rw [hli]; exact hE2)
        · rw [hD'_ne ha] at hE1
          have ha_lt' : enum a < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha_lt)
            (fun h => ha (henum_inj (h.trans hk_eq.symm)))
          have haNF : a ∈ NF := ⟨D₃.core x, hD3_sub0 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
            st.sub a ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hE1.symm⟩⟩
          let ja : Fin mE := eE.symm ⟨a, haNF, ha_lt'⟩
          have hja : (eE ja).1 = a := congrArg Subtype.val (eE.apply_symm_apply ⟨a, haNF, ha_lt'⟩)
          have hmemZ : D₃.core x ∈ Z_all :=
            Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨ja, Set.mem_iUnion.mpr ⟨li, by
              rw [hja, hli]; exact ⟨(y, u), hE1.symm.trans hE2, hE1.symm⟩⟩⟩)))
          exact Set.disjoint_left.mp hD3_Z ⟨x, rfl⟩ hmemZ
      refine ⟨{
        D := D'
        sub := fun j => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_sub0; rw [hD'_ne h]; exact st.sub j
        int_sub := fun j => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_int0; rw [hD'_ne h]; exact st.int_sub j
        openB_sub := fun j => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_openB0; rw [hD'_ne h]; exact st.openB_sub j
        collar_eq := fun j p hp => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_col0 p hp; rw [hD'_ne h]; exact st.collar_eq j p hp
        dist_lt := fun j x => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_dist0 x; rw [hD'_ne h]; exact st.dist_lt j x
        bij := fun j => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_bij; rw [hD'_ne h]; exact st.bij j
        self_central := fun j => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_selfC; rw [hD'_ne h]; exact st.self_central j
        cl_avoid := fun j => by by_cases h : j = k; subst h; rw [hD'_k]; exact hD3_cl; rw [hD'_ne h]; exact st.cl_avoid j
        Z_disj := fun j hj => by
          by_cases h : j = k
          · subst h; rw [hD'_k]; exact hD3_Z.mono_right Set.subset_union_left
          · rw [hD'_ne h]
            exact st.Z_disj j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun he => h (henum_inj (he.trans hk_eq.symm))))
        S_equiv := fun j i => by by_cases h : j = k; subst h; rw [hD'_k]; exact he_S_all i; rw [hD'_ne h]; exact st.S_equiv j i
        self_tr := fun j hj => by
          by_cases h : j = k
          · subst h; rw [hD'_k]; exact hD3_selfTr
          · rw [hD'_ne h]
            exact st.self_tr j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun he => h (henum_inj (he.trans hk_eq.symm))))
        pair_tr := fun a b' ha hb hab x y hEq => by
          by_cases hak : a = k
          · subst hak; rw [hD'_k, hD'_ne hab.symm] at hEq ⊢
            have hb' : enum b' < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hab.symm (henum_inj (h.trans hk_eq.symm)))
            exact hD3_pairTr b' hb' x y hEq
          · by_cases hbk : b' = k
            · subst hbk; rw [hD'_ne hak, hD'_k] at hEq ⊢
              have ha' : enum a < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hak (henum_inj (h.trans hk_eq.symm)))
              have hEq_map : discCoreMap4D D₃ y.1 = discCoreMap4D (st.D a) x.1 := by
                rw [discCoreMap4D, discCoreMap4D, swarmW09B_disc_extMap_core_eq, swarmW09B_disc_extMap_core_eq]
                exact hEq.symm
              rw [manifoldTransverseSign4D_swap orient hEq_map]
              exact hD3_pairTr a ha' y x hEq.symm
            · rw [hD'_ne hak, hD'_ne hbk] at hEq ⊢
              exact st.pair_tr a b'
                (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hak (henum_inj (h.trans hk_eq.symm))))
                (lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hbk (henum_inj (h.trans hk_eq.symm))))
                hab x y hEq
        no_triple_DD := fun a b' c' x y z ha hb hc h12 h13 h23 hE1 hE2 => by
          by_cases hak : a = k
          · subst hak; exact hno3_with_k b' c' x y z hb hc h12 h13 h23 hE1 hE2
          · by_cases hbk : b' = k
            · subst hbk; exact hno3_with_k a c' y x z ha hc h12.symm h23 h13 hE1.symm (hE1.symm.trans hE2)
            · by_cases hck : c' = k
              · subst hck; exact hno3_with_k a b' z x y ha hb h13.symm h23.symm h12 hE2.symm (hE2.symm.trans hE1)
              · rw [hD'_ne hak, hD'_ne hbk] at hE1
                rw [hD'_ne hak, hD'_ne hck] at hE2
                exact st.no_triple_DD a b' c' x y z
                  (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hak (henum_inj (h.trans hk_eq.symm))))
                  (lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hbk (henum_inj (h.trans hk_eq.symm))))
                  (lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hck (henum_inj (h.trans hk_eq.symm))))
                  h12 h13 h23 hE1 hE2
        no_triple_DS := fun a b' i x y u ha hb h12 hE1 hE2 => by
          by_cases hak : a = k
          · subst hak; exact hnoDS_with_k b' i x y u hb h12 hE1 hE2
          · by_cases hbk : b' = k
            · subst hbk; exact hnoDS_with_k a i y x u ha h12.symm hE1.symm (hE1.symm.trans hE2)
            · rw [hD'_ne hak, hD'_ne hbk] at hE1
              rw [hD'_ne hak] at hE2
              exact st.no_triple_DS a b' i x y u
                (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hak (henum_inj (h.trans hk_eq.symm))))
                (lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hbk (henum_inj (h.trans hk_eq.symm))))
                h12 hE1 hE2
        init_ge := fun j hj => by
          have hne : j ≠ k := fun h => by rw [h, hk_eq] at hj; omega
          rw [hD'_ne hne]; exact st.init_ge j (Nat.le_of_succ_le hj) },
        fun j hj => hD'_ne fun h => hj (h ▸ hk_eq)⟩
    · refine ⟨{
        D := st.D
        sub := st.sub
        int_sub := st.int_sub
        openB_sub := st.openB_sub
        collar_eq := st.collar_eq
        dist_lt := st.dist_lt
        bij := st.bij
        self_central := st.self_central
        cl_avoid := st.cl_avoid
        Z_disj := fun j hj => st.Z_disj j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hex ⟨j, h⟩))
        S_equiv := st.S_equiv
        self_tr := fun j hj => st.self_tr j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hex ⟨j, h⟩))
        pair_tr := fun a b' ha hb => st.pair_tr a b'
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hex ⟨a, h⟩))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hex ⟨b', h⟩))
        no_triple_DD := fun a b' c' x y z ha hb hc => st.no_triple_DD a b' c' x y z
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hex ⟨a, h⟩))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hex ⟨b', h⟩))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hex ⟨c', h⟩))
        no_triple_DS := fun a b' i x y u ha hb => st.no_triple_DS a b' i x y u
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hex ⟨a, h⟩))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hex ⟨b', h⟩))
        init_ge := fun j hj => st.init_ge j (Nat.le_of_succ_le hj) },
        fun _ _ => rfl⟩
  -- Build the sequence `seq : ∀ n, SwarmW09BCrossState ... n` via `Nat.rec`:
  let recStep (n : ℕ) (st : SwarmW09BCrossState orient D₀ R ClosedAvoid Z_pts S ε enum n) :
      {st' : SwarmW09BCrossState orient D₀ R ClosedAvoid Z_pts S ε enum (n + 1) //
        ∀ k : κ, enum k ≠ n → st'.D k = st.D k} :=
    ⟨Classical.choose (hstep n st), Classical.choose_spec (hstep n st)⟩
  let seq : ∀ n : ℕ, SwarmW09BCrossState orient D₀ R ClosedAvoid Z_pts S ε enum n :=
    Nat.rec st0 fun n st => (recStep n st).1
  have hseq_stab : ∀ (n m : ℕ) (k : κ), enum k < n → n ≤ m → (seq m).D k = (seq n).D k := by
    intro n m k hk hnm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hnm)) with rfl | hlt
      · rfl
      · have hne : enum k ≠ m := by omega
        exact ((recStep m (seq m)).2 k hne).trans (ih (Nat.le_of_lt_succ hlt))
  -- Stabilized final family: `D_fin k := (seq (enum k + 1)).D k`!
  let D_fin : ∀ k : κ, CInfFramedDisc (b k) := fun k => (seq (enum k + 1)).D k
  have hD_fin_eq : ∀ {N : ℕ} {k : κ}, enum k < N → D_fin k = (seq N).D k := fun {N} {k} hk =>
    (hseq_stab (enum k + 1) N k (Nat.lt_succ_self _) hk).symm
  have hD_fin_sub : ∀ k, Set.range (D_fin k).framing ⊆ Set.range (D₀ k).framing :=
    fun k => (seq (enum k + 1)).sub k
  have hD_fin_col : ∀ k p, R k ≤ ‖(p.1 : Euc 2)‖ → (D_fin k).framing p = (D₀ k).framing p :=
    fun k p hp => (seq (enum k + 1)).collar_eq k p hp
  have hD_fin_bij : ∀ k p, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D_fin k).extMap (handleToEuc4 p)) ∘ (D_fin k).extMap) (handleToEuc4 p)) :=
    fun k => (seq (enum k + 1)).bij k
  have hD_fin_central : ∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) → (D_fin k).core x = (D_fin l).core y →
      ‖x.1‖ < R k ∧ ‖y.1‖ < R l := by
    intro k l x y hne hEq
    by_cases hkl : k = l
    · subst hkl
      exact (seq (enum k + 1)).self_central k x y (fun h => hne (by rw [h])) hEq
    · exact hPairCentral hkl (hD_fin_sub k) (hD_fin_sub l) (hD_fin_col k) (hD_fin_col l) x y hEq
  have hD_fin_sign : ∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) → (D_fin k).core x = (D_fin l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D_fin k)) (discCoreMap4D (D_fin l)) x.1 y.1 ≠ 0 := by
    intro k l x y hne hEq
    let N := max (enum k) (enum l) + 1
    have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hlN : enum l < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hD_fin_eq hkN, hD_fin_eq hlN] at hEq ⊢
    by_cases hkl : k = l
    · subst hkl
      exact (seq N).self_tr k hkN x y (fun h => hne (by rw [h])) hEq
    · exact (seq N).pair_tr k l hkN hlN hkl x y hEq
  refine ⟨D_fin, hD_fin_sub, fun k => (seq (enum k + 1)).int_sub k,
    fun k => (seq (enum k + 1)).openB_sub k, hD_fin_col,
    fun k => (seq (enum k + 1)).dist_lt k, hD_fin_bij, hD_fin_central,
    fun k => (seq (enum k + 1)).cl_avoid k,
    fun k => (seq (enum k + 1)).Z_disj k (Nat.lt_succ_self _), ?_, ?_, ?_,
    fun k i => (seq (enum k + 1)).S_equiv k i, ?_⟩
  · -- Full `IsManifoldTransverseAt 4` (both self and mutual!)
    intro k l x y hne hEq
    have hEq_core : (D_fin k).core x = (D_fin l).core y := by
      rw [← swarmW09B_disc_extMap_core_eq, ← swarmW09B_disc_extMap_core_eq]; exact hEq
    exact ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp
      (hD_fin_sign k l x y hne hEq_core)) hEq
  · -- Finite double points for every `(k, l)`
    intro k l
    by_cases hkl : k = l
    · subst hkl
      have hfin := (swarmW09B_collar_stability_self orient (D_fin k) (hD_fin_bij k)
        (fun x y hne hEq =>
          have h := hD_fin_central k k x y (fun hc => hne (congrArg Prod.snd hc)) hEq
          ⟨h.1.trans_le (hR_le k), h.2.trans_le (hR_le k)⟩)
        (fun x y hne hEq => hD_fin_sign k k x y (fun hc => hne (congrArg Prod.snd hc)) hEq)).1
      exact hfin.subset fun p hp => ⟨fun h => hp.1 (by rw [h]), hp.2⟩
    · have hfin := (swarmW09B_collar_stability_disc orient (D_fin k) (hD_fin_bij k) (D_fin l)
        (fun x y hEq =>
          have h := hD_fin_central k l x y (fun hc => hkl (congrArg Prod.fst hc)) hEq
          ⟨h.1.trans_le (hR_le k), h.2.trans_le (hR_le l)⟩)
        (fun x y hEq => hD_fin_sign k l x y (fun hc => hkl (congrArg Prod.fst hc)) hEq)).1
      exact hfin.subset fun p hp => hp.2
  · -- Zero triple points across the entire locally finite family!
    intro k l m x y z h12 h13 h23 hE1 hE2
    let N := max (max (enum k) (enum l)) (enum m) + 1
    have hkN : enum k < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
    have hlN : enum l < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
    have hmN : enum m < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hD_fin_eq hkN, hD_fin_eq hlN] at hE1
    rw [hD_fin_eq hkN, hD_fin_eq hmN] at hE2
    exact (seq N).no_triple_DD k l m x y z hkN hlN hmN h12 h13 h23 hE1 hE2
  · -- Zero triple points involving two disc branches and a fixed sphere `S i`!
    intro k l i x y u h12 hE1 hE2
    let N := max (enum k) (enum l) + 1
    have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hlN : enum l < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hD_fin_eq hkN, hD_fin_eq hlN] at hE1
    rw [hD_fin_eq hkN] at hE2
    exact (seq N).no_triple_DS k l i x y u hkN hlN h12 hE1 hE2

/-- **Engine 1A — Simultaneous `CrossGeneric_v4` for `Stage3CleanDualOutput` Whitney Discs**:
Given ANY `S : Stage3CleanDualOutput P δ_3` equipped with its outer collar and protected band
(`bandStart k ∈ (0, 1/2)`), produces arbitrarily small interior-supported perturbations inside
`{‖u‖ < bandStart k}` upgrading `S` to a new `Stage3CleanDualOutput P δ_3` `S'` with:
- IDENTICAL `F'`, `G'`, `κ`, `whitneyPair`, `b_W`, `outerCollar`, `movingDisc`, `movingPatch`,
- EXACT outer-band framing agreement `(S'.whitney k).framing p = (S.whitney k).framing p` for all
  `bandStart k ≤ ‖p.1‖` (hence `inner_match`, `band_own_clear`, `band_foreign_clear`, and
  `band_regular_injective` preserved verbatim!),
- `central_core_clear`, `foreign_core_clear`, cleanliness (`stage3WhitneyObstacle` avoidance),
  control bounds `δ_3`, local finiteness, AND `BadCentral` (`‖x‖ < bandStart k < 1/2`) preserved,
- **FULL `CrossGeneric_v4`**: literal `whitney_transverse` + `whitney_no_triple` + finite double
  points across the entire locally finite Whitney family, PLUS avoidance of any finite obstacle
  point sets `Z_pts k` (such as dual-sphere double points `Z_GG`)! -/
theorem swarmW09B_exists_crossGeneric_v4_whitneyFamily
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (bandStart : S.κ → ℝ)
    (hband_pos : ∀ k, 0 < bandStart k)
    (hband_lt_half : ∀ k, bandStart k < 1 / 2)
    (hcentral_core_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
      (S.whitney k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (hforeign_core_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (S.whitney k).core) (Set.range (S.outerCollar l).collarMap))
    (hband_regular_inj : ∀ k (p q : StandardHandle),
      ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
      ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
      (S.whitney k).framing p = (S.whitney k).framing q → p = q)
    (hband_own_clear : ∀ k (p : StandardHandle),
      bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      (S.whitney k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (hband_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
      bandStart k ≤ ‖(p.1 : Euc 2)‖ →
      (S.whitney k).framing p ∉ Set.range (S.outerCollar l).collarMap)
    (hW_bdy_ne : ∀ k l, k ≠ l →
      Disjoint (Set.range (S.whitney k).framing) (Set.range (S.b_W l).map))
    (hW_outer_clear : ∀ k l, k ≠ l →
      Disjoint ((S.whitney k).core '' {x : ClosedD2 | bandStart k ≤ ‖(x : Euc 2)‖})
        (Set.range (S.whitney l).framing))
    (hW_self_band : ∀ k (x y : ClosedD2), x ≠ y → (S.whitney k).core x = (S.whitney k).core y →
      ‖x.1‖ < bandStart k ∧ ‖y.1‖ < bandStart k)
    (Z_pts : S.κ → Set M) (hZ_fin : ∀ k, (Z_pts k).Finite)
    (hZ_central : ∀ k (x : ClosedD2), (S.whitney k).core x ∈ Z_pts k → ‖x.1‖ < bandStart k)
    (ε : S.κ → ℝ) (hε_pos : ∀ k, 0 < ε k) :
    ∃ W' : ∀ k : S.κ, CInfFramedDisc (S.b_W k),
      (∀ k, Set.range (W' k).framing ⊆ Set.range (S.whitney k).framing) ∧
      (∀ k (p : StandardHandle), bandStart k ≤ ‖(p.1 : Euc 2)‖ →
        (W' k).framing p = (S.whitney k).framing p) ∧
      (∀ k (x : ClosedD2), dist ((W' k).core x) ((S.whitney k).core x) < ε k) ∧
      (∀ k, HasControlDiameter r δ_3 (Set.range (W' k).framing)) ∧
      LocallyFinite (fun k => Set.range (W' k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))) ∧
      (∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
        (W' k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (W' k).core) (Set.range (S.outerCollar l).collarMap)) ∧
      (∀ k (p q : StandardHandle),
        ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
        ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
        ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
        (W' k).framing p = (W' k).framing q → p = q) ∧
      (∀ k (p : StandardHandle), bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        (W' k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → ∀ p : StandardHandle, bandStart k ≤ ‖(p.1 : Euc 2)‖ →
        (W' k).framing p ∉ Set.range (S.outerCollar l).collarMap) ∧
      (∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) → (W' k).core x = (W' l).core y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ k, Disjoint (Set.range (W' k).core) (Z_pts k)) ∧
      (∀ (k l : S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
        IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1) ∧
      (∀ k l, {p : ClosedD2 × ClosedD2 | (k, p.1) ≠ (l, p.2) ∧
        (W' k).core p.1 = (W' l).core p.2}.Finite) ∧
      (∀ (k l m : S.κ) (x y z : ClosedD2),
        (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
        (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Include BOTH own `outerCollarClosedHalf`, foreign `outerCollar l`, AND own band framing `{bandStart k ≤ ‖q.1‖}`
  -- in `ClosedAvoid k`!
  let BandSet (k : S.κ) : Set M :=
    (S.whitney k).framing '' {q : StandardHandle | bandStart k ≤ ‖(q.1 : Euc 2)‖}
  have hBand_cl : ∀ k, IsClosed (BandSet k) := fun k =>
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (S.whitney k).framing.continuous).isClosed
  let ForeignCol (k : S.κ) : Set M := ⋃ l ∈ {l : S.κ | l ≠ k}, Set.range (S.outerCollar l).collarMap
  have hForeignCol_cl : ∀ k, IsClosed (ForeignCol k) := fun k => by
    have hlf : LocallyFinite fun l : {l : S.κ // l ≠ k} => Set.range (S.outerCollar l.1).collarMap :=
      S.outerCollar_lf.comp_injective Subtype.val_injective
    have hEq : ForeignCol k = ⋃ l : {l : S.κ // l ≠ k}, Set.range (S.outerCollar l.1).collarMap := by
      ext y; simp [ForeignCol]
    rw [hEq]
    have hcpt : ∀ l : S.κ, IsClosed (Set.range (S.outerCollar l).collarMap) := fun l => by
      have hdom : IsCompact {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
      have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hdom
      exact (isCompact_range (S.outerCollar l).isEmbedding.continuous).isClosed
    exact hlf.isClosed_iUnion fun l => hcpt l.1
  let ClosedAvoid (k : S.κ) : Set M :=
    ((S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪ ForeignCol k ∪ BandSet k
  have hCl_closed : ∀ k, IsClosed (ClosedAvoid k) := fun k =>
    (((isCompact_outerCollarClosedHalf.image (S.outerCollar k).isEmbedding.continuous).isClosed).union
      (hForeignCol_cl k)).union (hBand_cl k)
  have hCl_avoid : ∀ k (x : ClosedD2), ‖x.1‖ < bandStart k → (S.whitney k).core x ∉ ClosedAvoid k := by
    intro k x hx hmem
    rcases hmem with (hOwn | hFor) | hBand
    · exact hcentral_core_clear k x (hx.trans ((hband_lt_half k).trans (by norm_num))) hOwn
    · obtain ⟨l, hlk, hmeml⟩ := Set.mem_iUnion₂.mp hFor
      exact Set.disjoint_left.mp (hforeign_core_clear k l (Ne.symm hlk)) ⟨x, rfl⟩ hmeml
    · obtain ⟨q, hq_ge, hqEq⟩ := hBand
      have hq_ge' : bandStart k ≤ ‖(q.1 : Euc 2)‖ := hq_ge
      have hqx : q.1 ≠ x := fun h => by rw [h] at hq_ge'; linarith
      by_cases hq2 : (q.2 : Euc 2) = 0
      · have hcore : (S.whitney k).core q.1 = (S.whitney k).core x := by
          have : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq2)
          rw [this] at hqEq; exact hqEq
        linarith [(hW_self_band k q.1 x hqx hcore).1]
      · have hpeq := hband_regular_inj k q (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hq_ge) (Or.inl rfl) (Or.inl hq2) hqEq
        exact hqx (congrArg Prod.fst hpeq)
  obtain ⟨W', hsub, _, _, hcol, hdist, hbij, hcent, hcl, hZ, htr, hfin, hno3, _, _⟩ :=
    swarmW09B_exists_crossGeneric_v4_discFamily P.orient S.whitney bandStart hband_pos
      (fun k => (hband_lt_half k).le.trans (by norm_num))
      S.whitney_bij_fderiv S.whitney_lf hW_bdy_ne hW_outer_clear hW_self_band
      ClosedAvoid hCl_closed hCl_avoid Z_pts hZ_fin hZ_central
      (S := (Empty.elim : Empty → CInfFramedSphere M K)) (locallyFinite_of_finite _)
      (fun _ i => i.elim) (fun _ i => i.elim) ε hε_pos
  refine ⟨W', hsub, hcol, hdist,
    fun k => (S.whitney_small k).mono (hsub k), S.whitney_lf.subset hsub, hbij, ?_, ?_, ?_,
    fun k p hp1 hp2 => by rw [hcol k p hp1]; exact hband_own_clear k p hp1 hp2,
    fun k l hkl p hp => by rw [hcol k p hp]; exact hband_foreign_clear k l hkl p hp,
    fun k l x y hne hEq =>
      ⟨(hcent k l x y hne hEq).1.trans (hband_lt_half k), (hcent k l x y hne hEq).2.trans (hband_lt_half l)⟩,
    hZ, htr, hfin, hno3⟩
  · -- `central_core_clear`
    intro k x hx
    by_cases hlt : ‖x.1‖ < bandStart k
    · exact fun hm => hcl k x hlt (Or.inl (Or.inl hm))
    · push Not at hlt
      have hEq : (W' k).core x = (S.whitney k).core x := hcol k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hlt
      rw [hEq]; exact hcentral_core_clear k x hx
  · -- `foreign_core_clear`
    intro k l hkl
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hcol_l
    by_cases hlt : ‖x.1‖ < bandStart k
    · exact hcl k x hlt (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hkl.symm, hcol_l⟩)))
    · push Not at hlt
      have hEq : (W' k).core x = (S.whitney k).core x := hcol k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hlt
      rw [hEq] at hcol_l
      exact Set.disjoint_left.mp (hforeign_core_clear k l hkl) ⟨x, rfl⟩ hcol_l
  · -- `band_regular_injective`
    intro k p q hp hq hnz hEq
    by_cases hpB : bandStart k ≤ ‖(p.1 : Euc 2)‖
    · rw [hcol k p hpB] at hEq
      by_cases hqB : bandStart k ≤ ‖(q.1 : Euc 2)‖
      · rw [hcol k q hqB] at hEq
        exact hband_regular_inj k p q hp hq hnz hEq
      · push Not at hqB
        have hq0 : (q.2 : Euc 2) = 0 := hq.resolve_right (not_le.mpr hqB)
        have hq_core : (W' k).core q.1 = (S.whitney k).framing p := by
          have : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq0)
          rw [this] at hEq; exact hEq.symm
        exact False.elim (hcl k q.1 hqB (Or.inr ⟨p, hpB, hq_core.symm⟩))
    · push Not at hpB
      have hp0 : (p.2 : Euc 2) = 0 := hp.resolve_right (not_le.mpr hpB)
      have hqB : bandStart k ≤ ‖(q.1 : Euc 2)‖ := by
        rcases hnz with h1 | h2
        · exact False.elim (h1 hp0)
        · exact hq.resolve_left h2
      rw [hcol k q hqB] at hEq
      have hp_core : (W' k).core p.1 = (S.whitney k).framing q := by
        have : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
        rw [this] at hEq; exact hEq
      exact False.elim (hcl k p.1 hpB (Or.inr ⟨q, hqB, hp_core.symm⟩))

/-- **Engine 1B — Companion Central-Supported Cap General Position (`‖u‖ < 1 / 2`)**:
Given ANY locally finite family of meridian-tubed `SmoothCap4D` pairs `(capA k, capB k)` whose
outer collars `{1 / 2 ≤ ‖u‖}` are already embedded and mutually disjoint from all other cap
framings (Method (a) central pipe chains!), produces arbitrarily small `C^∞` interior-supported
perturbations `(capA' k, capB' k)` strictly inside `{‖u‖ < 1 / 2}` such that:
- Method (a) **`capB_matches_model_collar` is PRESERVED VERBATIM** (in fact BOTH `capA'` and `capB'`
  agree identically with `capA` and `capB` on `{1 / 2 ≤ ‖p.1‖}`!),
- `SmoothCap4D` (`bij_fderiv`, `open_disj_bdy`), `Set.range .framing` inclusion (hence all
  Whitney, outer-collar, foreign-body, and puncture clearances, control diameter, and local
  finiteness), `cap_int_disj_core`, and `cap_inter_central` (`‖x‖ < 1/2 ∧ ‖y‖ < 1/2`) are ALL
  preserved verbatim,
- **Full `cap_transverse`** (mutual AND self transversality), **finite double points**, AND
  **zero triple points** hold across the ENTIRE locally finite family! -/
theorem swarmW09B_exists_tripleFree_transverse_capFamily_central
    (orient : SmoothOrientation4D M)
    {κ : Type*} {Obs : Set M}
    {bA bB : κ → FramedDiskBoundary M Obs}
    (capA : ∀ k : κ, SmoothCap4D (bA k))
    (capB : ∀ k : κ, SmoothCap4D (bB k))
    (coreSurface : κ → Set M) (hCore_closed : ∀ k, IsClosed (coreSurface k))
    (hCapA_int_core : ∀ k, Disjoint ((capA k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) (coreSurface k))
    (hCapB_int_core : ∀ k, Disjoint ((capB k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) (coreSurface k))
    (hCap_lf : LocallyFinite fun k => Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)
    (hCap_bdy_ne : ∀ k l (b₁ b₂ : Bool), (k, b₁) ≠ (l, b₂) →
      Disjoint (Set.range (if b₁ then (capB k).disc.framing else (capA k).disc.framing))
        (Set.range (if b₂ then (bB l).map else (bA l).map)))
    (hCap_outer_clear : ∀ k l (b₁ b₂ : Bool), (k, b₁) ≠ (l, b₂) →
      Disjoint ((if b₁ then (capB k).disc.core else (capA k).disc.core) '' {x : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖})
        (Set.range (if b₂ then (capB l).disc.framing else (capA l).disc.framing)))
    (hCap_self_central : ∀ k (b : Bool) (x y : ClosedD2), x ≠ y →
      (if b then (capB k).disc.core else (capA k).disc.core) x =
        (if b then (capB k).disc.core else (capA k).disc.core) y →
      ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2)
    (ε : κ → ℝ) (hε_pos : ∀ k, 0 < ε k) :
    ∃ (capA' : ∀ k : κ, SmoothCap4D (bA k)) (capB' : ∀ k : κ, SmoothCap4D (bB k)),
      (∀ k, Set.range (capA' k).disc.framing ⊆ Set.range (capA k).disc.framing) ∧
      (∀ k, Set.range (capB' k).disc.framing ⊆ Set.range (capB k).disc.framing) ∧
      (∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (capA' k).disc.framing p = (capA k).disc.framing p ∧
        (capB' k).disc.framing p = (capB k).disc.framing p) ∧
      (∀ k (x : ClosedD2),
        dist ((capA' k).disc.core x) ((capA k).disc.core x) < ε k ∧
        dist ((capB' k).disc.core x) ((capB k).disc.core x) < ε k) ∧
      (∀ k, Disjoint ((capA' k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) (coreSurface k)) ∧
      (∀ k, Disjoint ((capB' k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) (coreSurface k)) ∧
      (∀ k l (b₁ b₂ : Bool) (x y : ClosedD2), (k, b₁, x) ≠ (l, b₂, y) →
        (if b₁ then (capB' k).disc.core else (capA' k).disc.core) x =
          (if b₂ then (capB' l).disc.core else (capA' l).disc.core) y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ k l (b₁ b₂ : Bool) (x y : ClosedD2), (k, b₁, x) ≠ (l, b₂, y) →
        IsManifoldTransverseAt 4
          (if b₁ then discCoreMap4D (capB' k).disc else discCoreMap4D (capA' k).disc)
          (if b₂ then discCoreMap4D (capB' l).disc else discCoreMap4D (capA' l).disc) x.1 y.1) ∧
      (∀ k l (b₁ b₂ : Bool),
        {p : ClosedD2 × ClosedD2 | (k, b₁, p.1) ≠ (l, b₂, p.2) ∧
          (if b₁ then (capB' k).disc.core else (capA' k).disc.core) p.1 =
            (if b₂ then (capB' l).disc.core else (capA' l).disc.core) p.2}.Finite) ∧
      (∀ k l m (b₁ b₂ b₃ : Bool) (x y z : ClosedD2),
        (k, b₁, x) ≠ (l, b₂, y) → (k, b₁, x) ≠ (m, b₃, z) → (l, b₂, y) ≠ (m, b₃, z) →
        (if b₁ then (capB' k).disc.core else (capA' k).disc.core) x =
          (if b₂ then (capB' l).disc.core else (capA' l).disc.core) y →
        (if b₁ then (capB' k).disc.core else (capA' k).disc.core) x ≠
          (if b₃ then (capB' m).disc.core else (capA' m).disc.core) z) := by
  classical
  let bAll : κ × Bool → FramedDiskBoundary M Obs
    | (k, false) => bA k
    | (k, true) => bB k
  let DAll : ∀ kb : κ × Bool, CInfFramedDisc (bAll kb)
    | (k, false) => (capA k).disc
    | (k, true) => (capB k).disc
  have hDAll_lf : LocallyFinite (fun kb : κ × Bool => Set.range (DAll kb).framing) := by
    intro x
    obtain ⟨U, hU_nhds, hU_fin⟩ := hCap_lf x
    refine ⟨U, hU_nhds, (hU_fin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_⟩
    rintro ⟨k, b⟩ ⟨y, hyF, hyU⟩
    refine ⟨⟨y, ?_, hyU⟩, Set.mem_univ b⟩
    cases b
    · exact Or.inl hyF
    · exact Or.inr hyF
  have hDAll_bij : ∀ kb p, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((DAll kb).extMap (handleToEuc4 p)) ∘ (DAll kb).extMap) (handleToEuc4 p)) := by
    rintro ⟨k, b⟩; cases b; exact (capA k).bij_fderiv; exact (capB k).bij_fderiv
  have hDAll_bdy : ∀ kb₁ kb₂, kb₁ ≠ kb₂ → Disjoint (Set.range (DAll kb₁).framing) (Set.range (bAll kb₂).map) := by
    rintro ⟨k, b₁⟩ ⟨l, b₂⟩ hne
    have h := hCap_bdy_ne k l b₁ b₂ hne
    cases b₁ <;> cases b₂ <;> simpa [DAll, bAll] using h
  have hDAll_outer : ∀ kb₁ kb₂, kb₁ ≠ kb₂ →
      Disjoint ((DAll kb₁).core '' {x : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖}) (Set.range (DAll kb₂).framing) := by
    rintro ⟨k, b₁⟩ ⟨l, b₂⟩ hne
    have h := hCap_outer_clear k l b₁ b₂ hne
    cases b₁ <;> cases b₂ <;> simpa [DAll] using h
  have hDAll_self : ∀ kb x y, x ≠ y → (DAll kb).core x = (DAll kb).core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 := by
    rintro ⟨k, b⟩ x y hne hEq
    have h := hCap_self_central k b x y hne
    cases b <;> exact h (by simpa [DAll] using hEq)
  have hCl_avoid : ∀ kb (x : ClosedD2), ‖x.1‖ < 1 / 2 → (DAll kb).core x ∉ coreSurface kb.1 := by
    rintro ⟨k, b⟩ x hx
    have hx1 : ‖x.1‖ < 1 := by linarith
    cases b
    · exact Set.disjoint_left.mp (hCapA_int_core k) ⟨x, hx1, rfl⟩
    · exact Set.disjoint_left.mp (hCapB_int_core k) ⟨x, hx1, rfl⟩
  obtain ⟨D', hsub, _, hopenB, hcol, hdist, hbij, hcent, hcl, _, htr, hfin, hno3, _, _⟩ :=
    swarmW09B_exists_crossGeneric_v4_discFamily orient DAll (fun _ => 1 / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
      hDAll_bij hDAll_lf hDAll_bdy hDAll_outer hDAll_self
      (fun kb => coreSurface kb.1) (fun kb => hCore_closed kb.1) hCl_avoid
      (fun _ => ∅) (fun _ => Set.finite_empty) (fun _ _ h => False.elim h)
      (S := (Empty.elim : Empty → CInfFramedSphere M Obs)) (locallyFinite_of_finite _)
      (fun _ i => i.elim) (fun _ i => i.elim) (fun kb => ε kb.1) (fun kb => hε_pos kb.1)
  let capA' : ∀ k : κ, SmoothCap4D (bA k) := fun k => {
    disc := D' (k, false)
    bij_fderiv := hbij (k, false)
    open_disj_bdy := (capA k).open_disj_bdy.mono_left (hopenB (k, false)) }
  let capB' : ∀ k : κ, SmoothCap4D (bB k) := fun k => {
    disc := D' (k, true)
    bij_fderiv := hbij (k, true)
    open_disj_bdy := (capB k).open_disj_bdy.mono_left (hopenB (k, true)) }
  have hCoreEq : ∀ k (b : Bool), (if b then (capB' k).disc.core else (capA' k).disc.core) = (D' (k, b)).core := by
    intro k b; cases b <;> rfl
  have hMapEq : ∀ k (b : Bool),
      (if b then discCoreMap4D (capB' k).disc else discCoreMap4D (capA' k).disc) = discCoreMap4D (D' (k, b)) := by
    intro k b; cases b <;> rfl
  refine ⟨capA', capB', fun k => hsub (k, false), fun k => hsub (k, true),
    fun k p hp => ⟨hcol (k, false) p hp, hcol (k, true) p hp⟩,
    fun k x => ⟨hdist (k, false) x, hdist (k, true) x⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [Set.disjoint_left]; rintro _ ⟨x, hx1, rfl⟩ hcs
    by_cases hlt : ‖x.1‖ < 1 / 2
    · exact hcl (k, false) x hlt hcs
    · push Not at hlt
      have hEq : (capA' k).disc.core x = (capA k).disc.core x :=
        hcol (k, false) (x, ⟨0, mem_closedBall_self zero_le_one⟩) hlt
      rw [hEq] at hcs; exact Set.disjoint_left.mp (hCapA_int_core k) ⟨x, hx1, rfl⟩ hcs
  · intro k; rw [Set.disjoint_left]; rintro _ ⟨x, hx1, rfl⟩ hcs
    by_cases hlt : ‖x.1‖ < 1 / 2
    · exact hcl (k, true) x hlt hcs
    · push Not at hlt
      have hEq : (capB' k).disc.core x = (capB k).disc.core x :=
        hcol (k, true) (x, ⟨0, mem_closedBall_self zero_le_one⟩) hlt
      rw [hEq] at hcs; exact Set.disjoint_left.mp (hCapB_int_core k) ⟨x, hx1, rfl⟩ hcs
  · intro k l b₁ b₂ x y hne hEq
    rw [hCoreEq k b₁, hCoreEq l b₂] at hEq
    exact hcent (k, b₁) (l, b₂) x y (fun h => hne (by
      have h1 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.1) h
      have h2 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.2) h
      have h3 := congrArg Prod.snd h
      dsimp only at h1 h2 h3; rw [h1, h2, h3])) hEq
  · intro k l b₁ b₂ x y hne
    rw [hMapEq k b₁, hMapEq l b₂]
    exact htr (k, b₁) (l, b₂) x y (fun h => hne (by
      have h1 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.1) h
      have h2 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.2) h
      have h3 := congrArg Prod.snd h
      dsimp only at h1 h2 h3; rw [h1, h2, h3]))
  · intro k l b₁ b₂
    rw [hCoreEq k b₁, hCoreEq l b₂]
    refine (hfin (k, b₁) (l, b₂)).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    exact ⟨fun h => hne (by
      have h1 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.1) h
      have h2 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.2) h
      have h3 := congrArg Prod.snd h
      dsimp only at h1 h2 h3; rw [h1, h2, h3]), hEq⟩
  · intro k l m b₁ b₂ b₃ x y z h12 h13 h23 hE1 hE2
    rw [hCoreEq k b₁, hCoreEq l b₂] at hE1
    rw [hCoreEq k b₁, hCoreEq m b₃] at hE2
    have hne' : ∀ {a b : κ} {c d : Bool} {u v : ClosedD2}, (a, c, u) ≠ (b, d, v) → ((a, c), u) ≠ ((b, d), v) :=
      fun h he => h (by
        have h1 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.1) he
        have h2 := congrArg (fun p : (κ × Bool) × ClosedD2 => p.1.2) he
        have h3 := congrArg Prod.snd he
        dsimp only at h1 h2 h3; rw [h1, h2, h3])
    exact hno3 (k, b₁) (l, b₂) (m, b₃) x y z (hne' h12) (hne' h13) (hne' h23) hE1 hE2

end LocallyFiniteCrossGeneric

#print axioms collarShearDisc
#print axioms collarShearDisc_framing_eq_of_norm_ge
#print axioms SmoothCap4D.collarShear
#print axioms swarmW09B_disc_make_self_transverse_collar
#print axioms swarmW09B_disc_make_transverse_to_discs_and_avoid_collar
#print axioms swarmW09B_disc_eliminate_bad_self_dp_collar
#print axioms swarmW09B_countable_of_locallyFinite_nonempty
#print axioms swarmW09B_exists_crossGeneric_v4_discFamily
#print axioms swarmW09B_exists_crossGeneric_v4_whitneyFamily
#print axioms swarmW09B_exists_tripleFree_transverse_capFamily_central

end Poincare4DModern.Core
