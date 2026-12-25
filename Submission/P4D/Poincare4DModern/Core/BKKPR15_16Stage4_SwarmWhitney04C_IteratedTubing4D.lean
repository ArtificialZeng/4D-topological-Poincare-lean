import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04B_CleanArcCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04C — simultaneous multi-point tubing engine

Item 2 of `SWARM_STAGE4_REPORT.md` §00.2 (tubing). The library primitive
`smooth_tube_cinfFramedDisc_into_dual_sphere` has two defects for the Whitney application:
- its output `D'` is existential, and its extension is `D.extMap ∘ (id × wSq)` with a squash `wSq`
  of the normal factor. The next tubing datum `T₂ : SmoothPipeTubingData D' g₂` must match
  `D'.extMap (x, w)` for every `w`, which the squash breaks. So the primitive cannot be iterated;
- it needs the hypothesis `hTube_loc_inj` (local injectivity of the model tube), which no library
  lemma supplies.

This module fixes both:
- **No iteration needed.** `swarmW04CMultiTube` tubes at finitely many points AT ONCE. All tubing
  data `T j : SmoothPipeTubingData D (g j)` refer to the same disc `D`. The closed parameter balls
  must be pairwise disjoint (`SwarmW04CBallsDisjoint`). Inside ball `j` the map is the single tubing
  `j`; elsewhere it is `D` (with the squash in the normal factor). Smoothness and local injectivity are
  local, so they reduce to the single tubing near each ball and to `D` away from all balls.
- **`hTube_loc_inj` is proved** (`swarmW04C_tube_locInj`) for every tube width
  `η ≤ swarmW04CEtaTube`. Proof: inverse function theorem, from the library fact
  `exists_eta_modelFramedTube4D_bijective`.

Exported results (all unconditional, `[propext, Classical.choice, Quot.sound]`):
- `swarmW04CSq` (named squash) with `swarmW04C_sq_eq` (identity for `‖w‖ ≤ 1`),
  `swarmW04C_sq_normSq_le`, `swarmW04C_contDiff_sq`;
- `swarmW04C_tube_bounds`, `swarmW04C_tube_not_mem_planeA`: the WHOLE framed model tube (every
  normal offset, not only the core) misses the pipe axis `PlaneA`;
- `swarmW04CEtaTube`, `swarmW04C_tube_locInj`;
- single tubing as named maps: `swarmW04CSingleExt`, `swarmW04C_contMDiff_single`,
  `swarmW04C_single_locInj`, and the handle formulas `swarmW04C_single_handle_{outer, inner, dual,
  tube, ge}`;
- multi-point tubing: `swarmW04CMultiExt`, `swarmW04C_contMDiff_multi`, `swarmW04C_multi_locInj`,
  and the disc `swarmW04CMultiTube T hdisj hη : CInfFramedDisc b` (same framed boundary `b`) with:
  - `…_framing_outside`: framing unchanged off the balls;
  - `…_extMap_outside`, `…_extMap_outside_handle`: `extMap` unchanged off the balls on the handle
    (`‖w‖ ≤ 1`), and equal to `D.extMap ∘ (id × swarmW04CSq)` off the balls in general;
  - `…_framing_tube`, `…_framing_dual`: exact formulas on each closed tube annulus and inner disc;
  - `…_range_subset`: thickened image ⊆ old disc ∪ pipe chart balls ∪ dual spheres;
  - **`…_disjoint`**: the whole thickened disc misses a set `F` (e.g. `⋃ F'_i.core`), given that
    the old disc misses `F` off the balls, each pipe chart is clean (`F` meets its radius-2 ball
    only on `PlaneA`), and the used parts of the dual spheres miss `F`;
- `swarmW04CReobstacle`: move a disc to the same boundary map with a larger obstacle once its
  thickening misses that obstacle (a disc tubed for `K ∪ ⋃ ∂` becomes a disc for the full
  `stage3WhitneyObstacle`);
- `swarmW04C_exists_preparedFramedPipeReplacement`: an **unconditional producer of the
  `PreparedFramedPipeReplacement` Prop** (used by `P1APreparedStage3Output_piece`'s meridian
  fields) from any thin `SmoothPipeTubingData`, with `extMap` unchanged off the ball on the
  handle.

Not done here (still open, see the report):
- producing `SmoothPipeTubingData` for the actual intersection points: a pipe chart along an arc
  in `F'_i` in which `F'_i` is exactly `PlaneA`, the Whitney disc is exactly the linear normal
  plane on the outer collar annulus of its ball, and the `G'_i` push-off is exactly the inverted
  normal plane (local normal-form isotopy). Without it `swarmW04CMultiTube` has no input in the
  Whitney application;
- the derivative condition `whitney_bij_fderiv` and the double-point conditions after tubing.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Squash

/-- Smooth radial squash `Euc 2 → Euc 2`: the identity on the closed unit disc, with image in
`{‖w‖² ≤ 2}`. It is the same formula as the local `wSq` of
`smooth_tube_cinfFramedDisc_into_dual_sphere`, now a named definition so that statements about
several tubings refer to one map. -/
def swarmW04CSq (w : Euc 2) : Euc 2 :=
  (1 / Real.sqrt (1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1))) • w

lemma swarmW04C_sq_eq {w : Euc 2} (hw : ‖w‖ ≤ 1) : swarmW04CSq w = w := by
  unfold swarmW04CSq
  have ht1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero,
    Real.sqrt_one, div_one, one_smul]

lemma swarmW04C_sq_den_ge_one (w : Euc 2) :
    1 ≤ 1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) := by
  by_cases h : ‖w‖ ^ 2 ≤ 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · push Not at h
    have := Real.smoothTransition.nonneg (‖w‖ ^ 2 - 1)
    nlinarith

lemma swarmW04C_sq_normSq_le (w : Euc 2) : ‖swarmW04CSq w‖ ^ 2 ≤ 2 := by
  unfold swarmW04CSq
  have hden_ge := swarmW04C_sq_den_ge_one w
  have hsq_pos : 0 < Real.sqrt (1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hsq_pos), mul_pow,
    one_div, inv_pow, Real.sq_sqrt (by linarith), inv_mul_le_iff₀ (by linarith)]
  by_cases h : ‖w‖ ^ 2 ≤ 2
  · nlinarith
  · push Not at h
    have hφ1 : Real.smoothTransition (‖w‖ ^ 2 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [hφ1]; linarith

lemma swarmW04C_contDiff_sq : ContDiff ℝ ∞ swarmW04CSq := by
  unfold swarmW04CSq
  have ht : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
    have heq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := by
      funext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hφ : ContDiff ℝ ∞ (fun w : Euc 2 => Real.smoothTransition (‖w‖ ^ 2 - 1)) :=
    Real.smoothTransition.contDiff.comp (ht.sub contDiff_const)
  have hrad : ContDiff ℝ ∞
      (fun w : Euc 2 => 1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) :=
    contDiff_const.add (hφ.mul (ht.sub contDiff_const))
  have hpos : ∀ w : Euc 2, 1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) ≠ 0 :=
    fun w => by linarith [swarmW04C_sq_den_ge_one w]
  exact (contDiff_const.div (hrad.sqrt hpos) fun w =>
    (Real.sqrt_pos.mpr (by linarith [swarmW04C_sq_den_ge_one w])).ne').smul contDiff_id

end Squash

section Helpers

lemma swarmW04C_norm_smul_inv {ρ : ℝ} (hρ : 0 < ρ) (v : Euc 2) : ‖ρ⁻¹ • v‖ = ‖v‖ / ρ := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]

lemma swarmW04C_contDiff_fst : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
  contDiff_fst.comp euc4ProdCLE.contDiff

lemma swarmW04C_contDiff_snd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
  contDiff_snd.comp euc4ProdCLE.contDiff

lemma swarmW04C_contDiff_euc2ProdToEuc4 : ContDiff ℝ ∞ euc2ProdToEuc4 :=
  euc4ProdCLE.symm.contDiff

/-- Radial distance of the first `Euc 2` factor from `x₀`. -/
def swarmW04CRad (x₀ : Euc 2) (z : Euc4) : ℝ := ‖(euc4ToEuc2Prod z).1 - x₀‖

lemma swarmW04C_continuous_rad (x₀ : Euc 2) : Continuous (swarmW04CRad x₀) :=
  (swarmW04C_contDiff_fst.continuous.sub continuous_const).norm

lemma swarmW04C_rad_handle (x₀ : Euc 2) (p : StandardHandle) :
    swarmW04CRad x₀ (handleToEuc4 p) = ‖(p.1 : Euc 2) - x₀‖ := by
  simp [swarmW04CRad, euc4ToEuc2Prod_handleToEuc4]

end Helpers

section TubeModel

set_option maxHeartbeats 1000000 in
/-- `modelFramedTube4D` stays in the closed ball of radius `2` on the tube annulus (a public copy
of the private lemma of the same content in `BKKPR15_16UnconditionalProp16_1And16_2`). It also
records that the second factor has norm at least `1/8`, so the tube misses `PlaneA`. -/
lemma swarmW04C_tube_bounds {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    {u w : Euc 2} (hu1 : 1 / 2 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 1) (hw2 : ‖w‖ ^ 2 ≤ 2) :
    modelFramedTube4D η (euc2ProdToEuc4 (u, w)) ∈ Metric.closedBall (0 : Euc4) 2 ∧
      1 / 8 ≤ ‖(euc4ToEuc2Prod (modelFramedTube4D η (euc2ProdToEuc4 (u, w)))).2‖ := by
  have hu_pos : 0 < ‖u‖ := by linarith
  have hw0 : |w 0| ≤ 3 / 2 := by
    have hsq : w 0 ^ 2 ≤ 2 := by
      have := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at this
      simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [sq_nonneg (w 1)]
    have h1 : |w 0| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (w 0)]
  have hw1 : |w 1| ≤ 3 / 2 := by
    have hsq : w 1 ^ 2 ≤ 2 := by
      have := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at this
      simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [sq_nonneg (w 0)]
    have h1 : |w 1| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (w 1)]
  have hρ_le := tubeProfileR_le_one hu1 hu2
  have hρ_ge := tubeProfileR_ge_half hu1 hu2
  have hs_01 : 0 ≤ tubeProfileS ‖u‖ ∧ tubeProfileS ‖u‖ ≤ 1 := by
    unfold tubeProfileS
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      by linarith [Real.smoothTransition.nonneg ((8 / 3 : ℝ) * (‖u‖ - 9 / 16))]⟩
  set ds := deriv tubeProfileS ‖u‖
  set dρ := deriv tubeProfileR ‖u‖
  set spd := Real.sqrt (ds ^ 2 + dρ ^ 2)
  have hspd_sq : 0 < ds ^ 2 + dρ ^ 2 := tubeProfile_embedded_immersion.2 ‖u‖ ⟨hu1, hu2⟩
  have hspd_pos : 0 < spd := Real.sqrt_pos.mpr hspd_sq
  set ns := dρ / spd
  set nr := -ds / spd
  have hns_le : |ns| ≤ 1 := by
    rw [abs_div, abs_of_pos hspd_pos, div_le_one hspd_pos]
    have hsq : |dρ| ^ 2 ≤ spd ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hspd_sq.le]; linarith [sq_nonneg ds]
    nlinarith [abs_nonneg dρ]
  have hnr_le : |nr| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hspd_pos, div_le_one hspd_pos]
    have hsq : |ds| ^ 2 ≤ spd ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hspd_sq.le]; linarith [sq_nonneg dρ]
    nlinarith [abs_nonneg ds]
  have hterm_r : |η * w 0 * nr| ≤ 3 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos hη_pos]
    have h1 : |w 0| * |nr| ≤ 3 / 2 := by nlinarith [abs_nonneg (w 0), abs_nonneg nr]
    nlinarith [abs_nonneg (w 0), abs_nonneg nr]
  have hrad_abs : |tubeProfileR ‖u‖ + η * w 0 * nr| ≤ 11 / 8 := by
    have h1 : |tubeProfileR ‖u‖ + η * w 0 * nr| ≤ |tubeProfileR ‖u‖| + |η * w 0 * nr| :=
      abs_add_le _ _
    have h2 : |tubeProfileR ‖u‖| = tubeProfileR ‖u‖ := abs_of_nonneg (by linarith)
    linarith
  have hrad_lo : 1 / 8 ≤ tubeProfileR ‖u‖ + η * w 0 * nr := by
    have := neg_abs_le (η * w 0 * nr)
    linarith
  have hs_abs : |tubeProfileS ‖u‖ + η * w 0 * ns| ≤ 11 / 8 := by
    have hterm : |η * w 0 * ns| ≤ 3 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hη_pos]
      have h1 : |w 0| * |ns| ≤ 3 / 2 := by nlinarith [abs_nonneg (w 0), abs_nonneg ns]
      nlinarith [abs_nonneg (w 0), abs_nonneg ns]
    have h1 : |tubeProfileS ‖u‖ + η * w 0 * ns| ≤ |tubeProfileS ‖u‖| + |η * w 0 * ns| :=
      abs_add_le _ _
    have h2 : |tubeProfileS ‖u‖| = tubeProfileS ‖u‖ := abs_of_nonneg hs_01.1
    linarith
  have ht_abs : |η * w 1| ≤ 3 / 8 := by
    rw [abs_mul, abs_of_pos hη_pos]; nlinarith [abs_nonneg (w 1)]
  let y : Euc4 := modelFramedTube4D η (euc2ProdToEuc4 (u, w))
  have hy_fst : (euc4ToEuc2Prod y).1 =
      WithLp.toLp 2 ![tubeProfileS ‖u‖ + η * w 0 * ns, η * w 1] := by
    simp [y, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, ds, dρ, spd, ns]
  have hy_snd : (euc4ToEuc2Prod y).2 = ((tubeProfileR ‖u‖ + η * w 0 * nr) / ‖u‖) • u := by
    simp [y, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, ds, dρ, spd, nr]
  have hnorm_fst : ‖(euc4ToEuc2Prod y).1‖ ^ 2 =
      (tubeProfileS ‖u‖ + η * w 0 * ns) ^ 2 + (η * w 1) ^ 2 := by
    rw [hy_fst, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_snd' : ‖(euc4ToEuc2Prod y).2‖ = tubeProfileR ‖u‖ + η * w 0 * nr := by
    rw [hy_snd, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu_pos,
      div_mul_cancel₀ _ hu_pos.ne', abs_of_pos (by linarith)]
  have hnorm_sq : ‖y‖ ^ 2 =
      (tubeProfileS ‖u‖ + η * w 0 * ns) ^ 2 + (η * w 1) ^ 2 +
      (tubeProfileR ‖u‖ + η * w 0 * nr) ^ 2 := by
    have he : ‖y‖ ^ 2 = ‖(euc4ToEuc2Prod y).1‖ ^ 2 + ‖(euc4ToEuc2Prod y).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    rw [he, hnorm_fst, hnorm_snd']
  have hs2 : (tubeProfileS ‖u‖ + η * w 0 * ns) ^ 2 ≤ (11 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (tubeProfileS ‖u‖ + η * w 0 * ns)]
  have ht2 : (η * w 1) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (η * w 1)]
  have hr2 : (tubeProfileR ‖u‖ + η * w 0 * nr) ^ 2 ≤ (11 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (tubeProfileR ‖u‖ + η * w 0 * nr)]
  have hy2 : ‖y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith only [hnorm_sq, hs2, ht2, hr2]
  refine ⟨mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg y) (by norm_num)).mp hy2), ?_⟩
  change 1 / 8 ≤ ‖(euc4ToEuc2Prod y).2‖
  rw [hnorm_snd']; exact hrad_lo

/-- The whole framed tube (every normal offset `‖w‖² ≤ 2`, not only the core) misses `PlaneA`. -/
lemma swarmW04C_tube_not_mem_planeA {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    {u w : Euc 2} (hu1 : 1 / 2 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 1) (hw2 : ‖w‖ ^ 2 ≤ 2) :
    modelFramedTube4D η (euc2ProdToEuc4 (u, w)) ∉ PlaneA := by
  intro hA
  have hb := (swarmW04C_tube_bounds hη_pos hη_le hu1 hu2 hw2).2
  have h0 : (euc4ToEuc2Prod (modelFramedTube4D η (euc2ProdToEuc4 (u, w)))).2 = 0 := by
    ext i; fin_cases i
    · exact hA.1
    · exact hA.2
  rw [h0, norm_zero] at hb
  linarith

/-- A tube width below which `modelFramedTube4D` is an immersion on the tube annulus
(`exists_eta_modelFramedTube4D_bijective`). -/
def swarmW04CEtaTube : ℝ := Classical.choose exists_eta_modelFramedTube4D_bijective

lemma swarmW04C_etaTube_pos : 0 < swarmW04CEtaTube :=
  (Classical.choose_spec exists_eta_modelFramedTube4D_bijective).1

lemma swarmW04C_etaTube_le : swarmW04CEtaTube ≤ 1 / 8 :=
  (Classical.choose_spec exists_eta_modelFramedTube4D_bijective).2.1

lemma swarmW04C_tube_bijective {η : ℝ} (h0 : 0 < η) (h1 : η ≤ swarmW04CEtaTube) {z : Euc4}
    (hz1 : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) (hz2 : ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hz3 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 2) :
    Function.Bijective (fderiv ℝ (modelFramedTube4D η) z) :=
  (Classical.choose_spec exists_eta_modelFramedTube4D_bijective).2.2 η h0 h1 z hz1 hz2 hz3

/-- **The local injectivity hypothesis of the tubing theorem holds for every thin tube**
(inverse function theorem). This is the hypothesis `hTube_loc_inj` of
`smooth_tube_cinfFramedDisc_into_dual_sphere`, now proved for `η ≤ swarmW04CEtaTube`. -/
theorem swarmW04C_tube_locInj {η ρ₀ : ℝ} {x₀ : Euc 2} (hη : 0 < η)
    (hη' : η ≤ swarmW04CEtaTube) (hρ : 0 < ρ₀) :
    ∀ z ∈ {z : Euc4 | 1 / 2 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - x₀‖ < ρ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1},
      ∃ U ∈ 𝓝 z, Set.InjOn (fun q : Euc4 =>
        modelFramedTube4D η (euc2ProdToEuc4 (ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀),
          (euc4ToEuc2Prod q).2))) U := by
  intro z hz
  let A : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), (euc4ToEuc2Prod q).2)
  have hA_cont : Continuous A :=
    swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp
      (((swarmW04C_contDiff_fst.continuous.sub continuous_const).const_smul ρ₀⁻¹).prodMk
        swarmW04C_contDiff_snd.continuous)
  have hA_inj : Function.Injective A := by
    intro q₁ q₂ h
    have h' := congrArg euc4ToEuc2Prod h
    simp only [A, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at h'
    have h1 : (euc4ToEuc2Prod q₁).1 = (euc4ToEuc2Prod q₂).1 := by
      have := smul_right_injective (Euc 2) (inv_ne_zero hρ.ne') h'.1
      exact sub_left_inj.mp this
    have hq : euc4ToEuc2Prod q₁ = euc4ToEuc2Prod q₂ := Prod.ext h1 h'.2
    have := congrArg euc2ProdToEuc4 hq
    simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
  let Ω : Set Euc4 := {y | 1 / 2 < ‖(euc4ToEuc2Prod y).1‖ ∧ ‖(euc4ToEuc2Prod y).1‖ < 1 ∧
    ‖(euc4ToEuc2Prod y).2‖ ^ 2 < 2}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const swarmW04C_contDiff_fst.continuous.norm).inter
      ((isOpen_lt swarmW04C_contDiff_fst.continuous.norm continuous_const).inter
        (isOpen_lt (swarmW04C_contDiff_snd.continuous.norm.pow 2) continuous_const))
  have hsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (modelFramedTube4D η) Ω :=
    ((contDiffOn_modelFramedTube4D_local η).mono fun y hy => ⟨(by exact hy.1), (by exact hy.2.1)⟩).contMDiffOn
  have hbij : ∀ y ∈ Ω, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (modelFramedTube4D η y) ∘ modelFramedTube4D η) y) := by
    intro y hy
    have hc : (chartAt Euc4 (modelFramedTube4D η y) : Euc4 → Euc4) ∘ modelFramedTube4D η =
        modelFramedTube4D η := by
      funext q; simp [chartAt_self_eq]
    rw [hc]
    exact swarmW04C_tube_bijective hη hη' hy.1 hy.2.1 hy.2.2.le
  have hAz : A z ∈ Ω := by
    simp only [Ω, A, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW04C_norm_smul_inv hρ]
    refine ⟨(lt_div_iff₀ hρ).mpr (by linarith [hz.1]), (div_lt_one hρ).mpr hz.2.1, ?_⟩
    nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
  obtain ⟨V, hVo, hzV, -, hVinj, -⟩ :=
    exists_open_injOn_of_contMDiffOn_bijective_fderiv hΩ hsm hbij hΩ subset_rfl hAz
  exact ⟨A ⁻¹' V, hA_cont.continuousAt.preimage_mem_nhds (hVo.mem_nhds hzV),
    fun q₁ h₁ q₂ h₂ h => hA_inj (hVinj h₁ h₂ h)⟩

end TubeModel


section Single

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {D : CInfFramedDisc b} {g : CInfFramedSphere M K}

/-- The punctured dual sphere piece of the tubing, with the squash in the normal factor. -/
def swarmW04CDualSq (T : SmoothPipeTubingData D g) (z : Euc4) : M :=
  g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
      ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀)))),
    WithLp.toLp 2 ![-(swarmW04CSq (euc4ToEuc2Prod z).2) 0, (swarmW04CSq (euc4ToEuc2Prod z).2) 1])

/-- The tube piece of the tubing (`modelFramedTube4D` in the pipe chart). -/
def swarmW04CTubeSq (T : SmoothPipeTubingData D g) (z : Euc4) : M :=
  T.pipeChart.scaledEmbed (modelFramedTube4D T.η
    (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀), swarmW04CSq (euc4ToEuc2Prod z).2)))

/-- The old disc, with the squash in the normal factor. -/
def swarmW04CDiscSq (D : CInfFramedDisc b) (z : Euc4) : M :=
  D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW04CSq (euc4ToEuc2Prod z).2))

/-- The extension map of one tubing (the map `extFinal` of
`smooth_tube_cinfFramedDisc_into_dual_sphere`, as a named definition). -/
def swarmW04CSingleExt (T : SmoothPipeTubingData D g) (z : Euc4) : M :=
  if swarmW04CRad T.x₀ z ≤ 1 / 2 * T.ρ₀ then swarmW04CDualSq T z
  else if swarmW04CRad T.x₀ z < T.ρ₀ then swarmW04CTubeSq T z
  else swarmW04CDiscSq D z

lemma swarmW04C_single_of_le (T : SmoothPipeTubingData D g) {z : Euc4}
    (h : swarmW04CRad T.x₀ z ≤ 1 / 2 * T.ρ₀) : swarmW04CSingleExt T z = swarmW04CDualSq T z := by
  unfold swarmW04CSingleExt; rw [ite_eq_left h]

lemma swarmW04C_single_of_mid (T : SmoothPipeTubingData D g) {z : Euc4}
    (h1 : 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ z) (h2 : swarmW04CRad T.x₀ z < T.ρ₀) :
    swarmW04CSingleExt T z = swarmW04CTubeSq T z := by
  unfold swarmW04CSingleExt; rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]

lemma swarmW04C_single_of_ge (T : SmoothPipeTubingData D g) {z : Euc4}
    (h : T.ρ₀ ≤ swarmW04CRad T.x₀ z) : swarmW04CSingleExt T z = swarmW04CDiscSq D z := by
  have hρ := T.ρ₀_pos
  unfold swarmW04CSingleExt
  rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr h)]

lemma swarmW04C_tubeSq_eq_discSq (T : SmoothPipeTubingData D g) {z : Euc4}
    (h1 : 15 / 16 * T.ρ₀ < swarmW04CRad T.x₀ z) (h2 : swarmW04CRad T.x₀ z ≤ T.ρ₀) :
    swarmW04CTubeSq T z = swarmW04CDiscSq D z := by
  have hρ := T.ρ₀_pos
  have hp1 : 15 / 16 < ‖T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀)‖ := by
    rw [swarmW04C_norm_smul_inv hρ, lt_div_iff₀ hρ]; exact h1
  have hp2 : ‖T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀)‖ ≤ 1 := by
    rw [swarmW04C_norm_smul_inv hρ, div_le_one hρ]; exact h2
  unfold swarmW04CTubeSq swarmW04CDiscSq
  rw [modelFramedTube4D_on_outer_collar T.η hp1 hp2,
    T.match_disc _ (swarmW04CSq (euc4ToEuc2Prod z).2) h1 h2]

lemma swarmW04C_tubeSq_eq_dualSq (T : SmoothPipeTubingData D g) {z : Euc4}
    (h1 : 1 / 2 * T.ρ₀ ≤ swarmW04CRad T.x₀ z) (h2 : swarmW04CRad T.x₀ z < 9 / 16 * T.ρ₀) :
    swarmW04CTubeSq T z = swarmW04CDualSq T z := by
  have hρ := T.ρ₀_pos
  have hp1 : 1 / 2 ≤ ‖T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀)‖ := by
    rw [swarmW04C_norm_smul_inv hρ, le_div_iff₀ hρ]; exact h1
  have hp2 : ‖T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀)‖ < 9 / 16 := by
    rw [swarmW04C_norm_smul_inv hρ, div_lt_iff₀ hρ]; exact h2
  unfold swarmW04CTubeSq swarmW04CDualSq
  rw [modelFramedTube4D_on_inner_collar T.η hp1 hp2,
    T.match_dual _ (swarmW04CSq (euc4ToEuc2Prod z).2) h1 h2]

lemma swarmW04C_contMDiff_dualSq (T : SmoothPipeTubingData D g) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swarmW04CDualSq T) := by
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      sphereReflectTo T.u₀ (sphereS2HemisphereMinus
        ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀))))) :=
    (contDiff_sphereReflectTo T.u₀).comp
      (contDiff_sphereS2HemisphereMinus.comp
        (((swarmW04C_contDiff_fst.sub contDiff_const).const_smul T.ρ₀⁻¹).const_smul
          (2 * T.latR)⁻¹))
  have h2 : ContDiff ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![-(swarmW04CSq (euc4ToEuc2Prod z).2) 0,
        (swarmW04CSq (euc4ToEuc2Prod z).2) 1] : Euc 2)) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![-(swarmW04CSq (euc4ToEuc2Prod z).2) 0, (swarmW04CSq (euc4ToEuc2Prod z).2) 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
          (swarmW04C_contDiff_sq.comp swarmW04C_contDiff_snd)).neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
          (swarmW04C_contDiff_sq.comp swarmW04C_contDiff_snd)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact g.contMDiff_extMap.comp (h1.prodMk h2).contMDiff

lemma swarmW04C_contMDiff_discSq (D : CInfFramedDisc b) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swarmW04CDiscSq D) :=
  D.contMDiff_extMap.comp (swarmW04C_contDiff_euc2ProdToEuc4.comp
    (swarmW04C_contDiff_fst.prodMk (swarmW04C_contDiff_sq.comp swarmW04C_contDiff_snd))).contMDiff

lemma swarmW04C_tubeSq_arg_mem (T : SmoothPipeTubingData D g) {z : Euc4}
    (h1 : 1 / 2 * T.ρ₀ ≤ swarmW04CRad T.x₀ z) (h2 : swarmW04CRad T.x₀ z ≤ T.ρ₀) :
    modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀),
      swarmW04CSq (euc4ToEuc2Prod z).2)) ∈ Metric.closedBall (0 : Euc4) 2 := by
  have hρ := T.ρ₀_pos
  refine (swarmW04C_tube_bounds T.η_pos T.η_small ?_ ?_ (swarmW04C_sq_normSq_le _)).1
  · rw [swarmW04C_norm_smul_inv hρ, le_div_iff₀ hρ]; exact h1
  · rw [swarmW04C_norm_smul_inv hρ, div_le_one hρ]; exact h2

lemma swarmW04C_contMDiffOn_scaledEmbed (T : SmoothPipeTubingData D g) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.pipeChart.scaledEmbed
      (Metric.ball (0 : Euc4) (T.pipeChart.radius / T.pipeChart.scale)) := by
  have hsymm := contMDiffOn_symm_of_mem_maximalAtlas T.pipeChart.e_mem_atlas
  have haff : ContDiff ℝ ∞ T.pipeChart.scaledAffine :=
    contDiff_const.add (contDiff_id.const_smul T.pipeChart.scale)
  exact hsymm.comp haff.contMDiff.contMDiffOn fun w hw =>
    T.pipeChart.closedBall_subset_target (Metric.ball_subset_closedBall
      (T.pipeChart.scaledAffine_mem_ball_of_mem_ball hw))

lemma swarmW04C_closedBall_two_subset (T : SmoothPipeTubingData D g) :
    Metric.closedBall (0 : Euc4) 2 ⊆
      Metric.ball (0 : Euc4) (T.pipeChart.radius / T.pipeChart.scale) := by
  intro y hy
  rw [mem_ball_zero_iff, lt_div_iff₀ T.pipeChart.scale_pos]
  have hle2 : ‖y‖ ≤ 2 := mem_closedBall_zero_iff.mp hy
  nlinarith [T.pipe_scale, T.pipeChart.scale_pos]

lemma swarmW04C_contMDiffAt_tubeSq (T : SmoothPipeTubingData D g) {z : Euc4}
    (h1 : 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ z) (h2 : swarmW04CRad T.x₀ z < T.ρ₀) :
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swarmW04CTubeSq T) z := by
  have hρ := T.ρ₀_pos
  let U_mid : Set Euc4 := {q | 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ q ∧ swarmW04CRad T.x₀ q < T.ρ₀}
  have hU_open : IsOpen U_mid :=
    (isOpen_lt continuous_const (swarmW04C_continuous_rad T.x₀)).inter
      (isOpen_lt (swarmW04C_continuous_rad T.x₀) continuous_const)
  have hzU : z ∈ U_mid := ⟨h1, h2⟩
  let prep : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - T.x₀), swarmW04CSq (euc4ToEuc2Prod q).2)
  have hprep_cd : ContDiff ℝ ∞ prep :=
    swarmW04C_contDiff_euc2ProdToEuc4.comp
      (((swarmW04C_contDiff_fst.sub contDiff_const).const_smul T.ρ₀⁻¹).prodMk
        (swarmW04C_contDiff_sq.comp swarmW04C_contDiff_snd))
  have hprep_in : ∀ q ∈ U_mid,
      1 / 2 < ‖(euc4ToEuc2Prod (prep q)).1‖ ∧ ‖(euc4ToEuc2Prod (prep q)).1‖ < 1 := fun q hq => by
    simp only [prep, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW04C_norm_smul_inv hρ]
    exact ⟨(lt_div_iff₀ hρ).mpr hq.1, (div_lt_one hρ).mpr hq.2⟩
  have hm_at : ContDiffAt ℝ ∞ (modelFramedTube4D T.η ∘ prep) z :=
    ((contDiffOn_modelFramedTube4D_local T.η).comp hprep_cd.contDiffOn hprep_in).contDiffAt
      (hU_open.mem_nhds hzU)
  have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.pipeChart.scaledEmbed
      ((modelFramedTube4D T.η ∘ prep) z) :=
    (swarmW04C_contMDiffOn_scaledEmbed T).contMDiffAt (Metric.isOpen_ball.mem_nhds
      (swarmW04C_closedBall_two_subset T (swarmW04C_tubeSq_arg_mem T h1.le h2.le)))
  change ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (T.pipeChart.scaledEmbed ∘ (modelFramedTube4D T.η ∘ prep)) z
  exact hch_at.comp z hm_at.contMDiffAt

/-- The single tubing extension is `C^∞` on all of `Euc4`. -/
theorem swarmW04C_contMDiff_single (T : SmoothPipeTubingData D g) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swarmW04CSingleExt T) := by
  intro z
  by_cases h1 : swarmW04CRad T.x₀ z < 9 / 16 * T.ρ₀
  · have hopen : IsOpen {q : Euc4 | swarmW04CRad T.x₀ q < 9 / 16 * T.ρ₀} :=
      isOpen_lt (swarmW04C_continuous_rad T.x₀) continuous_const
    refine (swarmW04C_contMDiff_dualSq T).contMDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds h1) fun q hq => ?_)
    by_cases hle : swarmW04CRad T.x₀ q ≤ 1 / 2 * T.ρ₀
    · exact swarmW04C_single_of_le T hle
    · push Not at hle
      rw [swarmW04C_single_of_mid T hle (by have := T.ρ₀_pos; exact lt_trans hq (by linarith))]
      exact swarmW04C_tubeSq_eq_dualSq T hle.le hq
  · push Not at h1
    by_cases h2 : 15 / 16 * T.ρ₀ < swarmW04CRad T.x₀ z
    · have hopen : IsOpen {q : Euc4 | 15 / 16 * T.ρ₀ < swarmW04CRad T.x₀ q} :=
        isOpen_lt continuous_const (swarmW04C_continuous_rad T.x₀)
      refine (swarmW04C_contMDiff_discSq D).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds h2) fun q hq => ?_)
      have hρ := T.ρ₀_pos
      by_cases hlt : swarmW04CRad T.x₀ q < T.ρ₀
      · rw [swarmW04C_single_of_mid T (by have hq' : 15 / 16 * T.ρ₀ < swarmW04CRad T.x₀ q := hq; linarith) hlt]
        exact swarmW04C_tubeSq_eq_discSq T hq hlt.le
      · exact swarmW04C_single_of_ge T (not_lt.mp hlt)
    · push Not at h2
      have hρ := T.ρ₀_pos
      have hm1 : 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ z := by linarith
      have hm2 : swarmW04CRad T.x₀ z < T.ρ₀ := by linarith
      let U_mid : Set Euc4 := {q | 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ q ∧ swarmW04CRad T.x₀ q < T.ρ₀}
      have hU_open : IsOpen U_mid :=
        (isOpen_lt continuous_const (swarmW04C_continuous_rad T.x₀)).inter
          (isOpen_lt (swarmW04C_continuous_rad T.x₀) continuous_const)
      exact (swarmW04C_contMDiffAt_tubeSq T hm1 hm2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds ⟨hm1, hm2⟩) fun q hq =>
          swarmW04C_single_of_mid T hq.1 hq.2)

end Single

section SingleHandle

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {D : CInfFramedDisc b} {g : CInfFramedSphere M K}

/-- The point of the dual sphere used at parameter `x` of the inner disc of a tubing. -/
def swarmW04CSpherePt (T : SmoothPipeTubingData D g) (x : Euc 2) : Euc 3 :=
  sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀))))

/-- The normal offset of the dual sphere used at normal offset `w` of the disc (a reflection). -/
def swarmW04CFlip (w : Euc 2) : Euc 2 := WithLp.toLp 2 ![-w 0, w 1]

lemma swarmW04C_norm_flip (w : Euc 2) : ‖swarmW04CFlip w‖ = ‖w‖ := by
  have hsq : ‖swarmW04CFlip w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [swarmW04CFlip, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma swarmW04C_dualSq_handle (T : SmoothPipeTubingData D g) (q : StandardHandle) :
    swarmW04CDualSq T (handleToEuc4 q) =
      g.extMap (swarmW04CSpherePt T (q.1 : Euc 2), swarmW04CFlip (q.2 : Euc 2)) := by
  simp only [swarmW04CDualSq, euc4ToEuc2Prod_handleToEuc4,
    swarmW04C_sq_eq (norm_le_one_of_closedD2 q.2), swarmW04CSpherePt, swarmW04CFlip]

lemma swarmW04C_tubeSq_handle (T : SmoothPipeTubingData D g) (q : StandardHandle) :
    swarmW04CTubeSq T (handleToEuc4 q) =
      T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2)))) := by
  simp only [swarmW04CTubeSq, euc4ToEuc2Prod_handleToEuc4,
    swarmW04C_sq_eq (norm_le_one_of_closedD2 q.2)]

lemma swarmW04C_discSq_handle (D : CInfFramedDisc b) (q : StandardHandle) :
    swarmW04CDiscSq D (handleToEuc4 q) = D.framing q := by
  simp only [swarmW04CDiscSq, euc4ToEuc2Prod_handleToEuc4,
    swarmW04C_sq_eq (norm_le_one_of_closedD2 q.2)]
  exact D.extMap_eq q

lemma swarmW04C_single_handle_outer (T : SmoothPipeTubingData D g) {q : StandardHandle}
    (h : 15 / 16 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖) :
    swarmW04CSingleExt T (handleToEuc4 q) = D.framing q := by
  have hρ := T.ρ₀_pos
  rw [← swarmW04C_rad_handle] at h
  by_cases hlt : swarmW04CRad T.x₀ (handleToEuc4 q) < T.ρ₀
  · rw [swarmW04C_single_of_mid T (by linarith) hlt, swarmW04C_tubeSq_eq_discSq T h hlt.le,
      swarmW04C_discSq_handle]
  · rw [swarmW04C_single_of_ge T (not_lt.mp hlt), swarmW04C_discSq_handle]

lemma swarmW04C_single_handle_inner (T : SmoothPipeTubingData D g) {q : StandardHandle}
    (h : ‖(q.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀) :
    swarmW04CSingleExt T (handleToEuc4 q) =
      g.extMap (swarmW04CSpherePt T (q.1 : Euc 2), swarmW04CFlip (q.2 : Euc 2)) := by
  have hρ := T.ρ₀_pos
  rw [← swarmW04C_rad_handle] at h
  by_cases hle : swarmW04CRad T.x₀ (handleToEuc4 q) ≤ 1 / 2 * T.ρ₀
  · rw [swarmW04C_single_of_le T hle, swarmW04C_dualSq_handle]
  · push Not at hle
    rw [swarmW04C_single_of_mid T hle (by linarith), swarmW04C_tubeSq_eq_dualSq T hle.le h,
      swarmW04C_dualSq_handle]

lemma swarmW04C_single_handle_dual (T : SmoothPipeTubingData D g) {q : StandardHandle}
    (h : ‖(q.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀) :
    swarmW04CSingleExt T (handleToEuc4 q) =
      g.extMap (swarmW04CSpherePt T (q.1 : Euc 2), swarmW04CFlip (q.2 : Euc 2)) := by
  have hρ := T.ρ₀_pos
  exact swarmW04C_single_handle_inner T (by linarith)

lemma swarmW04C_single_handle_tube (T : SmoothPipeTubingData D g) {q : StandardHandle}
    (h1 : 1 / 2 * T.ρ₀ ≤ ‖(q.1 : Euc 2) - T.x₀‖) (h2 : ‖(q.1 : Euc 2) - T.x₀‖ ≤ T.ρ₀) :
    swarmW04CSingleExt T (handleToEuc4 q) =
      T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2)))) := by
  have hρ := T.ρ₀_pos
  rw [← swarmW04C_rad_handle] at h1 h2
  rw [← swarmW04C_tubeSq_handle]
  by_cases hle : swarmW04CRad T.x₀ (handleToEuc4 q) ≤ 1 / 2 * T.ρ₀
  · rw [swarmW04C_single_of_le T hle, swarmW04C_tubeSq_eq_dualSq T h1 (by linarith)]
  · push Not at hle
    by_cases hlt : swarmW04CRad T.x₀ (handleToEuc4 q) < T.ρ₀
    · exact swarmW04C_single_of_mid T hle hlt
    · rw [swarmW04C_single_of_ge T (not_lt.mp hlt), swarmW04C_tubeSq_eq_discSq T (by linarith) h2]

lemma swarmW04C_single_handle_ge (T : SmoothPipeTubingData D g) {q : StandardHandle}
    (h : T.ρ₀ ≤ ‖(q.1 : Euc 2) - T.x₀‖) :
    swarmW04CSingleExt T (handleToEuc4 q) = D.framing q := by
  have hρ := T.ρ₀_pos
  exact swarmW04C_single_handle_outer T (by linarith)

lemma swarmW04C_spherePt_mem (T : SmoothPipeTubingData D g) (x : Euc 2) :
    swarmW04CSpherePt T x ∈ SphereS2 :=
  sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)

lemma swarmW04C_flip_mem (w : ClosedD2) : swarmW04CFlip (w : Euc 2) ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact norm_le_one_of_closedD2 w

lemma swarmW04C_dual_mem_range (T : SmoothPipeTubingData D g) (q : StandardHandle) :
    g.extMap (swarmW04CSpherePt T (q.1 : Euc 2), swarmW04CFlip (q.2 : Euc 2)) ∈
      Set.range g.framing :=
  ⟨(⟨_, swarmW04C_spherePt_mem T _⟩, ⟨_, swarmW04C_flip_mem q.2⟩),
    (g.extMap_eq ⟨_, swarmW04C_spherePt_mem T _⟩ ⟨_, swarmW04C_flip_mem q.2⟩).symm⟩

lemma swarmW04C_tube_handle_mem (T : SmoothPipeTubingData D g) {q : StandardHandle}
    (h1 : 1 / 2 * T.ρ₀ ≤ ‖(q.1 : Euc 2) - T.x₀‖) (h2 : ‖(q.1 : Euc 2) - T.x₀‖ ≤ T.ρ₀) :
    modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2))) ∈
        Metric.closedBall (0 : Euc4) 2 ∧
      modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2))) ∉
        PlaneA := by
  have hρ := T.ρ₀_pos
  have hu1 : 1 / 2 ≤ ‖T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀)‖ := by
    rw [swarmW04C_norm_smul_inv hρ, le_div_iff₀ hρ]; linarith
  have hu2 : ‖T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀)‖ ≤ 1 := by
    rw [swarmW04C_norm_smul_inv hρ, div_le_one hρ]; exact h2
  have hw : ‖(q.2 : Euc 2)‖ ^ 2 ≤ 2 := by
    have := norm_le_one_of_closedD2 q.2
    nlinarith [norm_nonneg (q.2 : Euc 2)]
  exact ⟨(swarmW04C_tube_bounds T.η_pos T.η_small hu1 hu2 hw).1,
    swarmW04C_tube_not_mem_planeA T.η_pos T.η_small hu1 hu2 hw⟩

/-- Where each handle point of the single tubing goes. -/
lemma swarmW04C_single_handle_mem (T : SmoothPipeTubingData D g) (q : StandardHandle) :
    swarmW04CSingleExt T (handleToEuc4 q) ∈
      Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing := by
  by_cases h1 : ‖(q.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀
  · right
    rw [swarmW04C_single_handle_dual T h1]
    exact swarmW04C_dual_mem_range T q
  · push Not at h1
    by_cases h2 : ‖(q.1 : Euc 2) - T.x₀‖ ≤ T.ρ₀
    · left; right
      rw [swarmW04C_single_handle_tube T h1.le h2]
      exact T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le
        ⟨_, (swarmW04C_tube_handle_mem T h1.le h2).1, rfl⟩
    · left; left
      rw [swarmW04C_single_handle_ge T (not_le.mp h2).le]
      exact ⟨q, rfl⟩

/-- **Local injectivity of the single tubing on the handle**, for a thin tube. -/
theorem swarmW04C_single_locInj (T : SmoothPipeTubingData D g)
    (hη : T.η ≤ swarmW04CEtaTube) (p : StandardHandle) :
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => swarmW04CSingleExt T (handleToEuc4 q)) U := by
  have hρ_pos := T.ρ₀_pos
  by_cases h1 : ‖(p.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀
  · have hopen1 : IsOpen {q : StandardHandle | ‖(q.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀} :=
      isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        continuous_const
    let u0 : ClosedD2 := ⟨T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), by
      rw [mem_closedBall_zero_iff, swarmW04C_norm_smul_inv hρ_pos, div_le_one hρ_pos]; linarith⟩
    obtain ⟨U0, hU0_nhds, hU0_inj⟩ := T.dual_loc_inj u0 p.2
    obtain ⟨ε0, hε0_pos, hε0_sub⟩ := Metric.mem_nhds_iff.mp hU0_nhds
    let V : Set StandardHandle := {q : StandardHandle |
      ‖(q.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀ ∧
      dist (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀)) (u0 : Euc 2) < ε0 ∧
      dist (q.2 : Euc 2) (p.2 : Euc 2) < ε0}
    have hV_open : IsOpen V :=
      hopen1.inter ((isOpen_lt (((continuous_subtype_val.comp continuous_fst).sub
        continuous_const).const_smul T.ρ₀⁻¹ |>.dist continuous_const) continuous_const).inter
          (isOpen_lt ((continuous_subtype_val.comp continuous_snd).dist continuous_const)
            continuous_const))
    have hpV : p ∈ V := ⟨h1, by simp [u0, dist_self, hε0_pos], by simp [dist_self, hε0_pos]⟩
    refine ⟨V, hV_open.mem_nhds hpV, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    simp only [swarmW04C_single_handle_inner T hq₁.1, swarmW04C_single_handle_inner T hq₂.1,
      swarmW04CSpherePt, swarmW04CFlip] at hEq
    let a₁ : ClosedD2 × ClosedD2 := (⟨T.ρ₀⁻¹ • ((q₁.1 : Euc 2) - T.x₀), by
      rw [mem_closedBall_zero_iff, swarmW04C_norm_smul_inv hρ_pos, div_le_one hρ_pos]
      linarith [hq₁.1]⟩, q₁.2)
    let a₂ : ClosedD2 × ClosedD2 := (⟨T.ρ₀⁻¹ • ((q₂.1 : Euc 2) - T.x₀), by
      rw [mem_closedBall_zero_iff, swarmW04C_norm_smul_inv hρ_pos, div_le_one hρ_pos]
      linarith [hq₂.1]⟩, q₂.2)
    have ha₁ : a₁ ∈ U0 := hε0_sub (by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq₁.2.1 hq₁.2.2)
    have ha₂ : a₂ ∈ U0 := hε0_sub (by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq₂.2.1 hq₂.2.2)
    have ha_eq : a₁ = a₂ := hU0_inj ha₁ ha₂ hEq
    have h1' := congrArg (fun x : ClosedD2 × ClosedD2 => (x.1 : Euc 2)) ha_eq
    have h2' : q₁.2 = q₂.2 := (Prod.mk.inj ha_eq).2
    have h1_sub : (q₁.1 : Euc 2) - T.x₀ = (q₂.1 : Euc 2) - T.x₀ :=
      smul_right_injective (Euc 2) (inv_ne_zero hρ_pos.ne') h1'
    exact Prod.ext (Subtype.ext (sub_left_inj.mp h1_sub)) h2'
  · push Not at h1
    by_cases h2 : 15 / 16 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖
    · obtain ⟨U0, hU0, hU0_inj⟩ := D.locally_injective p
      have hopen2 : IsOpen {q : StandardHandle | 15 / 16 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖} :=
        isOpen_lt continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
      refine ⟨U0 ∩ {q | 15 / 16 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖},
        Filter.inter_mem hU0 (hopen2.mem_nhds h2), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      simp only [swarmW04C_single_handle_outer T hq₁.2, swarmW04C_single_handle_outer T hq₂.2]
        at hEq
      exact hU0_inj hq₁.1 hq₂.1 hEq
    · push Not at h2
      have hp_in : handleToEuc4 p ∈ {z : Euc4 | 1 / 2 * T.ρ₀ < ‖(euc4ToEuc2Prod z).1 - T.x₀‖ ∧
          ‖(euc4ToEuc2Prod z).1 - T.x₀‖ < T.ρ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
        simp only [mem_ofPred_eq, euc4ToEuc2Prod_handleToEuc4]
        exact ⟨by linarith, by linarith, norm_le_one_of_closedD2 p.2⟩
      obtain ⟨U0, hU0, hU0_inj⟩ := swarmW04C_tube_locInj T.η_pos hη hρ_pos _ hp_in
      let U_mid : Set StandardHandle := {q : StandardHandle |
        1 / 2 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖ ∧ ‖(q.1 : Euc 2) - T.x₀‖ < T.ρ₀}
      have hUmid_open : IsOpen U_mid :=
        (isOpen_lt continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
          (isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
            continuous_const)
      refine ⟨(handleToEuc4 ⁻¹' U0) ∩ U_mid,
        Filter.inter_mem (isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU0)
          (hUmid_open.mem_nhds ⟨by linarith, by linarith⟩),
        fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      simp only [swarmW04C_single_handle_tube T hq₁.2.1.le hq₁.2.2.le,
        swarmW04C_single_handle_tube T hq₂.2.1.le hq₂.2.2.le] at hEq
      have hm_eq := T.pipeChart.scaledEmbed_injOn T.pipe_scale.le
        (swarmW04C_tube_handle_mem T hq₁.2.1.le hq₁.2.2.le).1
        (swarmW04C_tube_handle_mem T hq₂.2.1.le hq₂.2.2.le).1 hEq
      refine isEmbedding_handleToEuc4.injective (hU0_inj hq₁.1 hq₂.1 ?_)
      simpa only [euc4ToEuc2Prod_handleToEuc4] using hm_eq

end SingleHandle

section Multi

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {D : CInfFramedDisc b}
  {J : Type} {g : J → CInfFramedSphere M K}

/-- Pairwise disjointness of the closed tubing balls in the parameter disc. -/
def SwarmW04CBallsDisjoint (T : ∀ j, SmoothPipeTubingData D (g j)) : Prop :=
  Pairwise fun j l => Disjoint (Metric.closedBall (T j).x₀ (T j).ρ₀)
    (Metric.closedBall (T l).x₀ (T l).ρ₀)

open scoped Classical in
/-- **Simultaneous tubing at finitely many points.** Inside the open ball of tubing `j` the map is
the single tubing `j`; elsewhere it is the old disc (with the squash in the normal factor). -/
def swarmW04CMultiExt (T : ∀ j, SmoothPipeTubingData D (g j)) (z : Euc4) : M :=
  if h : ∃ j, swarmW04CRad (T j).x₀ z < (T j).ρ₀ then swarmW04CSingleExt (T h.choose) z
  else swarmW04CDiscSq D z

lemma swarmW04C_rad_unique {T : ∀ j, SmoothPipeTubingData D (g j)}
    (hdisj : SwarmW04CBallsDisjoint T) {j l : J} {z : Euc4}
    (hj : swarmW04CRad (T j).x₀ z ≤ (T j).ρ₀) (hl : swarmW04CRad (T l).x₀ z ≤ (T l).ρ₀) :
    j = l := by
  by_contra hne
  have hzj : (euc4ToEuc2Prod z).1 ∈ Metric.closedBall (T j).x₀ (T j).ρ₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hj
  have hzl : (euc4ToEuc2Prod z).1 ∈ Metric.closedBall (T l).x₀ (T l).ρ₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hl
  exact Set.disjoint_left.mp (hdisj hne) hzj hzl

lemma swarmW04C_multi_eq_single (T : ∀ j, SmoothPipeTubingData D (g j)) (j : J) {z : Euc4}
    (hz : ∀ l, l ≠ j → (T l).ρ₀ ≤ swarmW04CRad (T l).x₀ z) :
    swarmW04CMultiExt T z = swarmW04CSingleExt (T j) z := by
  classical
  unfold swarmW04CMultiExt
  by_cases hex : ∃ j, swarmW04CRad (T j).x₀ z < (T j).ρ₀
  · rw [dite_eq_left hex]
    have hc : hex.choose = j := by
      by_contra hne
      exact absurd hex.choose_spec (not_lt.mpr (hz _ hne))
    rw [hc]
  · rw [dite_eq_right hex]
    push Not at hex
    rw [swarmW04C_single_of_ge (T j) (hex j)]

lemma swarmW04C_multi_eq_disc (T : ∀ j, SmoothPipeTubingData D (g j)) {z : Euc4}
    (hz : ∀ l, (T l).ρ₀ ≤ swarmW04CRad (T l).x₀ z) :
    swarmW04CMultiExt T z = swarmW04CDiscSq D z := by
  classical
  unfold swarmW04CMultiExt
  rw [dite_eq_right]
  push Not
  exact hz

lemma swarmW04C_multi_eq_single_of_le {T : ∀ j, SmoothPipeTubingData D (g j)}
    (hdisj : SwarmW04CBallsDisjoint T) {j : J} {z : Euc4}
    (hz : swarmW04CRad (T j).x₀ z ≤ (T j).ρ₀) :
    swarmW04CMultiExt T z = swarmW04CSingleExt (T j) z :=
  swarmW04C_multi_eq_single T j fun _ hl => le_of_not_gt fun h =>
    hl (swarmW04C_rad_unique hdisj h.le hz)

/-- The simultaneous tubing extension is `C^∞` on all of `Euc4`. -/
theorem swarmW04C_contMDiff_multi [Finite J] {T : ∀ j, SmoothPipeTubingData D (g j)}
    (hdisj : SwarmW04CBallsDisjoint T) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swarmW04CMultiExt T) := by
  intro z
  by_cases hex : ∃ j, swarmW04CRad (T j).x₀ z ≤ (T j).ρ₀
  · obtain ⟨j, hj⟩ := hex
    let V : Set Euc4 := ⋂ l, {q | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ q}
    have hVo : IsOpen V := by
      refine isOpen_iInter_of_finite fun l => ?_
      by_cases hl : l = j
      · have : {q : Euc4 | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ q} = univ := by
          ext q; simp [hl]
        rw [this]; exact isOpen_univ
      · have : {q : Euc4 | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ q} =
            {q | (T l).ρ₀ < swarmW04CRad (T l).x₀ q} := by
          ext q; simp [hl]
        rw [this]; exact isOpen_lt continuous_const (swarmW04C_continuous_rad _)
    have hzV : z ∈ V := by
      refine mem_iInter.mpr fun l => ?_
      by_cases hl : l = j
      · exact Or.inl hl
      · exact Or.inr (lt_of_not_ge fun h => hl (swarmW04C_rad_unique hdisj h hj))
    refine (swarmW04C_contMDiff_single (T j) z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hVo.mem_nhds hzV) fun q hq => ?_)
    refine swarmW04C_multi_eq_single T j fun l hl => ?_
    rcases mem_iInter.mp hq l with h | h
    · exact absurd h hl
    · exact h.le
  · push Not at hex
    let V : Set Euc4 := ⋂ l, {q | (T l).ρ₀ < swarmW04CRad (T l).x₀ q}
    have hVo : IsOpen V :=
      isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (swarmW04C_continuous_rad _)
    have hzV : z ∈ V := mem_iInter.mpr fun l => hex l
    exact (swarmW04C_contMDiff_discSq D z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hVo.mem_nhds hzV) fun q hq =>
        swarmW04C_multi_eq_disc T fun l => (mem_iInter.mp hq l).le)

lemma swarmW04C_multi_handle_outside (T : ∀ j, SmoothPipeTubingData D (g j)) {q : StandardHandle}
    (hq : ∀ l, (T l).ρ₀ ≤ ‖(q.1 : Euc 2) - (T l).x₀‖) :
    swarmW04CMultiExt T (handleToEuc4 q) = D.framing q := by
  rw [swarmW04C_multi_eq_disc T fun l => by rw [swarmW04C_rad_handle]; exact hq l,
    swarmW04C_discSq_handle]

lemma swarmW04C_multi_handle_mem (T : ∀ j, SmoothPipeTubingData D (g j)) (q : StandardHandle) :
    swarmW04CMultiExt T (handleToEuc4 q) ∈
      Set.range D.framing ∪ (⋃ j, (T j).pipeChart.imgBall) ∪ ⋃ j, Set.range (g j).framing := by
  classical
  by_cases hex : ∃ j, swarmW04CRad (T j).x₀ (handleToEuc4 q) < (T j).ρ₀
  · have hm : swarmW04CMultiExt T (handleToEuc4 q) =
        swarmW04CSingleExt (T hex.choose) (handleToEuc4 q) := by
      unfold swarmW04CMultiExt; rw [dite_eq_left hex]
    rw [hm]
    rcases swarmW04C_single_handle_mem (T hex.choose) q with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, h⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨_, h⟩)
  · push Not at hex
    rw [swarmW04C_multi_eq_disc T hex, swarmW04C_discSq_handle]
    exact Or.inl (Or.inl ⟨q, rfl⟩)

theorem swarmW04C_multi_locInj [Finite J] {T : ∀ j, SmoothPipeTubingData D (g j)}
    (hdisj : SwarmW04CBallsDisjoint T) (hη : ∀ j, (T j).η ≤ swarmW04CEtaTube)
    (p : StandardHandle) :
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => swarmW04CMultiExt T (handleToEuc4 q)) U := by
  have hcont : ∀ l, Continuous fun q : StandardHandle => swarmW04CRad (T l).x₀ (handleToEuc4 q) :=
    fun l => (swarmW04C_continuous_rad _).comp isEmbedding_handleToEuc4.continuous
  by_cases hex : ∃ j, swarmW04CRad (T j).x₀ (handleToEuc4 p) ≤ (T j).ρ₀
  · obtain ⟨j, hj⟩ := hex
    let V : Set StandardHandle :=
      ⋂ l, {q | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ (handleToEuc4 q)}
    have hVo : IsOpen V := by
      refine isOpen_iInter_of_finite fun l => ?_
      by_cases hl : l = j
      · have : {q : StandardHandle | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ (handleToEuc4 q)} =
            univ := by ext q; simp [hl]
        rw [this]; exact isOpen_univ
      · have : {q : StandardHandle | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ (handleToEuc4 q)} =
            {q | (T l).ρ₀ < swarmW04CRad (T l).x₀ (handleToEuc4 q)} := by ext q; simp [hl]
        rw [this]; exact isOpen_lt continuous_const (hcont l)
    have hpV : p ∈ V := by
      refine mem_iInter.mpr fun l => ?_
      by_cases hl : l = j
      · exact Or.inl hl
      · exact Or.inr (lt_of_not_ge fun h => hl (swarmW04C_rad_unique hdisj h hj))
    obtain ⟨U, hU, hUinj⟩ := swarmW04C_single_locInj (T j) (hη j) p
    have hval : ∀ q ∈ V, swarmW04CMultiExt T (handleToEuc4 q) =
        swarmW04CSingleExt (T j) (handleToEuc4 q) := fun q hq =>
      swarmW04C_multi_eq_single T j fun l hl => by
        rcases mem_iInter.mp hq l with h | h
        · exact absurd h hl
        · exact h.le
    refine ⟨U ∩ V, Filter.inter_mem hU (hVo.mem_nhds hpV), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    simp only [hval q₁ hq₁.2, hval q₂ hq₂.2] at hEq
    exact hUinj hq₁.1 hq₂.1 hEq
  · push Not at hex
    let V : Set StandardHandle := ⋂ l, {q | (T l).ρ₀ < swarmW04CRad (T l).x₀ (handleToEuc4 q)}
    have hVo : IsOpen V :=
      isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (hcont l)
    have hpV : p ∈ V := mem_iInter.mpr fun l => hex l
    obtain ⟨U, hU, hUinj⟩ := D.locally_injective p
    have hval : ∀ q ∈ V, swarmW04CMultiExt T (handleToEuc4 q) = D.framing q := fun q hq => by
      rw [swarmW04C_multi_eq_disc T fun l => (mem_iInter.mp hq l).le, swarmW04C_discSq_handle]
    refine ⟨U ∩ V, Filter.inter_mem hU (hVo.mem_nhds hpV), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    simp only [hval q₁ hq₁.2, hval q₂ hq₂.2] at hEq
    exact hUinj hq₁.1 hq₂.1 hEq

/-- **The simultaneously tubed disc.** For finitely many thin tubings with pairwise disjoint closed
balls, all relative to the SAME disc `D`. Its `extMap` is `swarmW04CMultiExt T` by definition. -/
def swarmW04CMultiTube [Finite J] (T : ∀ j, SmoothPipeTubingData D (g j))
    (hdisj : SwarmW04CBallsDisjoint T) (hη : ∀ j, (T j).η ≤ swarmW04CEtaTube) :
    CInfFramedDisc b where
  framing := ⟨fun p => swarmW04CMultiExt T (handleToEuc4 p),
    (swarmW04C_contMDiff_multi hdisj).continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    have hout : ∀ l, (T l).ρ₀ ≤ ‖(p.1.1 : Euc 2) - (T l).x₀‖ := by
      intro l
      by_contra hlt; push Not at hlt
      have hmem : (p.1.1 : Euc 2) ∈ OpenD2 :=
        (T l).ball_in_open (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le)
      have h1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hmem
      have h2 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      linarith
    exact (swarmW04C_multi_handle_outside T hout).trans (D.agrees_boundary p)
  disjoint_K := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hK
    rcases swarmW04C_multi_handle_mem T q with (h | h) | h
    · exact Set.disjoint_left.mp D.disjoint_K h hK
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (T j).pipeChart.disjoint_K hj hK
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (g j).disjoint_K hj hK
  locally_injective := swarmW04C_multi_locInj hdisj hη
  extMap := swarmW04CMultiExt T
  contMDiff_extMap := swarmW04C_contMDiff_multi hdisj
  extMap_eq := fun _ => rfl

variable [Finite J] {T : ∀ j, SmoothPipeTubingData D (g j)}
  {hdisj : SwarmW04CBallsDisjoint T} {hη : ∀ j, (T j).η ≤ swarmW04CEtaTube}

theorem swarmW04CMultiTube_extMap :
    (swarmW04CMultiTube T hdisj hη).extMap = swarmW04CMultiExt T := rfl

/-- Off the tubing balls the framing is unchanged. -/
theorem swarmW04CMultiTube_framing_outside {p : StandardHandle}
    (hp : ∀ l, (T l).ρ₀ ≤ ‖(p.1 : Euc 2) - (T l).x₀‖) :
    (swarmW04CMultiTube T hdisj hη).framing p = D.framing p :=
  swarmW04C_multi_handle_outside T hp

/-- Off the tubing balls the extension is the old extension after the squash of the normal
factor; on the handle (`‖w‖ ≤ 1`) it is exactly the old extension. -/
theorem swarmW04CMultiTube_extMap_outside {z : Euc4}
    (hz : ∀ l, (T l).ρ₀ ≤ swarmW04CRad (T l).x₀ z) :
    (swarmW04CMultiTube T hdisj hη).extMap z =
      D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW04CSq (euc4ToEuc2Prod z).2)) :=
  swarmW04C_multi_eq_disc T hz

theorem swarmW04CMultiTube_extMap_outside_handle {z : Euc4}
    (hz : ∀ l, (T l).ρ₀ ≤ swarmW04CRad (T l).x₀ z) (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    (swarmW04CMultiTube T hdisj hη).extMap z = D.extMap z := by
  rw [swarmW04CMultiTube_extMap_outside hz, swarmW04C_sq_eq hw, Prod.mk.eta,
    euc2ProdToEuc4_euc4ToEuc2Prod]

/-- On the closed tube annulus of tubing `j` the framing is the framed tube in the pipe chart. -/
theorem swarmW04CMultiTube_framing_tube (j : J) {p : StandardHandle}
    (h1 : 1 / 2 * (T j).ρ₀ ≤ ‖(p.1 : Euc 2) - (T j).x₀‖) (h2 : ‖(p.1 : Euc 2) - (T j).x₀‖ ≤ (T j).ρ₀) :
    (swarmW04CMultiTube T hdisj hη).framing p =
      (T j).pipeChart.scaledEmbed (modelFramedTube4D (T j).η
        (euc2ProdToEuc4 ((T j).ρ₀⁻¹ • ((p.1 : Euc 2) - (T j).x₀), (p.2 : Euc 2)))) := by
  change swarmW04CMultiExt T (handleToEuc4 p) = _
  rw [swarmW04C_multi_eq_single_of_le hdisj (by rw [swarmW04C_rad_handle]; exact h2),
    swarmW04C_single_handle_tube (T j) h1 h2]

/-- On the inner disc of tubing `j` the framing is the punctured dual sphere `g j`. -/
theorem swarmW04CMultiTube_framing_dual (j : J) {p : StandardHandle}
    (h : ‖(p.1 : Euc 2) - (T j).x₀‖ ≤ 1 / 2 * (T j).ρ₀) :
    (swarmW04CMultiTube T hdisj hη).framing p =
      (g j).extMap (swarmW04CSpherePt (T j) (p.1 : Euc 2), swarmW04CFlip (p.2 : Euc 2)) := by
  have hρ := (T j).ρ₀_pos
  change swarmW04CMultiExt T (handleToEuc4 p) = _
  rw [swarmW04C_multi_eq_single_of_le hdisj (by rw [swarmW04C_rad_handle]; linarith),
    swarmW04C_single_handle_dual (T j) h]

/-- The thickened image lies in the old disc, the pipe chart balls and the dual spheres. -/
theorem swarmW04CMultiTube_range_subset :
    Set.range (swarmW04CMultiTube T hdisj hη).framing ⊆
      Set.range D.framing ∪ (⋃ j, (T j).pipeChart.imgBall) ∪ ⋃ j, Set.range (g j).framing := by
  rintro _ ⟨q, rfl⟩
  exact swarmW04C_multi_handle_mem T q

/-- **Avoidance.** Let `F` be any set. Suppose that
- off the tubing balls, the old thickened disc misses `F`;
- each pipe chart is clean: inside its radius-2 ball, `F` lies on the pipe axis `PlaneA`;
- the parts of the dual spheres used on the inner discs miss `F`.

Then the whole thickened tubed disc misses `F`. In the Whitney application `F` is the union of the
`F'` cores: every intersection point of the disc with `F'_i` gets its own tubing, and the dual
sphere of `F'_i` is used with its unique intersection point cut out. -/
theorem swarmW04CMultiTube_disjoint {F : Set M}
    (hout : ∀ p : StandardHandle, (∀ l, (T l).ρ₀ ≤ ‖(p.1 : Euc 2) - (T l).x₀‖) →
      D.framing p ∉ F)
    (hpipe : ∀ j, F ∩ (T j).pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      (T j).pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2))
    (hdual : ∀ j (p : StandardHandle), ‖(p.1 : Euc 2) - (T j).x₀‖ ≤ 1 / 2 * (T j).ρ₀ →
      (g j).extMap (swarmW04CSpherePt (T j) (p.1 : Euc 2), swarmW04CFlip (p.2 : Euc 2)) ∉ F) :
    Disjoint (Set.range (swarmW04CMultiTube T hdisj hη).framing) F := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hF
  by_cases hex : ∃ j, ‖(p.1 : Euc 2) - (T j).x₀‖ ≤ (T j).ρ₀
  · obtain ⟨j, hj⟩ := hex
    by_cases hd : ‖(p.1 : Euc 2) - (T j).x₀‖ ≤ 1 / 2 * (T j).ρ₀
    · rw [swarmW04CMultiTube_framing_dual j hd] at hF
      exact hdual j p hd hF
    · push Not at hd
      rw [swarmW04CMultiTube_framing_tube j hd.le hj] at hF
      have hmem := swarmW04C_tube_handle_mem (T j) hd.le hj
      obtain ⟨a, ⟨haA, ha2⟩, hae⟩ := hpipe j ⟨hF, _, hmem.1, rfl⟩
      have := (T j).pipeChart.scaledEmbed_injOn (T j).pipe_scale.le ha2 hmem.1 hae
      exact hmem.2 (this ▸ haA)
  · push Not at hex
    rw [swarmW04CMultiTube_framing_outside fun l => (hex l).le] at hF
    exact hout p (fun l => (hex l).le) hF

end Multi

section Reobstacle

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Move a smooth framed disc to a framed boundary with the same map and a larger obstacle, once
the thickened disc is known to miss the larger obstacle. This is how a disc tubed with respect to
a small obstacle (which the dual spheres avoid) becomes a disc for the full Whitney obstacle. -/
def swarmW04CReobstacle {K L : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (b' : FramedDiskBoundary M L) (hmap : ∀ p, b'.map p = b.map p)
    (hL : Disjoint (Set.range D.framing) L) : CInfFramedDisc b' where
  framing := D.framing
  agrees_boundary := fun p => (D.agrees_boundary p).trans (hmap p).symm
  disjoint_K := hL
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

theorem swarmW04CReobstacle_framing {K L : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (b' : FramedDiskBoundary M L) (hmap : ∀ p, b'.map p = b.map p)
    (hL : Disjoint (Set.range D.framing) L) :
    (swarmW04CReobstacle D b' hmap hL).framing = D.framing := rfl

theorem swarmW04CReobstacle_extMap {K L : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (b' : FramedDiskBoundary M L) (hmap : ∀ p, b'.map p = b.map p)
    (hL : Disjoint (Set.range D.framing) L) :
    (swarmW04CReobstacle D b' hmap hL).extMap = D.extMap := rfl

end Reobstacle

section SingleCorollary

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

/-- **Unconditional producer of `PreparedFramedPipeReplacement`** for every thin tubing datum:
the hypothesis `hTube_loc_inj` of the library tubing theorem is discharged by
`swarmW04C_tube_locInj`. -/
theorem swarmW04C_exists_preparedFramedPipeReplacement (D : CInfFramedDisc b)
    (g : CInfFramedSphere M K) (T : SmoothPipeTubingData D g) (hη : T.η ≤ swarmW04CEtaTube) :
    ∃ D' : CInfFramedDisc b, PreparedFramedPipeReplacement D D' g ∧
      Set.range D'.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing ∧
      (∀ z : Euc4, T.ρ₀ ≤ swarmW04CRad T.x₀ z → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        D'.extMap z = D.extMap z) := by
  let gU : Unit → CInfFramedSphere M K := fun _ => g
  let TU : ∀ j, SmoothPipeTubingData D (gU j) := fun _ => T
  have hdisj : SwarmW04CBallsDisjoint TU := fun j l hne => absurd (Subsingleton.elim j l) hne
  have hηU : ∀ j, (TU j).η ≤ swarmW04CEtaTube := fun _ => hη
  refine ⟨swarmW04CMultiTube TU hdisj hηU, ⟨T, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    exact swarmW04CMultiTube_framing_outside fun _ => hp
  · intro p h1 h2
    exact swarmW04CMultiTube_framing_tube (T := TU) () h1.le h2.le
  · intro p hp
    exact swarmW04CMultiTube_framing_dual (T := TU) () hp
  · intro y hy
    rcases swarmW04CMultiTube_range_subset hy with (h | h) | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inl (Or.inr hj)
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inr hj
  · intro z hz hw
    exact swarmW04CMultiTube_extMap_outside_handle (T := TU) (fun _ => hz) hw

end SingleCorollary

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04C_tube_locInj
#print axioms Poincare4DModern.Core.swarmW04C_tube_not_mem_planeA
#print axioms Poincare4DModern.Core.swarmW04C_contMDiff_single
#print axioms Poincare4DModern.Core.swarmW04C_single_locInj
#print axioms Poincare4DModern.Core.swarmW04C_contMDiff_multi
#print axioms Poincare4DModern.Core.swarmW04C_multi_locInj
#print axioms Poincare4DModern.Core.swarmW04CMultiTube
#print axioms Poincare4DModern.Core.swarmW04CMultiTube_framing_outside
#print axioms Poincare4DModern.Core.swarmW04CMultiTube_extMap_outside_handle
#print axioms Poincare4DModern.Core.swarmW04CMultiTube_framing_tube
#print axioms Poincare4DModern.Core.swarmW04CMultiTube_framing_dual
#print axioms Poincare4DModern.Core.swarmW04CMultiTube_range_subset
#print axioms Poincare4DModern.Core.swarmW04CMultiTube_disjoint
#print axioms Poincare4DModern.Core.swarmW04CReobstacle
#print axioms Poincare4DModern.Core.swarmW04C_exists_preparedFramedPipeReplacement
