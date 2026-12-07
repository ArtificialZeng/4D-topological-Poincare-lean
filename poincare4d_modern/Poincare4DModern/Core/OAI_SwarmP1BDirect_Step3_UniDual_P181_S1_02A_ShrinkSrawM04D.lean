import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1_Stage2ThinAndPolarCollar4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_15_PrivateDomainPreparation4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_01_ProtectedStage2_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_12_ThinPrecontractData4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_17_LocalStage12Guard4D
import Batteries.Tactic.OpenPrivate

/-!
# Prop. 18.1 Step 1 — Equator-Slide Thinning of `P0.S_raw` Off `S0.D_parent`
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_S1_02A_ShrinkSrawM04D`)

Closes the exact `cdxS1_source_guard_subdomains` prerequisite for arbitrary `(S0, P0)`:
for ANY `S : P1BStep3Stage2DualSphere T6 dec i₁` and ANY closed set `K_avoid : Set M`
disjoint from `range S.F_patch.core`:
1. Normal-thins `S.F_patch` off `K_avoid` via `p1bStep3_uniEng_stage2DualSphere_thinFpatch`;
2. Radially pushes all finitely many double points of `S.Δ0` into `{‖u‖ < 1/2}` via the
   explicit `C^∞` orientation-preserving diffeomorphism
   `ψ_a(u) = (√(1 + a) / √(1 + a * ‖u‖^2)) • u` (fixing `S¹` pointwise), normal-thins
   `(Δ_reparam, M0)` to collar-injective thickness `ρ_v'`, and slides the equator `b_m`
   inward along the embedded meridian disk `M0` to an arbitrarily tiny radius `r_tiny ∈ (0, 1/4)`
   via `glueSmooth4DAlongSeamWithInner_injOn`, producing `S' : P1BStep3Stage2DualSphere T6 dec i₁`
   with `S'.closedCarrier ⊆ S.closedCarrier`, `S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier`, and
   **`Disjoint S'.mvfClosedCarrier K_avoid`**!
3. Corollary **`p1bStep3_uniDual_s1_thin_P0_avoid_parents`**: upgrades `cdxUltra3A_thin_precontractData`
   so `P0_tiny` simultaneously avoids all far Stage-2 handle tori AND satisfies
   `∀ k j, Disjoint (S0.D_parent k j '' zeroSlice closedUnitDisk) (cdxS1_protectedDomain P0_tiny k)`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cinfFramedDisc_of_global_smooth_l4 from
  Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section ShrinkSrawM0

/-! ## Section 1 — Explicit `C^∞` Radial Disc Expansion `ψ_a` & Annulus Reparametrization -/

private def s1_02a_radExpand (a : ℝ) (u : Euc2) : Euc2 :=
  (Real.sqrt (1 + a) / Real.sqrt (1 + a * ‖u‖ ^ 2)) • u

private def s1_02a_radExpandInv (a : ℝ) (w : Euc2) : Euc2 :=
  (1 / Real.sqrt (1 + a * (1 - ‖w‖ ^ 2))) • w

private lemma s1_02a_radExpand_contDiff {a : ℝ} (ha : 0 ≤ a) :
    ContDiff ℝ ∞ (s1_02a_radExpand a) := by
  have hden : ContDiff ℝ ∞ (fun u : Euc2 => Real.sqrt (1 + a * ‖u‖ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      (Real.contDiffAt_sqrt (by positivity : (1 + a * ‖u‖ ^ 2 : ℝ) ≠ 0)).comp u
        (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  exact (contDiff_const.div hden (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')).smul contDiff_id

private lemma s1_02a_radExpand_norm_sq {a : ℝ} (ha : 0 ≤ a) (u : Euc2) :
    ‖s1_02a_radExpand a u‖ ^ 2 = (1 + a) * ‖u‖ ^ 2 / (1 + a * ‖u‖ ^ 2) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + a * ‖u‖ ^ 2 := by positivity
  unfold s1_02a_radExpand
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, div_mul_eq_mul_div]

private lemma s1_02a_radExpand_eq_self {a : ℝ} (ha : 0 ≤ a) {u : Euc2} (hu : ‖u‖ = 1) :
    s1_02a_radExpand a u = u := by
  unfold s1_02a_radExpand
  rw [hu, one_pow, mul_one, div_self (Real.sqrt_pos.mpr (by linarith)).ne', one_smul]

private lemma s1_02a_radExpand_norm_lt_one {a : ℝ} (ha : 0 ≤ a) {u : Euc2} (hu : ‖u‖ < 1) :
    ‖s1_02a_radExpand a u‖ < 1 := by
  have hsq : ‖s1_02a_radExpand a u‖ ^ 2 < 1 := by
    rw [s1_02a_radExpand_norm_sq ha u, div_lt_one (by positivity)]
    have hlt : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    nlinarith
  nlinarith [norm_nonneg (s1_02a_radExpand a u)]

private lemma s1_02a_radExpand_norm_le_one {a : ℝ} (ha : 0 ≤ a) {u : Euc2} (hu : ‖u‖ ≤ 1) :
    ‖s1_02a_radExpand a u‖ ≤ 1 := by
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact (s1_02a_radExpand_norm_lt_one ha hlt).le
  · rw [s1_02a_radExpand_eq_self ha heq, heq]

private lemma s1_02a_radExpand_inv_left {a : ℝ} (ha : 0 ≤ a) (u : Euc2) :
    s1_02a_radExpandInv a (s1_02a_radExpand a u) = u := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + a * ‖u‖ ^ 2 := by positivity
  have hsub : 1 + a * (1 - ‖s1_02a_radExpand a u‖ ^ 2) = (1 + a) / (1 + a * ‖u‖ ^ 2) := by
    rw [s1_02a_radExpand_norm_sq ha u]; field_simp [h2.ne']; ring
  unfold s1_02a_radExpandInv s1_02a_radExpand
  rw [hsub, Real.sqrt_div h1.le, smul_smul]
  have hs1 : Real.sqrt (1 + a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (1 + a * ‖u‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hmul : 1 / (Real.sqrt (1 + a) / Real.sqrt (1 + a * ‖u‖ ^ 2)) *
      (Real.sqrt (1 + a) / Real.sqrt (1 + a * ‖u‖ ^ 2)) = 1 := by
    field_simp [hs1, hs2]
  rw [hmul, one_smul]

private lemma s1_02a_radExpand_inv_right {a : ℝ} (ha : 0 ≤ a) {w : Euc2} (hw : 0 < 1 + a * (1 - ‖w‖ ^ 2)) :
    s1_02a_radExpand a (s1_02a_radExpandInv a w) = w := by
  have h1 : 0 < 1 + a := by linarith
  have hnsq : ‖s1_02a_radExpandInv a w‖ ^ 2 = ‖w‖ ^ 2 / (1 + a * (1 - ‖w‖ ^ 2)) := by
    unfold s1_02a_radExpandInv
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)),
      mul_pow, div_pow, one_pow, Real.sq_sqrt hw.le, one_div, inv_mul_eq_div]
  have hden : 1 + a * ‖s1_02a_radExpandInv a w‖ ^ 2 = (1 + a) / (1 + a * (1 - ‖w‖ ^ 2)) := by
    rw [hnsq]; field_simp [hw.ne']; ring
  unfold s1_02a_radExpand s1_02a_radExpandInv
  rw [hden, Real.sqrt_div h1.le, smul_smul]
  have hs1 : Real.sqrt (1 + a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsw : Real.sqrt (1 + a * (1 - ‖w‖ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hmul : Real.sqrt (1 + a) / (Real.sqrt (1 + a) / Real.sqrt (1 + a * (1 - ‖w‖ ^ 2))) *
      (1 / Real.sqrt (1 + a * (1 - ‖w‖ ^ 2))) = 1 := by
    field_simp [hs1, hsw]
  rw [hmul, one_smul]

private lemma s1_02a_radExpandInv_contDiffAt {a : ℝ} (ha : 0 ≤ a) {w : Euc2}
    (hw : 0 < 1 + a * (1 - ‖w‖ ^ 2)) :
    ContDiffAt ℝ ∞ (s1_02a_radExpandInv a) w := by
  have hden : ContDiffAt ℝ ∞ (fun x : Euc2 => Real.sqrt (1 + a * (1 - ‖x‖ ^ 2))) w :=
    (Real.contDiffAt_sqrt hw.ne').comp w
      (contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))).contDiffAt
  exact (contDiffAt_const.div hden (Real.sqrt_pos.mpr hw).ne').smul contDiffAt_id

private lemma s1_02a_radExpand_bij_fderiv {a : ℝ} (ha : 0 ≤ a) (u : Euc2) :
    Function.Bijective (fderiv ℝ (s1_02a_radExpand a) u) := by
  have hpos : 0 < 1 + a * (1 - ‖s1_02a_radExpand a u‖ ^ 2) := by
    rw [s1_02a_radExpand_norm_sq ha u]
    have h2 : 0 < 1 + a * ‖u‖ ^ 2 := by positivity
    have : 1 + a * (1 - (1 + a) * ‖u‖ ^ 2 / (1 + a * ‖u‖ ^ 2)) = (1 + a) / (1 + a * ‖u‖ ^ 2) := by
      field_simp [h2.ne']; ring
    rw [this]; positivity
  have hd1 := ((s1_02a_radExpand_contDiff ha).differentiable (by simp) u)
  have hd2 := (s1_02a_radExpandInv_contDiffAt ha hpos).differentiableAt (by simp)
  have hLR : (fderiv ℝ (s1_02a_radExpandInv a) (s1_02a_radExpand a u)).comp
      (fderiv ℝ (s1_02a_radExpand a) u) = ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp u hd2 hd1,
      show s1_02a_radExpandInv a ∘ s1_02a_radExpand a = id from funext (s1_02a_radExpand_inv_left ha),
      fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (s1_02a_radExpand a) u) := fun x y hxy => by
    have hx := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L x) hLR
    have hy := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L y) hLR
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma s1_02a_radExpand_det_pos {a : ℝ} (ha : 0 ≤ a) (u : Euc2) :
    0 < LinearMap.det (fderiv ℝ (s1_02a_radExpand a) u).toLinearMap := by
  -- Homotopy `t ∈ [0, 1] ↦ det (fderiv (s1_02a_radExpand a) (t • u))` is continuous, nonzero, and positive at `0`!
  let g : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ (s1_02a_radExpand a) (t • u)).toLinearMap
  have hg_cont : Continuous g := by
    have hfd : Continuous (fun x : Euc2 => fderiv ℝ (s1_02a_radExpand a) x) :=
      (s1_02a_radExpand_contDiff ha).continuous_fderiv (by simp)
    have hlin : Continuous (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.det L.toLinearMap) := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hEq : (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.det L.toLinearMap) =
          fun L => Matrix.det (LinearMap.toMatrix b b L.toLinearMap) :=
        funext fun L => (LinearMap.det_toMatrix b L.toLinearMap).symm
      rw [hEq]
      refine continuous_finset_sum _ fun σ _ => continuous_const.mul (continuous_finset_prod _ fun i _ => ?_)
      have hEnt : (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.toMatrix b b L.toLinearMap (σ i) i) =
          fun L => (L (b i)) (σ i) := by
        funext L; simp [LinearMap.toMatrix_apply, b]
      rw [hEnt]
      exact (EuclideanSpace.proj (σ i)).continuous.comp ((ContinuousLinearMap.apply ℝ Euc2 (b i)).continuous)
    exact hlin.comp (hfd.comp (continuous_id.smul continuous_const))
  have hg_ne : ∀ t : ℝ, g t ≠ 0 := fun t => by
    have hbij := s1_02a_radExpand_bij_fderiv ha (t • u)
    exact LinearMap.isUnit_det_of_left_inverse
      (LinearEquiv.ofBijective (fderiv ℝ (s1_02a_radExpand a) (t • u)).toLinearMap hbij).symm.toLinearMap
      (by ext x; exact (LinearEquiv.ofBijective _ hbij).symm_apply_apply x) |>.ne_zero
  have hg0 : 0 < g 0 := by
    have hfd0 : HasFDerivAt (s1_02a_radExpand a) (Real.sqrt (1 + a) • ContinuousLinearMap.id ℝ Euc2) 0 := by
      have hsc : HasFDerivAt (fun x : Euc2 => Real.sqrt (1 + a) / Real.sqrt (1 + a * ‖x‖ ^ 2)) 0 0 := by
        have hnsq : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2) 0 (0 : Euc2) := by
          have := hasFDerivAt_norm_sq (0 : Euc2)
          simpa using this
        have h1 : HasFDerivAt (fun x : Euc2 => 1 + a * ‖x‖ ^ 2) 0 0 := by
          simpa using (hasFDerivAt_const (1 : ℝ) (0 : Euc2)).add (hnsq.const_mul a)
        have h2 := ((Real.contDiffAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)).differentiableAt (by simp)).hasFDerivAt.comp
          (0 : Euc2) (by simpa using h1)
        have h3 := (hasFDerivAt_const (Real.sqrt (1 + a)) (0 : Euc2)).div h2 (by simp)
        simpa using h3
      have hmul := hsc.smul (hasFDerivAt_id (0 : Euc2))
      simpa [s1_02a_radExpand] using hmul
    change 0 < LinearMap.det (fderiv ℝ (s1_02a_radExpand a) ((0 : ℝ) • u)).toLinearMap
    rw [zero_smul, hfd0.fderiv]
    have hEq : (Real.sqrt (1 + a) • ContinuousLinearMap.id ℝ Euc2).toLinearMap =
        Real.sqrt (1 + a) • LinearMap.id := rfl
    rw [hEq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      Real.sq_sqrt (by linarith)]
    linarith
  by_contra hle; push Not at hle
  have hlt : g 1 < 0 := lt_of_le_of_ne hle (hg_ne 1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hlt.le, hg0.le⟩
  obtain ⟨t, _, hgt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn h0_mem
  exact hg_ne t hgt

private lemma s1_02a_radExpand_half_ge {r_dp : ℝ} (hr0 : 0 ≤ r_dp) (hr1 : r_dp < 1) :
    let a : ℝ := 4 / (1 - r_dp ^ 2)
    0 ≤ a ∧ ∀ u : Euc2, 1 / 2 ≤ ‖u‖ → r_dp < ‖s1_02a_radExpand a u‖ := by
  have hden : 0 < 1 - r_dp ^ 2 := by nlinarith
  refine ⟨by positivity, fun u hu => ?_⟩
  have hsq : r_dp ^ 2 < ‖s1_02a_radExpand (4 / (1 - r_dp ^ 2)) u‖ ^ 2 := by
    rw [s1_02a_radExpand_norm_sq (by positivity) u]
    have hu2 : 1 / 4 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hpos2 : 0 < 1 + (4 / (1 - r_dp ^ 2)) * ‖u‖ ^ 2 := by positivity
    rw [lt_div_iff₀ hpos2]
    have hmul : (1 - r_dp ^ 2) * (r_dp ^ 2 * (1 + 4 / (1 - r_dp ^ 2) * ‖u‖ ^ 2)) <
        (1 - r_dp ^ 2) * ((1 + 4 / (1 - r_dp ^ 2)) * ‖u‖ ^ 2) := by
      have h1 : (1 - r_dp ^ 2) * (4 / (1 - r_dp ^ 2)) = 4 := mul_div_cancel₀ 4 hden.ne'
      have hL : (1 - r_dp ^ 2) * (r_dp ^ 2 * (1 + 4 / (1 - r_dp ^ 2) * ‖u‖ ^ 2)) =
          r_dp ^ 2 * (1 - r_dp ^ 2) + 4 * r_dp ^ 2 * ‖u‖ ^ 2 := by
        calc _ = r_dp ^ 2 * ((1 - r_dp ^ 2) + ((1 - r_dp ^ 2) * (4 / (1 - r_dp ^ 2))) * ‖u‖ ^ 2) := by ring
          _ = _ := by rw [h1]; ring
      have hR : (1 - r_dp ^ 2) * ((1 + 4 / (1 - r_dp ^ 2)) * ‖u‖ ^ 2) =
          (1 - r_dp ^ 2) * ‖u‖ ^ 2 + 4 * ‖u‖ ^ 2 := by
        calc _ = ((1 - r_dp ^ 2) + (1 - r_dp ^ 2) * (4 / (1 - r_dp ^ 2))) * ‖u‖ ^ 2 := by ring
          _ = _ := by rw [h1]; ring
      rw [hL, hR]
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hden.le
  nlinarith [norm_nonneg (s1_02a_radExpand (4 / (1 - r_dp ^ 2)) u)]

/-! ### Explicit radial annulus diffeomorphism `[1, 3/2] → [r_tiny, 1]` -/

private def s1_02a_annMap (r_tiny : ℝ) (u : Euc2) : Euc2 :=
  ((1 - 2 * (1 - r_tiny) * (‖u‖ - 1)) / ‖u‖) • u

private def s1_02a_annMapInv (r_tiny : ℝ) (w : Euc2) : Euc2 :=
  ((1 + (1 - ‖w‖) / (2 * (1 - r_tiny))) / ‖w‖) • w

private lemma s1_02a_contDiffAt_norm_euc2 {u : Euc2} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Euc2 => ‖x‖) u := by
  have hsq : ContDiffAt ℝ ∞ (fun x : Euc2 => Real.sqrt (‖x‖ ^ 2)) u :=
    (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))).comp u (contDiff_norm_sq ℝ).contDiffAt
  exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)

private lemma s1_02a_annMap_contDiffAt {r_tiny : ℝ} {u : Euc2} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (s1_02a_annMap r_tiny) u := by
  have hn := s1_02a_contDiffAt_norm_euc2 hu
  exact ((contDiffAt_const.sub (contDiffAt_const.mul (hn.sub contDiffAt_const))).div
    hn (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id

private lemma s1_02a_annMapInv_contDiffAt {r_tiny : ℝ} {w : Euc2} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (s1_02a_annMapInv r_tiny) w := by
  have hn := s1_02a_contDiffAt_norm_euc2 hw
  exact ((contDiffAt_const.add ((contDiffAt_const.sub hn).div_const _)).div
    hn (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id

private lemma s1_02a_annMap_norm {r_tiny : ℝ} {u : Euc2} (hu : u ≠ 0)
    (hpos : 0 < 1 - 2 * (1 - r_tiny) * (‖u‖ - 1)) :
    ‖s1_02a_annMap r_tiny u‖ = 1 - 2 * (1 - r_tiny) * (‖u‖ - 1) := by
  unfold s1_02a_annMap
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le (norm_nonneg u)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

private lemma s1_02a_annMap_inv_left {r_tiny : ℝ} (hr1 : r_tiny < 1) {u : Euc2} (hu : u ≠ 0)
    (hpos : 0 < 1 - 2 * (1 - r_tiny) * (‖u‖ - 1)) :
    s1_02a_annMapInv r_tiny (s1_02a_annMap r_tiny u) = u := by
  have h1r : 2 * (1 - r_tiny) ≠ 0 := by linarith
  have hnorm := s1_02a_annMap_norm hu hpos
  unfold s1_02a_annMapInv
  rw [hnorm]
  unfold s1_02a_annMap
  rw [smul_smul]
  have hcoef : (1 + (1 - (1 - 2 * (1 - r_tiny) * (‖u‖ - 1))) / (2 * (1 - r_tiny))) /
      (1 - 2 * (1 - r_tiny) * (‖u‖ - 1)) * ((1 - 2 * (1 - r_tiny) * (‖u‖ - 1)) / ‖u‖) = 1 := by
    field_simp [h1r, hpos.ne', norm_ne_zero_iff.mpr hu]; ring
  rw [hcoef, one_smul]

private lemma s1_02a_annMap_bij_fderiv {r_tiny : ℝ} (hr1 : r_tiny < 1) {u : Euc2} (hu : u ≠ 0)
    (hpos : 0 < 1 - 2 * (1 - r_tiny) * (‖u‖ - 1)) :
    Function.Bijective (fderiv ℝ (s1_02a_annMap r_tiny) u) := by
  have hne_img : s1_02a_annMap r_tiny u ≠ 0 := by
    rw [← norm_pos_iff, s1_02a_annMap_norm hu hpos]; exact hpos
  have hd1 := (s1_02a_annMap_contDiffAt (r_tiny := r_tiny) hu).differentiableAt (by simp)
  have hd2 := (s1_02a_annMapInv_contDiffAt (r_tiny := r_tiny) hne_img).differentiableAt (by simp)
  have hev : (s1_02a_annMapInv r_tiny ∘ s1_02a_annMap r_tiny) =ᶠ[𝓝 u] id := by
    have hO1 : IsOpen {x : Euc2 | x ≠ 0} := isOpen_ne
    have hO2 : IsOpen {x : Euc2 | 0 < 1 - 2 * (1 - r_tiny) * (‖x‖ - 1)} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const)))
    filter_upwards [(hO1.inter hO2).mem_nhds ⟨hu, hpos⟩] with x ⟨hx0, hxp⟩
    exact s1_02a_annMap_inv_left hr1 hx0 hxp
  have hLR : (fderiv ℝ (s1_02a_annMapInv r_tiny) (s1_02a_annMap r_tiny u)).comp
      (fderiv ℝ (s1_02a_annMap r_tiny) u) = ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp u hd2 hd1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (s1_02a_annMap r_tiny) u) := fun x y hxy => by
    have hx := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L x) hLR
    have hy := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L y) hLR
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! ## Section 2 — Compact Collar Injectivity & Balanced Annulus Gluing -/

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- If a `C^∞` map `F : Euc4 → M` is a local diffeomorphism at every point of `K × {0}` (with
`K ⊆ Euc2` compact) and injective on `K × {0}`, then `F` is injective on `K × closedBall 0 ρ`
for some `ρ > 0`. -/
private lemma s1_02a_exists_thin_collar_inj
    {F : Euc4 → M} (hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    {K : Set Euc2} (hK_cpt : IsCompact K)
    (hF_bij : ∀ u ∈ K, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0))))
    (hF_inj0 : InjOn (fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      InjOn F {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ K ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
  classical
  have hloc : ∀ u ∈ K, ∃ r_u > (0 : ℝ), InjOn F (ball (euc2ProdToEuc4 (u, 0)) r_u) := fun u hu => by
    obtain ⟨U, hU_mem, hU_inj⟩ :=
      locally_injective_of_bijective_fderiv_4D hF_cd.contMDiffAt (hF_bij u hu)
    obtain ⟨r_u, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
    exact ⟨r_u, hr_pos, hU_inj.mono hr_sub⟩
  by_contra hnone
  push Not at hnone
  have hbad : ∀ n : ℕ, ∃ z₁ z₂ : Euc4,
      (euc4ToEuc2Prod z₁).1 ∈ K ∧ ‖(euc4ToEuc2Prod z₁).2‖ ≤ (1 : ℝ) / ((n : ℝ) + 1) ∧
      (euc4ToEuc2Prod z₂).1 ∈ K ∧ ‖(euc4ToEuc2Prod z₂).2‖ ≤ (1 : ℝ) / ((n : ℝ) + 1) ∧
      z₁ ≠ z₂ ∧ F z₁ = F z₂ := fun n => by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hni := hnone (1 / ((n : ℝ) + 1)) h1 h2
    unfold InjOn at hni; push Not at hni
    rcases hni with ⟨z₁, hz₁, z₂, hz₂, hEq, hne⟩
    exact ⟨z₁, z₂, hz₁.1, hz₁.2, hz₂.1, hz₂.2, hne, hEq⟩
  choose z₁ z₂ hz1K hz1v hz2K hz2v hne hFeq using hbad
  let K4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ K ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hK4_cpt : IsCompact K4 := by
    have hEq : K4 = euc2ProdToEuc4 '' (K ×ˢ closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · intro hz; exact ⟨euc4ToEuc2Prod z, ⟨hz.1, mem_closedBall_zero_iff.mpr hz.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
          by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]; exact (hK_cpt.prod (isCompact_closedBall (0 : Euc2) 1)).image euc2ProdToEuc4CLM.continuous
  have hz_mem : ∀ n, (z₁ n, z₂ n) ∈ K4 ×ˢ K4 := fun n =>
    ⟨⟨hz1K n, (hz1v n).trans (by rw [div_le_one (by positivity)]; linarith)⟩,
     ⟨hz2K n, (hz2v n).trans (by rw [div_le_one (by positivity)]; linarith)⟩⟩
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, φ, hφ_mono, hφ_lim⟩ := (hK4_cpt.prod hK4_cpt).tendsto_subseq hz_mem
  have hlim1 : Tendsto (fun n => z₁ (φ n)) atTop (𝓝 a₁) := (continuous_fst.tendsto _).comp hφ_lim
  have hlim2 : Tendsto (fun n => z₂ (φ n)) atTop (𝓝 a₂) := (continuous_snd.tendsto _).comp hφ_lim
  have hv0 : ∀ (seq : ℕ → Euc4) (a : Euc4),
      Tendsto (fun n => seq (φ n)) atTop (𝓝 a) →
      (∀ n, ‖(euc4ToEuc2Prod (seq n)).2‖ ≤ (1 : ℝ) / ((n : ℝ) + 1)) →
      (euc4ToEuc2Prod a).2 = 0 := fun seq a hlim hbd => by
    have hn_lim : Tendsto (fun n => ‖(euc4ToEuc2Prod (seq (φ n))).2‖) atTop (𝓝 ‖(euc4ToEuc2Prod a).2‖) :=
      (continuous_norm.comp euc4SndCLM.continuous).continuousAt.tendsto.comp hlim
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hle0 : ‖(euc4ToEuc2Prod a).2‖ ≤ 0 := le_of_tendsto_of_tendsto hn_lim hzero (Eventually.of_forall fun n => hbd (φ n))
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have ha1_v0 : (euc4ToEuc2Prod a₁).2 = 0 := hv0 z₁ a₁ hlim1 hz1v
  have ha2_v0 : (euc4ToEuc2Prod a₂).2 = 0 := hv0 z₂ a₂ hlim2 hz2v
  have ha1_eq : a₁ = euc2ProdToEuc4 ((euc4ToEuc2Prod a₁).1, 0) := by
    rw [← ha1_v0]; exact (euc2ProdToEuc4_euc4ToEuc2Prod a₁).symm
  have ha2_eq : a₂ = euc2ProdToEuc4 ((euc4ToEuc2Prod a₂).1, 0) := by
    rw [← ha2_v0]; exact (euc2ProdToEuc4_euc4ToEuc2Prod a₂).symm
  have hFa_eq : F a₁ = F a₂ :=
    tendsto_nhds_unique (hF_cd.continuous.continuousAt.tendsto.comp hlim1)
      ((hF_cd.continuous.continuousAt.tendsto.comp hlim2).congr fun n => (hFeq (φ n)).symm)
  rw [ha1_eq, ha2_eq] at hFa_eq
  have hu_eq : (euc4ToEuc2Prod a₁).1 = (euc4ToEuc2Prod a₂).1 := hF_inj0 ha₁.1 ha₂.1 hFa_eq
  have ha_eq : a₁ = a₂ := by rw [ha1_eq, ha2_eq, hu_eq]
  obtain ⟨r_a, hra_pos, hra_inj⟩ := hloc (euc4ToEuc2Prod a₁).1 ha₁.1
  rw [← ha1_eq] at hra_inj
  have hev1 : ∀ᶠ n in atTop, z₁ (φ n) ∈ ball a₁ r_a := hlim1.eventually (Metric.ball_mem_nhds a₁ hra_pos)
  have hev2 : ∀ᶠ n in atTop, z₂ (φ n) ∈ ball a₁ r_a := (ha_eq ▸ hlim2).eventually (Metric.ball_mem_nhds a₁ hra_pos)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  exact hne (φ n) (hra_inj hn1 hn2 (hFeq (φ n)))

set_option maxHeartbeats 1600000 in
/-- Balanced smooth annulus attachment extending `D_in : SmoothCap4D b_in` by an embedded 4D
annulus `F_out` (`1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1`), preserving `Δ_sign`, `Δ_fin`, `Δ_nt`, AND
`discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_in.disc`! -/
private theorem s1_02a_attach_annulus_balanced
    (orient : SmoothOrientation4D M) {K : Set M}
    {b_in b_out : FramedDiskBoundary M K}
    (D_in : SmoothCap4D b_in)
    (hSign_in : ∀ (x y : ClosedD2), x ≠ y → D_in.disc.core x = D_in.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_in.disc) (discCoreMap4D D_in.disc) x.1 y.1 ≠ 0)
    (hFin_in : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_in.disc.core p.1 = D_in.disc.core p.2}.Finite)
    (hNt_in : ∀ (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      D_in.disc.core x = D_in.disc.core y → D_in.disc.core x ≠ D_in.disc.core z)
    (hCollar_inj : InjOn D_in.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hCore_half_disj : Disjoint
      (D_in.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
      (D_in.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖}))
    {U_out : Set Euc4} {F_out : Euc4 → M}
    (hUout_open : IsOpen U_out)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_in.map p)
    (hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_out.map p)
    (hDisj_in_out : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOut_disj_K : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K)
    (hIn_disj_bout : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_out.map))
    (hOut_open_disj_bout : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) (range b_out.map))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bin : range b_in.map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_bout : Disjoint V_seam (range b_out.map)) :
    ∃ D_out : SmoothCap4D b_out,
      range D_out.disc.framing ⊆
        range D_in.disc.framing ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam ∧
      (∀ (x y : ClosedD2), x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_in.disc := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let K_34 : Set M := D_in.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 3 / 4}
  have hK34_cl : IsClosed K_34 :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D_in.disc.core.continuous).isClosed
  have hK34_disj_bin : Disjoint K_34 (range b_in.map) :=
    D_in.open_disj_bdy.mono_left (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by change ‖(u : Euc2)‖ < 1; linarith [show ‖(u : Euc2)‖ ≤ 3 / 4 from hu]), rfl⟩)
  let V_seam' : Set M := V_seam \ K_34
  have hVseam'_open : IsOpen V_seam' := hVseam_open.sdiff hK34_cl
  have hVseam'_sub : V_seam' ⊆ V_seam := sdiff_subset
  have hVseam'_bin : range b_in.map ⊆ V_seam' := fun y hy =>
    ⟨hVseam_bin hy, fun hmem => disjoint_left.mp hK34_disj_bin hmem hy⟩
  obtain ⟨U_in, hUin_open, hUin_sub, hUin_bij⟩ := D_in.exists_open_bij_fderiv
  let K_in : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_in.disc.extMap z = F_out z := fun z hz1 hz2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, D_in.disc.extMap_eq, D_in.disc.agrees_boundary p, hAgree_in p]
  have hDisj_kin : Disjoint
      (D_in.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine hDisj_in_out.mono ?_ (image_mono fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩)
    rintro _ ⟨z, ⟨hzK, hzlt⟩, rfl⟩
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzK.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzK.2.2⟩)
    exact ⟨p, mem_ball_zero_iff.mpr hzlt,
      by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)⟩
  have hSeam_in_V' : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam' := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact hVseam'_bin ⟨p, (hAgree_in p).symm⟩
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hKO_W, hF_cd, hF_bij, hF_in, hF_out, hF_V,
      hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVseam'_open hKin_cpt (fun _ hz => hUin_sub ⟨hz.2.1, hz.2.2⟩)
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz)
      (by convert hOut_sub using 1; ext z; norm_num)
      hFout_cd hFout_bij (by convert hFout_inj using 1; ext z; norm_num)
      D_in.disc.contMDiff_extMap.contMDiffOn hUin_bij hCollar_inj hAgree hDisj_kin hSeam_in_V'
  have hW_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W := fun z hz => by
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ
    · exact hUin_W z (hUin_sub ⟨by linarith, hz.2⟩) h1
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · exact hKO_W (Or.inl ⟨by linarith, h2, hz.2⟩)
      · push Not at h2; exact hKO_W (Or.inr ⟨h2.le, by linarith [hz.1], hz.2⟩)
  let scale32 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((3 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let scale23 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsc32_cd : ContDiff ℝ ∞ scale32 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (3 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc23_cd : ContDiff ℝ ∞ scale23 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 / 3 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc_inv : ∀ z : Euc4, scale23 (scale32 z) = z := fun z => by
    unfold scale23 scale32
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc32_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scale32 z) := fun z => by
    have hfd : (fderiv ℝ scale23 (scale32 z)).comp (fderiv ℝ scale32 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsc23_cd.differentiable (by simp) _) (hsc32_cd.differentiable (by simp) _),
        show scale23 ∘ scale32 = id from funext hsc_inv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scale32 z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_cap : Euc4 → M := F_glue ∘ scale32
  let U_cap : Set Euc4 := scale32 ⁻¹' W
  have hUcap_open : IsOpen U_cap := hW_open.preimage hsc32_cd.continuous
  have hUcap_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_cap := fun z hz =>
    hW_sub ⟨by dsimp [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hz.1],
      by dsimp [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2⟩
  have hFcap_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap :=
    hF_cd.comp hsc32_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFcap_bij : ∀ z ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap z) ∘ F_cap) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) (scale32 z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_glue (scale32 z))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hF_cd.contMDiffAt (hW_open.mem_nhds hz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) ∘ scale32) z)
    rw [fderiv_comp z h1 (hsc32_cd.differentiable (by simp) z)]
    exact (hF_bij (scale32 z) hz).comp (hsc32_bij z)
  have hFcap_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ range D_in.disc.framing ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨p, by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2; left; right
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        exact ⟨w', ⟨hw'.1, by linarith [hw'.2.1], hw'.2.2⟩, hEq⟩
  have hFcap_open : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu.le, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨p, mem_ball_zero_iff.mpr (by linarith),
        by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2; left; right
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        have hw'_lt : ‖(euc4ToEuc2Prod w').1‖ < 3 / 2 := by
          by_contra hge; push Not at hge
          have hw'32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := le_antisymm (by linarith [hw'.2.1]) hge
          have hw'_W : w' ∈ W := hW_sub ⟨by linarith [hw'.2.1], hw'.2.2⟩
          have hwEq : w' = w := hF_inj (Or.inr ⟨hw'.1, hw'.2.1, hw'.2.2⟩)
            (Or.inr ⟨h2.le, by linarith, hwv⟩) ((hF_out w' hw'_W (by linarith)).trans hEq)
          rw [hwEq] at hw'32; linarith
        exact ⟨w', ⟨hw'.1, hw'_lt, hw'.2.2⟩, hEq⟩
  have hFcap_bdy : ∀ p : attachingRegion, F_cap (handleToEuc4 p.1) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hw_W : scale32 (handleToEuc4 p.1) ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp2⟩
    have hw_norm : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p.1))).1‖ = 3 / 2 := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hp1, mul_one]
    change F_glue (scale32 (handleToEuc4 p.1)) = b_out.map p
    rw [hF_out _ hw_W (by linarith [hw_norm])]
    simpa [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hAgree_out p
  have hUcap_handle : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_cap := by
    rintro _ ⟨p, -, rfl⟩
    exact hUcap_sub ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
      by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hUcap_open hUcap_handle hFcap_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_cap (handleToEuc4 p)) ∘ F_cap) := by
      rw [hE_eq p]; exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]; exact hFcap_bij (handleToEuc4 p) (hUcap_handle ⟨p, mem_univ p, rfl⟩)
  let D_out : SmoothCap4D b_out :=
    { disc := cinfFramedDisc_of_global_smooth_l4 b_out E_glob hE_cd
        (fun p => by rw [hE_eq p.1, hFcap_bdy p])
        (disjoint_left.mpr fun _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ hK => by
          rw [hE_eq p] at hK
          rcases hFcap_img (handleToEuc4 p)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
          · exact disjoint_left.mp D_in.disc.disjoint_K h1 hK
          · exact disjoint_left.mp hOut_disj_K h2 hK
          · exact disjoint_left.mp hVseam_K (hVseam'_sub h3) hK)
        hE_bij
      bij_fderiv := hE_bij
      open_disj_bdy := disjoint_left.mpr fun _ ⟨p, hp, rfl⟩ hB => by
        change E_glob (handleToEuc4 p) ∈ range b_out.map at hB
        rw [hE_eq p] at hB
        rcases hFcap_open (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
        · exact disjoint_left.mp hIn_disj_bout h1 hB
        · exact disjoint_left.mp hOut_open_disj_bout h2 hB
        · exact disjoint_left.mp hVseam_bout (hVseam'_sub h3) hB }
  -- Exact inner-disk core & germ agreement + zero double points outside `‖u‖ < 1/3`:
  have hCore_eq_Fglue : ∀ u : ClosedD2, D_out.disc.core u = F_glue (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)) := fun u => by
    change E_glob (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [hE_eq]; simp [F_cap, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hAgree_half : ∀ (u : ClosedD2) (hu : ‖(u : Euc2)‖ ≤ 1 / 2),
      D_out.disc.core u = D_in.disc.core ⟨(3 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith⟩ := fun u hu => by
    rw [hCore_eq_Fglue u]
    have hnorm : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0))).1‖ ≤ 1 - δ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith
    have hwW : euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0) ∈ W :=
      hW_sub ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp⟩
    rw [hF_in _ hwW hnorm]
    exact D_in.disc.extMap_eq (⟨(3 / 2 : ℝ) • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  have hAgree_germ : ∀ u : Euc2, ‖u‖ < 1 / 2 →
      discCoreMap4D D_out.disc =ᶠ[𝓝 u] fun x : Euc2 => discCoreMap4D D_in.disc ((3 / 2 : ℝ) • x) := fun u hu => by
    let z₀ : Euc4 := euc2ProdToEuc4 (u, 0)
    have hevE : E_glob =ᶠ[𝓝 z₀] F_cap :=
      hE_ev z₀ ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_univ _, rfl⟩
    have hcont : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hevE, isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)] with x hxE hxB
    change E_glob (euc2ProdToEuc4 (x, 0)) = D_in.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0))
    rw [hxE]
    change F_glue (scale32 (euc2ProdToEuc4 (x, 0))) = _
    have hsc : scale32 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0) := by
      simp [scale32, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsc]
    have hxlt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hxB
    exact hF_in _ (hW_sub ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith,
      by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have hDP_inner : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D_out.disc.core u₁ = D_out.disc.core u₂ →
      ‖(3 / 2 : ℝ) • u₁.1‖ < 1 / 2 ∧ ‖(3 / 2 : ℝ) • u₂.1‖ < 1 / 2 := by
    have hNoCross : ∀ u₁ u₂ : ClosedD2, ‖(3 / 2 : ℝ) • u₁.1‖ < 1 / 2 → 1 / 2 ≤ ‖(3 / 2 : ℝ) • u₂.1‖ →
        D_out.disc.core u₁ ≠ D_out.disc.core u₂ := fun u₁ u₂ h1lt h2ge hEq => by
      rw [hCore_eq_Fglue u₁, hCore_eq_Fglue u₂] at hEq
      set z₁ : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • u₁.1, 0)
      set z₂ : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • u₂.1, 0)
      have hz2_le : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 3 / 2 := by
        simp only [z₂, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        linarith [mem_closedBall_zero_iff.mp u₂.2]
      have hz1W : z₁ ∈ W := hW_sub ⟨by simpa [z₁, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(3 / 2 : ℝ) • u₁.1‖ ≤ 3 / 2),
        by simp [z₁, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hz2W : z₂ ∈ W := hW_sub ⟨hz2_le, by simp [z₂, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      let u₁' : ClosedD2 := ⟨(3 / 2 : ℝ) • u₁.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hFz1 : F_glue z₁ = D_in.disc.core u₁' := by
        rw [hF_in z₁ hz1W (by simpa [z₁, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(3 / 2 : ℝ) • u₁.1‖ ≤ 1 - δ))]
        exact D_in.disc.extMap_eq (u₁', ⟨0, mem_closedBall_self zero_le_one⟩)
      by_cases h2a : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ
      · have h2le1 : ‖(3 / 2 : ℝ) • u₂.1‖ ≤ 1 := by
          have : ‖(3 / 2 : ℝ) • u₂.1‖ ≤ 1 - δ := by simpa [z₂, euc4ToEuc2Prod_euc2ProdToEuc4] using h2a
          linarith
        let u₂' : ClosedD2 := ⟨(3 / 2 : ℝ) • u₂.1, mem_closedBall_zero_iff.mpr h2le1⟩
        have hFz2 : F_glue z₂ = D_in.disc.core u₂' := by
          rw [hF_in z₂ hz2W h2a]; exact D_in.disc.extMap_eq (u₂', ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hFz1, hFz2] at hEq
        exact disjoint_left.mp hCore_half_disj ⟨u₁', h1lt, rfl⟩ ⟨u₂', h2ge, hEq.symm⟩
      · push Not at h2a
        by_cases h2b : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1
        · have hV := hF_V z₂ h2a.le h2b (by simp [z₂, euc4ToEuc2Prod_euc2ProdToEuc4])
          rw [← hEq, hFz1] at hV
          exact hV.2 ⟨u₁', by change ‖(3 / 2 : ℝ) • u₁.1‖ ≤ 3 / 4; linarith, rfl⟩
        · push Not at h2b
          rcases hF_outer_img z₂ h2b.le (by linarith) (by simp [z₂, euc4ToEuc2Prod_euc2ProdToEuc4]) with ⟨w', hw', hweq⟩
          exact disjoint_left.mp hDisj_in_out
            ⟨(u₁', ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by change ‖(3 / 2 : ℝ) • u₁.1‖ < 1; linarith), hFz1.symm⟩
            (hEq ▸ ⟨w', ⟨hw'.1, by linarith [hw'.2.1], hw'.2.2⟩, hweq⟩)
    intro u₁ u₂ hne hEq
    have hlt1 : ‖(3 / 2 : ℝ) • u₁.1‖ < 1 / 2 := by
      by_contra h1ge; push Not at h1ge
      by_cases h2lt : ‖(3 / 2 : ℝ) • u₂.1‖ < 1 / 2
      · exact hNoCross u₂ u₁ h2lt h1ge hEq.symm
      · push Not at h2lt
        rw [hCore_eq_Fglue u₁, hCore_eq_Fglue u₂] at hEq
        have hmem : ∀ u : ClosedD2, 1 / 2 ≤ ‖(3 / 2 : ℝ) • u.1‖ →
            euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0) ∈ K_in ∪ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun u hu => by
          by_cases hle1 : ‖(3 / 2 : ℝ) • u.1‖ ≤ 1
          · exact Or.inl ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
              by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hle1, by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
          · push Not at hle1
            have hle32 : ‖(3 / 2 : ℝ) • u.1‖ ≤ 3 / 2 := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith [mem_closedBall_zero_iff.mp u.2]
            exact Or.inr ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hle1.le,
              by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show ‖(3 / 2 : ℝ) • u.1‖ ≤ 1 + 1 / 2 by linarith),
              by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
        have hzeq := hF_inj (hmem u₁ h1ge) (hmem u₂ h2lt) hEq
        have h1eq := congrArg (fun w => (euc4ToEuc2Prod w).1) hzeq
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1eq
        exact hne (Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) h1eq))
    have hlt2 : ‖(3 / 2 : ℝ) • u₂.1‖ < 1 / 2 := by
      by_contra h2ge; push Not at h2ge; exact hNoCross u₁ u₂ hlt1 h2ge hEq
    exact ⟨hlt1, hlt2⟩
  -- Every double point of `D_in` has `‖v₁‖ < 1/2 ∧ ‖v₂‖ < 1/2` (from `hCollar_inj` + `hCore_half_disj`):
  have hDP_in_half : ∀ v₁ v₂ : ClosedD2, v₁ ≠ v₂ → D_in.disc.core v₁ = D_in.disc.core v₂ →
      ‖(v₁ : Euc2)‖ < 1 / 2 ∧ ‖(v₂ : Euc2)‖ < 1 / 2 := fun v₁ v₂ hne hEq => by
    have h1 : ‖(v₁ : Euc2)‖ < 1 / 2 := by
      by_contra hge1; push Not at hge1
      by_cases hlt2 : ‖(v₂ : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp hCore_half_disj ⟨v₂, hlt2, rfl⟩ ⟨v₁, hge1, hEq⟩
      · push Not at hlt2
        have hzEq : euc2ProdToEuc4 (v₁.1, 0) = euc2ProdToEuc4 (v₂.1, 0) :=
          hCollar_inj ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hge1,
            by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v₁.2,
            by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
            ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlt2,
            by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v₂.2,
            by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
            (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at hEq; exact hEq)
        have hv : v₁.1 = v₂.1 := by
          have := congrArg (fun w => (euc4ToEuc2Prod w).1) hzEq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hne (Subtype.ext hv)
    have h2 : ‖(v₂ : Euc2)‖ < 1 / 2 := by
      by_contra hge2; push Not at hge2
      exact disjoint_left.mp hCore_half_disj ⟨v₁, h1, rfl⟩ ⟨v₂, hge2, hEq.symm⟩
    exact ⟨h1, h2⟩
  -- Sign invariance under `(u₁, u₂) ↔ ((3/2) • u₁, (3/2) • u₂)`:
  let L32 : Euc2 →L[ℝ] Euc2 := (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ Euc2
  have hL32_det : LinearMap.det L32.toLinearMap = 9 / 4 := by
    have hEq : L32.toLinearMap = (3 / 2 : ℝ) • LinearMap.id := rfl
    rw [hEq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]; norm_num
  have hCoreIn_diff : ∀ x : Euc2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_in.disc x) ∘ discCoreMap4D D_in.disc) x := fun x =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D D_in.disc x)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp x
        (D_in.disc.contMDiff_extMap.contMDiffAt.comp x
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt))).differentiableAt (by simp)
  have hSign_eq : ∀ u₁ u₂ : Euc2, ‖u₁‖ < 1 / 2 → ‖u₂‖ < 1 / 2 →
      discCoreMap4D D_out.disc u₁ = discCoreMap4D D_out.disc u₂ →
      manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) u₁ u₂ =
        manifoldTransverseSign4D orient (discCoreMap4D D_in.disc) (discCoreMap4D D_in.disc)
          ((3 / 2 : ℝ) • u₁) ((3 / 2 : ℝ) • u₂) := fun u₁ u₂ h1 h2 hEq => by
    have hg1 := hAgree_germ u₁ h1
    have hg2 := hAgree_germ u₂ h2
    have hp1 : discCoreMap4D D_out.disc u₁ = discCoreMap4D D_in.disc (L32 u₁) := hg1.self_of_nhds
    have hp2 : discCoreMap4D D_out.disc u₂ = discCoreMap4D D_in.disc (L32 u₂) := hg2.self_of_nhds
    have hEq_in : discCoreMap4D D_in.disc (L32 u₁) = discCoreMap4D D_in.disc (L32 u₂) := by
      rw [← hp1, ← hp2, hEq]
    have hStep1 : manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) u₁ u₂ =
        manifoldTransverseSign4D orient (discCoreMap4D D_in.disc ∘ L32) (discCoreMap4D D_in.disc ∘ L32) u₁ u₂ := by
      unfold manifoldTransverseSign4D transverseSign transverseDiffMap
      have hf1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_out.disc u₁) ∘ discCoreMap4D D_out.disc) u₁ =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc (L32 u₁)) ∘ (discCoreMap4D D_in.disc ∘ L32)) u₁ := by
        rw [hp1]; exact (hg1.fun_comp _).fderiv_eq
      have hf2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_out.disc u₁) ∘ discCoreMap4D D_out.disc) u₂ =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc (L32 u₁)) ∘ (discCoreMap4D D_in.disc ∘ L32)) u₂ := by
        rw [hp1]; exact (hg2.fun_comp _).fderiv_eq
      rw [hp1] at hf1 hf2 ⊢
      simp only [Function.comp_apply] at hf1 hf2 ⊢
      rw [hf1, hf2]
    rw [hStep1, manifoldTransverseSign4D_comp_diffeo_left orient (hCoreIn_diff (L32 u₁)) L32.differentiableAt
      (by rw [L32.fderiv, hL32_det]; norm_num), L32.fderiv, hL32_det, ite_eq_left (by norm_num), one_mul]
    rw [manifoldTransverseSign4D_symm orient (discCoreMap4D D_in.disc) (discCoreMap4D D_in.disc ∘ L32) (L32 u₁) u₂ hEq_in]
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hCoreIn_diff (L32 u₂)) L32.differentiableAt
      (by rw [L32.fderiv, hL32_det]; norm_num), L32.fderiv, hL32_det, ite_eq_left (by norm_num), one_mul]
    exact manifoldTransverseSign4D_symm orient (discCoreMap4D D_in.disc) (discCoreMap4D D_in.disc) (L32 u₂) (L32 u₁) hEq_in.symm
  -- Bijection between `orderedDPSet4D (discCoreMap4D D_out.disc)` and `orderedDPSet4D (discCoreMap4D D_in.disc)`:
  have hDP_out_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite := by
    let fMap : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨(2 / 3 : ℝ) • p.1.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.1.2])⟩,
       ⟨(2 / 3 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    refine (hFin_in.image fMap).subset ?_
    rintro ⟨u₁, u₂⟩ ⟨hne, hEq⟩
    obtain ⟨h1, h2⟩ := hDP_inner u₁ u₂ hne hEq
    have hu1 : ‖(u₁ : Euc2)‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1; linarith
    have hu2 : ‖(u₂ : Euc2)‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2; linarith
    let v₁ : ClosedD2 := ⟨(3 / 2 : ℝ) • u₁.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let v₂ : ClosedD2 := ⟨(3 / 2 : ℝ) • u₂.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    refine ⟨(v₁, v₂), ⟨fun hv => hne (Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (congrArg Subtype.val hv))),
      by rw [← hAgree_half u₁ hu1, ← hAgree_half u₂ hu2]; exact hEq⟩, ?_⟩
    apply Prod.ext <;> (apply Subtype.ext; change (2 / 3 : ℝ) • ((3 / 2 : ℝ) • _) = _; rw [smul_smul]; norm_num)
  have hOrd_in_fin : (orderedDPSet4D (discCoreMap4D D_in.disc)).Finite := by
    refine (hFin_in.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy, hne, hEq⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨fun h => hne (congrArg Subtype.val h),
      by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
  have hOrd_out_fin : (orderedDPSet4D (discCoreMap4D D_out.disc)).Finite := by
    refine (hDP_out_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy, hne, hEq⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨fun h => hne (congrArg Subtype.val h),
      by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
  have hBal : discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_in.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [dif_pos hOrd_out_fin, dif_pos hOrd_in_fin]
    congr 1
    refine Finset.sum_bij (fun p _ => ((3 / 2 : ℝ) • p.1, (3 / 2 : ℝ) • p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, hne, hEq⟩ := hOrd_out_fin.mem_toFinset.mp hp
      have hEq' : D_out.disc.core ⟨p.1, h1⟩ = D_out.disc.core ⟨p.2, h2⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
      obtain ⟨hn1, hn2⟩ := hDP_inner ⟨p.1, h1⟩ ⟨p.2, h2⟩ (fun h => hne (congrArg Subtype.val h)) hEq'
      have hu1 : ‖p.1‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hn1; linarith
      have hu2 : ‖p.2‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hn2; linarith
      refine hOrd_in_fin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by linarith),
        mem_closedBall_zero_iff.mpr (by linarith),
        fun h => hne (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) h), ?_⟩
      rw [discCoreMap4D_eq_core (x := ⟨(3 / 2 : ℝ) • p.1, mem_closedBall_zero_iff.mpr (by linarith)⟩),
          discCoreMap4D_eq_core (x := ⟨(3 / 2 : ℝ) • p.2, mem_closedBall_zero_iff.mpr (by linarith)⟩),
          ← hAgree_half ⟨p.1, h1⟩ hu1, ← hAgree_half ⟨p.2, h2⟩ hu2]
      exact hEq'
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (Prod.mk.inj hEq).1)
        (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (Prod.mk.inj hEq).2)
    · intro q hq
      obtain ⟨h1, h2, hne, hEq⟩ := hOrd_in_fin.mem_toFinset.mp hq
      have hEq' : D_in.disc.core ⟨q.1, h1⟩ = D_in.disc.core ⟨q.2, h2⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
      obtain ⟨hn1, hn2⟩ := hDP_in_half ⟨q.1, h1⟩ ⟨q.2, h2⟩ (fun h => hne (congrArg Subtype.val h)) hEq'
      have hp1 : ‖(2 / 3 : ℝ) • q.1‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      have hp2 : ‖(2 / 3 : ℝ) • q.2‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      refine ⟨((2 / 3 : ℝ) • q.1, (2 / 3 : ℝ) • q.2), hOrd_out_fin.mem_toFinset.mpr
        ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith),
          fun h => hne (smul_right_injective Euc2 (by norm_num : (2 / 3 : ℝ) ≠ 0) h), ?_⟩, ?_⟩
      · rw [discCoreMap4D_eq_core (x := ⟨(2 / 3 : ℝ) • q.1, mem_closedBall_zero_iff.mpr (by linarith)⟩),
            discCoreMap4D_eq_core (x := ⟨(2 / 3 : ℝ) • q.2, mem_closedBall_zero_iff.mpr (by linarith)⟩),
            hAgree_half _ hp1, hAgree_half _ hp2]
        have he1 : (⟨(3 / 2 : ℝ) • ((2 / 3 : ℝ) • q.1), _⟩ : ClosedD2) = ⟨q.1, h1⟩ := by
          apply Subtype.ext; rw [smul_smul]; norm_num
        have he2 : (⟨(3 / 2 : ℝ) • ((2 / 3 : ℝ) • q.2), _⟩ : ClosedD2) = ⟨q.2, h2⟩ := by
          apply Subtype.ext; rw [smul_smul]; norm_num
        rw [he1, he2]; exact hEq'
      · apply Prod.ext <;> (rw [smul_smul]; norm_num)
    · intro p hp
      obtain ⟨h1, h2, hne, hEq⟩ := hOrd_out_fin.mem_toFinset.mp hp
      have hEq' : D_out.disc.core ⟨p.1, h1⟩ = D_out.disc.core ⟨p.2, h2⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
      obtain ⟨hn1, hn2⟩ := hDP_inner ⟨p.1, h1⟩ ⟨p.2, h2⟩ (fun h => hne (congrArg Subtype.val h)) hEq'
      have hu1 : ‖p.1‖ < 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hn1; linarith
      have hu2 : ‖p.2‖ < 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hn2; linarith
      exact hSign_eq p.1 p.2 hu1 hu2 hEq
  refine ⟨D_out, ?_, ?_, ?_, hDP_out_fin, ?_, hBal⟩
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    rcases hFcap_img (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    rcases hFcap_open (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · intro x y hne hEq
    obtain ⟨h1, h2⟩ := hDP_inner x y hne hEq
    have hx : ‖x.1‖ < 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1; linarith
    have hy : ‖y.1‖ < 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2; linarith
    rw [hSign_eq x.1 y.1 hx hy (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)]
    let x' : ClosedD2 := ⟨(3 / 2 : ℝ) • x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let y' : ClosedD2 := ⟨(3 / 2 : ℝ) • y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    exact hSign_in x' y'
      (fun h => hne (Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h))))
      (by rw [← hAgree_half x hx.le, ← hAgree_half y hy.le]; exact hEq)
  · intro x y z hxy hxz hyz hEqxy hEqxz
    obtain ⟨h1, h2⟩ := hDP_inner x y hxy hEqxy
    obtain ⟨_, h3⟩ := hDP_inner x z hxz hEqxz
    have hx : ‖x.1‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1; linarith
    have hy : ‖y.1‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2; linarith
    have hz : ‖z.1‖ ≤ 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h3; linarith
    let x' : ClosedD2 := ⟨(3 / 2 : ℝ) • x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let y' : ClosedD2 := ⟨(3 / 2 : ℝ) • y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let z' : ClosedD2 := ⟨(3 / 2 : ℝ) • z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have h12 : x' ≠ y' := fun h => hxy (Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)))
    have h13 : x' ≠ z' := fun h => hxz (Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)))
    have h23 : y' ≠ z' := fun h => hyz (Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)))
    exact hNt_in x' y' z' h12 h13 h23
      (by rw [← hAgree_half x hx, ← hAgree_half y hy]; exact hEqxy)
      (by rw [← hAgree_half x hx, ← hAgree_half z hz]; exact hEqxz)

/-! ## Section 3 — Equator-Slide Thinning of `P1BStep3Stage2DualSphere` Off Closed `K_avoid` -/

variable {ε : ControlRadius}
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 2800000 in
/-- **Equator-Slide Thinning of `P1BStep3Stage2DualSphere` (`p1bStep3_uniDual_s1_shrink_Sraw_M0_avoid`)**:
Given ANY `S : P1BStep3Stage2DualSphere T6 dec i₁` and ANY closed `K_avoid : Set M` disjoint from
`range S.F_patch.core`, shrinks `F_patch`, slides the equator `b_m` inward along `M0` to a tiny
radius `r_tiny`, and shrinks `V_seam` around `b_m'`, returning `S' : P1BStep3Stage2DualSphere T6 dec i₁`
with `S'.closedCarrier ⊆ S.closedCarrier`, `S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier`, and
**`Disjoint S'.mvfClosedCarrier K_avoid`**! -/
theorem p1bStep3_uniDual_s1_shrink_Sraw_M0_avoid
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hCore_disj : Disjoint (range S.F_patch.core) K_avoid) :
    ∃ S' : P1BStep3Stage2DualSphere T6 dec i₁,
      S'.closedCarrier ⊆ S.closedCarrier ∧
      S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      Disjoint S'.mvfClosedCarrier K_avoid := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  -- Step 1: Thin `F_patch` off `K_avoid`.
  obtain ⟨S₁, _, _, _, _, _, _, _, hS1_car, hS1_mvf, hS1_F_disj⟩ :=
    p1bStep3_uniEng_stage2DualSphere_thinFpatch S hK_cl hCore_disj
  -- Step 2: Choose tiny equator radius `r_tiny ∈ (0, 1/4)` and normal thickness `ρ₁ ∈ (0, 1]`
  -- so `M0 '' ({‖u‖ ≤ 2 * r_tiny, ‖v‖ ≤ ρ₁})` avoids `K_avoid`.
  have hM0_zero_nK : S₁.M0.disc.extMap 0 ∉ K_avoid := by
    have h0 : S₁.M0.disc.extMap 0 = discCoreMap4D S₁.F_patch S₁.x_end := by
      have : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [this]; exact S₁.M_hit_eq
    rw [h0, discCoreMap4D_eq_core (x := ⟨S₁.x_end, ball_subset_closedBall S₁.x_end_open.1⟩)]
    exact disjoint_left.mp hS1_F_disj (S₁.F_patch.range_core_subset (mem_range_self _))
  obtain ⟨η_k, hηk_pos, hηk_sub⟩ := Metric.isOpen_iff.mp
    (hK_cl.isOpen_compl.preimage S₁.M0.disc.contMDiff_extMap.continuous) 0 hM0_zero_nK
  let r_tiny : ℝ := min (1 / 8) (η_k / 8)
  have hrt_pos : 0 < r_tiny := lt_min (by norm_num) (by positivity)
  have hrt_lt4 : r_tiny < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ρ₁ : ℝ := min 1 (η_k / 4)
  have hρ1_pos : 0 < ρ₁ := lt_min zero_lt_one (by positivity)
  have hρ1_le1 : ρ₁ ≤ 1 := min_le_left _ _
  have hM0_small_nK : Disjoint
      (S₁.M0.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 2 * r_tiny ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ₁})
      K_avoid := by
    rw [disjoint_left]; rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    apply hηk_sub
    rw [mem_ball_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod]; ring
    have hr_le : r_tiny ≤ η_k / 8 := min_le_right _ _
    have hρ_le : ρ₁ ≤ η_k / 4 := min_le_right _ _
    have h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ η_k / 4 := by linarith
    have h2 : ‖(euc4ToEuc2Prod z).2‖ ≤ η_k / 4 := by linarith
    have hsq_lt : ‖z‖ ^ 2 < η_k ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
    nlinarith [norm_nonneg z]
  -- Step 3: Choose `ρ₂ ∈ (0, ρ₁]` so `M0 '' ({r_tiny / 2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ ρ₂})` avoids `T6.baseCarrier`.
  let A_M0 : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | r_tiny / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hAM0_cpt : IsCompact A_M0 := by
    have hU_cpt : IsCompact {u : Euc2 | r_tiny / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
    exact (hU_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hAM0_nBase : A_M0 ⊆ S₁.M0.disc.extMap ⁻¹' T6.baseCarrierᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩ hmem
    have hw0 : w = 0 := hw; subst hw0
    have hfr : S₁.M0.disc.framing (⟨u, mem_closedBall_zero_iff.mpr hhi⟩, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ T6.baseCarrier := by
      rwa [← S₁.M0.disc.extMap_eq]
    obtain ⟨v, _, hvEq⟩ := S₁.M_base_loc _ hfr
    have hu0 := (S₁.M_hit_uniq ⟨u, mem_closedBall_zero_iff.mpr hhi⟩ v hvEq.symm).1
    change u = 0 at hu0; rw [hu0, norm_zero] at hlo; linarith
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hAM0_cpt.exists_thickening_subset_open
    (T6.isCompact_baseCarrier.isClosed.isOpen_compl.preimage S₁.M0.disc.contMDiff_extMap.continuous) hAM0_nBase
  let ρ₂ : ℝ := min ρ₁ (η_b / 2)
  have hρ2_pos : 0 < ρ₂ := lt_min hρ1_pos (half_pos hηb_pos)
  have hρ2_le1 : ρ₂ ≤ ρ₁ := min_le_left _ _
  have hM0_ann_nBase : Disjoint
      (S₁.M0.disc.extMap '' {z : Euc4 | r_tiny / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ₂})
      T6.baseCarrier := by
    rw [disjoint_left]; rintro _ ⟨z, ⟨hlo, hhi, hv⟩, rfl⟩
    apply hηb_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0), ⟨((euc4ToEuc2Prod z).1, 0), ⟨⟨hlo, hhi⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) = euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hdiff]
    have hnorm_eq : ‖euc2ProdToEuc4 ((0 : Euc2), (euc4ToEuc2Prod z).2)‖ = ‖(euc4ToEuc2Prod z).2‖ := by
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc2), (euc4ToEuc2Prod z).2)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc2), (euc4ToEuc2Prod z).2)), norm_nonneg (euc4ToEuc2Prod z).2]
    rw [hnorm_eq]; linarith [min_le_right ρ₁ (η_b / 2)]
  -- Step 4: Push all finitely many double points of `S₁.Δ0` strictly inside `{‖u‖ < 1/2}` via `s1_02a_radExpand a`.
  have hDP_lt1 : ∀ x y : ClosedD2, x ≠ y → S₁.Δ0.disc.core x = S₁.Δ0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    have hOne : ∀ x y : ClosedD2, x ≠ y → S₁.Δ0.disc.core x = S₁.Δ0.disc.core y → ‖x.1‖ < 1 := fun x y hne hEq => by
      by_contra hge; push Not at hge
      have hx1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) hge
      have hx_bdy : S₁.Δ0.disc.core x ∈ range S₁.b_m.map :=
        ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩,
          (S₁.Δ0.disc.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩).symm⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp y.2) with hylt | hy1
      · exact disjoint_left.mp S₁.Δ0.open_disj_bdy
          ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hylt, rfl⟩ (hEq ▸ hx_bdy)
      · let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
        let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
        have hbEq : S₁.b_m.map px = S₁.b_m.map py := by
          rw [← S₁.Δ0.disc.agrees_boundary px, ← S₁.Δ0.disc.agrees_boundary py]; exact hEq
        exact hne (Prod.mk.inj (congrArg Subtype.val (S₁.b_m.isEmbedding.injective hbEq))).1
    exact fun x y hne hEq => ⟨hOne x y hne hEq, hOne y x hne.symm hEq.symm⟩
  let S_norms : Finset ℝ := insert (1 / 2 : ℝ) (S₁.Δ_fin.toFinset.image fun p => max ‖p.1.1‖ ‖p.2.1‖)
  let r_max : ℝ := S_norms.max' (Finset.insert_nonempty _ _)
  have hrmax_lt1 : r_max < 1 := by
    dsimp only [r_max]; rw [Finset.max'_lt_iff]; intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · norm_num
    · rcases Finset.mem_image.mp ht' with ⟨p, hp, rfl⟩
      obtain ⟨hne, hEq⟩ := S₁.Δ_fin.mem_toFinset.mp hp
      exact max_lt (hDP_lt1 p.1 p.2 hne hEq).1 (hDP_lt1 p.1 p.2 hne hEq).2
  have hrmax_ge : 1 / 2 ≤ r_max := Finset.le_max' S_norms _ (Finset.mem_insert_self _ _)
  let r_dp : ℝ := (r_max + 1) / 2
  have hrdp_pos : 0 ≤ r_dp := by dsimp [r_dp]; linarith
  have hrdp_lt1 : r_dp < 1 := by dsimp [r_dp]; linarith
  have hDP_le_rdp : ∀ x y : ClosedD2, x ≠ y → S₁.Δ0.disc.core x = S₁.Δ0.disc.core y →
      ‖x.1‖ < r_dp ∧ ‖y.1‖ < r_dp := fun x y hne hEq => by
    have hle : max ‖x.1‖ ‖y.1‖ ≤ r_max :=
      Finset.le_max' S_norms _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (S₁.Δ_fin.mem_toFinset.mpr ⟨hne, hEq⟩)))
    exact ⟨by linarith [le_max_left ‖x.1‖ ‖y.1‖], by linarith [le_max_right ‖x.1‖ ‖y.1‖]⟩
  obtain ⟨ha_nn, hψ_half⟩ := s1_02a_radExpand_half_ge hrdp_pos hrdp_lt1
  let a : ℝ := 4 / (1 - r_dp ^ 2)
  let ψ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (s1_02a_radExpand a (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hψ4_cd : ContDiff ℝ ∞ ψ4 :=
    euc2ProdToEuc4CLM.contDiff.comp (((s1_02a_radExpand_contDiff ha_nn).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψ4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ4 z) := fun z => by
    have hpos : 0 < 1 + a * (1 - ‖s1_02a_radExpand a (euc4ToEuc2Prod z).1‖ ^ 2) := by
      rw [s1_02a_radExpand_norm_sq ha_nn _]
      have h2 : 0 < 1 + a * ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by positivity
      have : 1 + a * (1 - (1 + a) * ‖(euc4ToEuc2Prod z).1‖ ^ 2 / (1 + a * ‖(euc4ToEuc2Prod z).1‖ ^ 2)) =
          (1 + a) / (1 + a * ‖(euc4ToEuc2Prod z).1‖ ^ 2) := by field_simp [h2.ne']; ring
      rw [this]; positivity
    let ψ4Inv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (s1_02a_radExpandInv a (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hInv_cd : ContDiffAt ℝ ∞ ψ4Inv (ψ4 z) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (ψ4 z)
        (((s1_02a_radExpandInv_contDiffAt ha_nn (by simpa [ψ4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpos)).comp
          (ψ4 z) euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
    have hInv_left : ∀ w : Euc4, ψ4Inv (ψ4 w) = w := fun w => by
      dsimp only [ψ4Inv, ψ4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, s1_02a_radExpand_inv_left ha_nn]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hfd : (fderiv ℝ ψ4Inv (ψ4 z)).comp (fderiv ℝ ψ4 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hInv_cd.differentiableAt (by simp)) (hψ4_cd.differentiable (by simp) z),
        show ψ4Inv ∘ ψ4 = id from funext hInv_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ ψ4 z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, hxy, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let E_Δ : Euc4 → M := S₁.Δ0.disc.extMap ∘ ψ4
  have hEΔ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_Δ :=
    S₁.Δ0.disc.contMDiff_extMap.comp hψ4_cd.contMDiff
  have hEΔ_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_Δ (handleToEuc4 p)) ∘ E_Δ) (handleToEuc4 p)) := fun p => by
    let p' : StandardHandle := (⟨s1_02a_radExpand a p.1.1, mem_closedBall_zero_iff.mpr
      (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
    have hψp : ψ4 (handleToEuc4 p) = handleToEuc4 p' := by
      dsimp only [ψ4, handleToEuc4, p']; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (S₁.Δ0.disc.extMap (ψ4 (handleToEuc4 p))) ∘ S₁.Δ0.disc.extMap)
        (ψ4 (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S₁.Δ0.disc.extMap (ψ4 (handleToEuc4 p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          S₁.Δ0.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S₁.Δ0.disc.extMap (ψ4 (handleToEuc4 p))) ∘ S₁.Δ0.disc.extMap) ∘ ψ4) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hd1 (hψ4_cd.differentiable (by simp) _), hψp]
    exact (S₁.Δ0.bij_fderiv p').comp (hψ4_bij (handleToEuc4 p))
  -- Step 5: Collar injectivity of `E_Δ` on `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ ρ_Δ}`!
  let K_half : Set Euc2 := {u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hKhalf_cpt : IsCompact K_half :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
  have hEΔ_inj0 : InjOn (fun u : Euc2 => E_Δ (euc2ProdToEuc4 (u, 0))) K_half := fun u₁ hu₁ u₂ hu₂ hEq => by
    let w₁ : ClosedD2 := ⟨s1_02a_radExpand a u₁, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn hu₁.2)⟩
    let w₂ : ClosedD2 := ⟨s1_02a_radExpand a u₂, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn hu₂.2)⟩
    have hcEq : S₁.Δ0.disc.core w₁ = S₁.Δ0.disc.core w₂ := by
      change S₁.Δ0.disc.extMap (ψ4 (euc2ProdToEuc4 (u₁, 0))) = S₁.Δ0.disc.extMap (ψ4 (euc2ProdToEuc4 (u₂, 0))) at hEq
      simpa [ψ4, euc4ToEuc2Prod_euc2ProdToEuc4, w₁, w₂, S₁.Δ0.disc.extMap_eq] using hEq
    by_contra hne
    have hwne : w₁ ≠ w₂ := fun hw => hne (by
      have := congrArg (s1_02a_radExpandInv a) (congrArg Subtype.val hw)
      simpa [w₁, w₂, s1_02a_radExpand_inv_left ha_nn] using this)
    exact lt_irrefl r_dp ((hψ_half u₁ hu₁.1).trans (hDP_le_rdp w₁ w₂ hwne hcEq).1)
  obtain ⟨ρ_Δ, hρΔ_pos, hρΔ_le1, hEΔ_col_inj⟩ :=
    s1_02a_exists_thin_collar_inj hEΔ_cd hKhalf_cpt
      (fun u hu => hEΔ_bij (⟨u, mem_closedBall_zero_iff.mpr hu.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hEΔ_inj0
  -- Choose common normal thickness `ρ_v := min (ρ₂ / 2) ρ_Δ` so `(3/2) * ρ_v ≤ ρ₂ ≤ ρ₁`!
  let ρ_v : ℝ := min (ρ₂ / 2) ρ_Δ
  have hρv_pos : 0 < ρ_v := lt_min (half_pos hρ2_pos) hρΔ_pos
  have hρv_le1 : ρ_v ≤ 1 := (min_le_right _ _).trans hρΔ_le1
  have hρv_le_Δ : ρ_v ≤ ρ_Δ := min_le_right _ _
  have hρv_half_ρ2 : ρ_v ≤ ρ₂ / 2 := min_le_left _ _
  -- Step 6: Build thinned `(b_thin, Δ_thin, M_thin)` at normal thickness `ρ_v`!
  let mkThinP (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ_v • p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hρv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hmkThin_inj : Injective mkThinP := fun p q hEq =>
    Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (smul_right_injective Euc2 hρv_pos.ne' (congrArg Subtype.val (Prod.mk.inj hEq).2)))
  let b_thin : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => S₁.b_m.map ⟨mkThinP p.1, p.2⟩
      isEmbedding := S₁.b_m.isEmbedding.comp ((continuous_subtype_mk _
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_mk _ (continuous_const.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))).isClosedEmbedding
          (fun p q h => Subtype.ext (hmkThin_inj (congrArg Subtype.val h)))).isEmbedding
      disjoint_obstacle := S₁.b_m.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨⟨mkThinP p.1, p.2⟩, rfl⟩) }
  let E_Δt : Euc4 → M := E_Δ ∘ scaleV4D ρ_v
  have hEΔt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_Δt :=
    hEΔ_cd.comp (contDiff_scaleV4D ρ_v).contMDiff
  have hEΔt_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_Δt (handleToEuc4 p)) ∘ E_Δt) (handleToEuc4 p)) := fun p => by
    have hsh : scaleV4D ρ_v (handleToEuc4 p) = handleToEuc4 (mkThinP p) := by
      unfold scaleV4D handleToEuc4 mkThinP; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (E_Δ (scaleV4D ρ_v (handleToEuc4 p))) ∘ E_Δ) (scaleV4D ρ_v (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := E_Δ (scaleV4D ρ_v (handleToEuc4 p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hEΔ_cd.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E_Δ (scaleV4D ρ_v (handleToEuc4 p))) ∘ E_Δ) ∘ scaleV4D ρ_v) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hd1 ((contDiff_scaleV4D ρ_v).differentiable (by simp) _), hsh]
    exact (hEΔ_bij (mkThinP p)).comp (scaleV4D_bijective_fderiv hρv_pos.ne' (handleToEuc4 p))
  have hEΔt_eq_S1 : ∀ p : StandardHandle,
      E_Δt (handleToEuc4 p) = S₁.Δ0.disc.framing
        (⟨s1_02a_radExpand a p.1.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp p.1.2))⟩,
          (mkThinP p).2) := fun p => by
    change S₁.Δ0.disc.extMap (ψ4 (scaleV4D ρ_v (handleToEuc4 p))) = _
    have hEq : ψ4 (scaleV4D ρ_v (handleToEuc4 p)) = handleToEuc4
        (⟨s1_02a_radExpand a p.1.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp p.1.2))⟩,
          (mkThinP p).2) := by
      unfold ψ4 scaleV4D handleToEuc4 mkThinP
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq, S₁.Δ0.disc.extMap_eq]
  let Δ_thin : SmoothCap4D b_thin :=
    { disc := cinfFramedDisc_of_global_smooth_l4 b_thin E_Δt hEΔt_cd
        (fun p => by
          rw [hEΔt_eq_S1 p.1]
          have h1 : (⟨s1_02a_radExpand a p.1.1.1, _⟩ : ClosedD2) = p.1.1 :=
            Subtype.ext (s1_02a_radExpand_eq_self ha_nn (mem_sphere_zero_iff_norm.mp p.2))
          change S₁.Δ0.disc.framing (⟨s1_02a_radExpand a p.1.1.1, _⟩, (mkThinP p.1).2) = _
          rw [h1]; exact S₁.Δ0.disc.agrees_boundary ⟨mkThinP p.1, p.2⟩)
        (disjoint_left.mpr fun _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ hK =>
          disjoint_left.mp S₁.Δ_obs (hEΔt_eq_S1 p ▸ mem_range_self _) hK)
        hEΔt_bij
      bij_fderiv := hEΔt_bij
      open_disj_bdy := disjoint_left.mpr fun _ ⟨p, hp, rfl⟩ ⟨q, hq⟩ => by
        have h1 : E_Δt (handleToEuc4 p) ∈ S₁.Δ0.disc.framing '' {r : StandardHandle | (r.1 : Euc2) ∈ OpenD2} := by
          rw [hEΔt_eq_S1 p]
          exact ⟨_, mem_ball_zero_iff.mpr (s1_02a_radExpand_norm_lt_one ha_nn (mem_ball_zero_iff.mp hp)), rfl⟩
        exact disjoint_left.mp S₁.Δ0.open_disj_bdy h1 ⟨⟨mkThinP q.1, q.2⟩, hq⟩ }
  -- Verify `Δ_thin` properties: `hSign`, `hFin`, `hNt`, `hBal`, `hCollar_inj`, `hCore_half_disj`!
  have hΔt_core_eq : ∀ x : Euc2, discCoreMap4D Δ_thin.disc x = discCoreMap4D S₁.Δ0.disc (s1_02a_radExpand a x) := fun x => by
    change S₁.Δ0.disc.extMap (ψ4 (scaleV4D ρ_v (euc2ProdToEuc4 (x, 0)))) = _
    congr 1; unfold ψ4 scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hΔt_sign_eq : ∀ x y : Euc2, discCoreMap4D Δ_thin.disc x = discCoreMap4D Δ_thin.disc y →
      manifoldTransverseSign4D P.orient (discCoreMap4D Δ_thin.disc) (discCoreMap4D Δ_thin.disc) x y =
        manifoldTransverseSign4D P.orient (discCoreMap4D S₁.Δ0.disc) (discCoreMap4D S₁.Δ0.disc)
          (s1_02a_radExpand a x) (s1_02a_radExpand a y) := fun x y hEq => by
    have hDiff : ∀ u : Euc2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D S₁.Δ0.disc u) ∘ discCoreMap4D S₁.Δ0.disc) u := fun u =>
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D S₁.Δ0.disc u)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp u
          (S₁.Δ0.disc.contMDiff_extMap.contMDiffAt.comp u
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt))).differentiableAt (by simp)
    have hfn : discCoreMap4D Δ_thin.disc = discCoreMap4D S₁.Δ0.disc ∘ s1_02a_radExpand a := funext hΔt_core_eq
    have hEq' : discCoreMap4D S₁.Δ0.disc (s1_02a_radExpand a x) = discCoreMap4D S₁.Δ0.disc (s1_02a_radExpand a y) := by
      rwa [← hΔt_core_eq x, ← hΔt_core_eq y]
    rw [hfn, manifoldTransverseSign4D_comp_diffeo_left P.orient (hDiff _) ((s1_02a_radExpand_contDiff ha_nn).differentiable (by simp) x)
      (s1_02a_radExpand_det_pos ha_nn x).ne', ite_eq_left (s1_02a_radExpand_det_pos ha_nn x), one_mul]
    rw [manifoldTransverseSign4D_symm P.orient (discCoreMap4D S₁.Δ0.disc) (discCoreMap4D S₁.Δ0.disc ∘ s1_02a_radExpand a)
      (s1_02a_radExpand a x) y hEq']
    rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (hDiff _) ((s1_02a_radExpand_contDiff ha_nn).differentiable (by simp) y)
      (s1_02a_radExpand_det_pos ha_nn y).ne', ite_eq_left (s1_02a_radExpand_det_pos ha_nn y), one_mul]
    exact manifoldTransverseSign4D_symm P.orient (discCoreMap4D S₁.Δ0.disc) (discCoreMap4D S₁.Δ0.disc)
      (s1_02a_radExpand a y) (s1_02a_radExpand a x) hEq'.symm
  have hΔt_sign : ∀ x y : ClosedD2, x ≠ y → Δ_thin.disc.core x = Δ_thin.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D Δ_thin.disc) (discCoreMap4D Δ_thin.disc) x.1 y.1 ≠ 0 := fun x y hne hEq => by
    have hEq4 : discCoreMap4D Δ_thin.disc x.1 = discCoreMap4D Δ_thin.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    rw [hΔt_sign_eq x.1 y.1 hEq4]
    let x' : ClosedD2 := ⟨s1_02a_radExpand a x.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp x.2))⟩
    let y' : ClosedD2 := ⟨s1_02a_radExpand a y.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp y.2))⟩
    exact S₁.Δ_sign x' y' (fun h => hne (Subtype.ext (by
      have := congrArg (s1_02a_radExpandInv a) (congrArg Subtype.val h)
      simpa [x', y', s1_02a_radExpand_inv_left ha_nn] using this)))
      (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; change discCoreMap4D S₁.Δ0.disc (s1_02a_radExpand a x.1) = _; rw [← hΔt_core_eq x.1, ← hΔt_core_eq y.1]; exact hEq4)
  have hΔt_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_thin.disc.core p.1 = Δ_thin.disc.core p.2}.Finite := by
    let invC : ClosedD2 → ClosedD2 := fun w => ⟨s1_02a_radExpandInv a w.1, mem_closedBall_zero_iff.mpr (by
      have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      have hpos : 0 < 1 + a * (1 - ‖w.1‖ ^ 2) := by nlinarith [norm_nonneg w.1]
      have hge1 : 1 ≤ 1 + a * (1 - ‖w.1‖ ^ 2) := by nlinarith [norm_nonneg w.1]
      unfold s1_02a_radExpandInv
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), one_div, inv_mul_eq_div]
      rw [div_le_one (Real.sqrt_pos.mpr hpos)]
      exact hw.trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1))⟩
    refine (S₁.Δ_fin.image (fun p : ClosedD2 × ClosedD2 => (invC p.1, invC p.2))).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    let x' : ClosedD2 := ⟨s1_02a_radExpand a x.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp x.2))⟩
    let y' : ClosedD2 := ⟨s1_02a_radExpand a y.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp y.2))⟩
    refine ⟨(x', y'), ⟨fun h => hne (Subtype.ext (by
      have := congrArg (s1_02a_radExpandInv a) (congrArg Subtype.val h)
      simpa [x', y', s1_02a_radExpand_inv_left ha_nn] using this)), ?_⟩, ?_⟩
    · rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at hEq ⊢
      rwa [← hΔt_core_eq x.1, ← hΔt_core_eq y.1]
    · apply Prod.ext <;> (apply Subtype.ext; exact s1_02a_radExpand_inv_left ha_nn _)
  have hΔt_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      Δ_thin.disc.core x = Δ_thin.disc.core y → Δ_thin.disc.core x ≠ Δ_thin.disc.core z := fun x y z hxy hxz hyz hEq1 hEq2 => by
    let fC : ClosedD2 → ClosedD2 := fun u => ⟨s1_02a_radExpand a u.1,
      mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp u.2))⟩
    have hfC_inj : Injective fC := fun u v h => Subtype.ext (by
      have := congrArg (s1_02a_radExpandInv a) (congrArg Subtype.val h)
      simpa [fC, s1_02a_radExpand_inv_left ha_nn] using this)
    have hcore : ∀ u : ClosedD2, Δ_thin.disc.core u = S₁.Δ0.disc.core (fC u) := fun u => by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hΔt_core_eq u.1
    exact S₁.Δ_nt (fC x) (fC y) (fC z) (fun h => hxy (hfC_inj h)) (fun h => hxz (hfC_inj h))
      (fun h => hyz (hfC_inj h)) (by rw [← hcore, ← hcore]; exact hEq1) (by rw [← hcore, ← hcore]; exact hEq2)
  have hΔt_bal : discSelfInterSignSum P.orient Δ_thin.disc = 0 := by
    have hOrd1 : (orderedDPSet4D (discCoreMap4D S₁.Δ0.disc)).Finite := by
      refine (S₁.Δ_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
      rintro ⟨x, y⟩ ⟨hx, hy, hne, hEq⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨fun h => hne (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
    have hOrd2 : (orderedDPSet4D (discCoreMap4D Δ_thin.disc)).Finite := by
      refine (hΔt_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
      rintro ⟨x, y⟩ ⟨hx, hy, hne, hEq⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨fun h => hne (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
    rw [← S₁.Δ_bal]; unfold discSelfInterSignSum selfInterSignSum4D
    rw [dif_pos hOrd2, dif_pos hOrd1]
    congr 1
    refine Finset.sum_bij (fun p _ => (s1_02a_radExpand a p.1, s1_02a_radExpand a p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, hne, hEq⟩ := hOrd2.mem_toFinset.mp hp
      refine hOrd1.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp h1)),
        mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp h2)),
        fun h => hne (by have := congrArg (s1_02a_radExpandInv a) h; simpa [s1_02a_radExpand_inv_left ha_nn] using this),
        by rw [← hΔt_core_eq p.1, ← hΔt_core_eq p.2]; exact hEq⟩
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg (s1_02a_radExpandInv a) (Prod.mk.inj hEq).1
      have h2 := congrArg (s1_02a_radExpandInv a) (Prod.mk.inj hEq).2
      simp only [s1_02a_radExpand_inv_left ha_nn] at h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      obtain ⟨h1, h2, hne, hEq⟩ := hOrd1.mem_toFinset.mp hq
      have hpos1 : 0 < 1 + a * (1 - ‖q.1‖ ^ 2) := by nlinarith [mem_closedBall_zero_iff.mp h1, norm_nonneg q.1]
      have hpos2 : 0 < 1 + a * (1 - ‖q.2‖ ^ 2) := by nlinarith [mem_closedBall_zero_iff.mp h2, norm_nonneg q.2]
      have hle1 : ‖s1_02a_radExpandInv a q.1‖ ≤ 1 := by
        unfold s1_02a_radExpandInv
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), one_div, inv_mul_eq_div,
          div_le_one (Real.sqrt_pos.mpr hpos1)]
        exact (mem_closedBall_zero_iff.mp h1).trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [mem_closedBall_zero_iff.mp h1, norm_nonneg q.1]))
      have hle2 : ‖s1_02a_radExpandInv a q.2‖ ≤ 1 := by
        unfold s1_02a_radExpandInv
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), one_div, inv_mul_eq_div,
          div_le_one (Real.sqrt_pos.mpr hpos2)]
        exact (mem_closedBall_zero_iff.mp h2).trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [mem_closedBall_zero_iff.mp h2, norm_nonneg q.2]))
      refine ⟨(s1_02a_radExpandInv a q.1, s1_02a_radExpandInv a q.2),
        hOrd2.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr hle1, mem_closedBall_zero_iff.mpr hle2,
          fun h => hne (by have := congrArg (s1_02a_radExpand a) h; rwa [s1_02a_radExpand_inv_right ha_nn hpos1, s1_02a_radExpand_inv_right ha_nn hpos2] at this),
          by rw [hΔt_core_eq, hΔt_core_eq, s1_02a_radExpand_inv_right ha_nn hpos1, s1_02a_radExpand_inv_right ha_nn hpos2]; exact hEq⟩,
        Prod.ext (s1_02a_radExpand_inv_right ha_nn hpos1) (s1_02a_radExpand_inv_right ha_nn hpos2)⟩
    · intro p hp
      exact hΔt_sign_eq p.1 p.2 (hOrd2.mem_toFinset.mp hp).2.2.2
  have hΔt_col_inj : InjOn Δ_thin.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hs1 : scaleV4D ρ_v z₁ ∈ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ K_half ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_Δ} := by
      refine ⟨by simpa [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] using ⟨hz₁.1, hz₁.2.1⟩, ?_⟩
      simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]
      nlinarith [hz₁.2.2]
    have hs2 : scaleV4D ρ_v z₂ ∈ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ K_half ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_Δ} := by
      refine ⟨by simpa [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] using ⟨hz₂.1, hz₂.2.1⟩, ?_⟩
      simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]
      nlinarith [hz₂.2.2]
    have hsEq : scaleV4D ρ_v z₁ = scaleV4D ρ_v z₂ := hEΔ_col_inj hs1 hs2 hEq
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).1) hsEq; simpa [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have h2 : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) hsEq
      simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] at this
      exact smul_right_injective Euc2 hρv_pos.ne' this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, h1, h2]
  have hΔt_core_half : Disjoint
      (Δ_thin.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
      (Δ_thin.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖}) := by
    rw [disjoint_left]; rintro _ ⟨u₁, h1, rfl⟩ ⟨u₂, h2, hEq⟩
    have hne : u₁ ≠ u₂ := fun h => by rw [h] at h1; linarith [show ‖(u₂ : Euc2)‖ < 1 / 2 from h1, show 1 / 2 ≤ ‖(u₂ : Euc2)‖ from h2]
    let w₁ : ClosedD2 := ⟨s1_02a_radExpand a u₁.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp u₁.2))⟩
    let w₂ : ClosedD2 := ⟨s1_02a_radExpand a u₂.1, mem_closedBall_zero_iff.mpr (s1_02a_radExpand_norm_le_one ha_nn (mem_closedBall_zero_iff.mp u₂.2))⟩
    have hwne : w₁ ≠ w₂ := fun h => hne (Subtype.ext (by
      have := congrArg (s1_02a_radExpandInv a) (congrArg Subtype.val h)
      simpa [w₁, w₂, s1_02a_radExpand_inv_left ha_nn] using this))
    have hcEq : S₁.Δ0.disc.core w₁ = S₁.Δ0.disc.core w₂ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at hEq ⊢
      change discCoreMap4D S₁.Δ0.disc (s1_02a_radExpand a u₁.1) = _
      rw [← hΔt_core_eq u₁.1, ← hΔt_core_eq u₂.1]; exact hEq.symm
    exact lt_irrefl r_dp ((hψ_half u₂.1 h2).trans (hDP_le_rdp w₁ w₂ hwne hcEq).2)
  -- Step 7: Build small meridian disk `(b_m', M0')` and seam neighborhood `V_seam'` at radius `r_tiny`!
  let E_M_thin : Euc4 → M := S₁.M0.disc.extMap ∘ scaleV4D ρ_v
  have hEMt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_M_thin :=
    S₁.M0.disc.contMDiff_extMap.comp (contDiff_scaleV4D ρ_v).contMDiff
  have hEMt_eq_S1 : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 3 / 2 →
      E_M_thin z = S₁.M0.disc.framing
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr ‹_›⟩,
          ⟨ρ_v • (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg hρv_pos.le]
            have : ρ_v ≤ 1 / 2 := hρv_half_ρ2.trans (by linarith [hρ2_le1.trans hρ1_le1])
            nlinarith)⟩) := fun z h1 h2 => by
    change S₁.M0.disc.extMap (scaleV4D ρ_v z) = _
    rw [← S₁.M0.disc.extMap_eq]; congr 1
  have hEMt_inj : InjOn E_M_thin {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 3 / 2} :=
    fun z₁ hz₁ z₂ hz₂ hEq => by
      rw [hEMt_eq_S1 z₁ hz₁.1 hz₁.2, hEMt_eq_S1 z₂ hz₂.1 hz₂.2] at hEq
      have hp := S₁.M0_inj hEq
      have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := congrArg Subtype.val (Prod.mk.inj hp).1
      have h2 : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
        smul_right_injective Euc2 hρv_pos.ne' (congrArg Subtype.val (Prod.mk.inj hp).2)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, h1, h2]
  have hEMt_bij : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 3 / 2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_M_thin z) ∘ E_M_thin) z) := fun z hz1 hz2 => by
    let p_s : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1⟩,
      ⟨ρ_v • (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρv_pos.le]
        have : ρ_v ≤ 1 / 2 := hρv_half_ρ2.trans (by linarith [hρ2_le1.trans hρ1_le1])
        nlinarith)⟩)
    have hsh : scaleV4D ρ_v z = handleToEuc4 p_s := rfl
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (S₁.M0.disc.extMap (scaleV4D ρ_v z)) ∘ S₁.M0.disc.extMap) (scaleV4D ρ_v z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S₁.M0.disc.extMap (scaleV4D ρ_v z))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ S₁.M0.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S₁.M0.disc.extMap (scaleV4D ρ_v z)) ∘ S₁.M0.disc.extMap) ∘ scaleV4D ρ_v) z)
    rw [fderiv_comp z hd1 ((contDiff_scaleV4D ρ_v).differentiable (by simp) z), hsh]
    exact (S₁.M0.bij_fderiv p_s).comp (scaleV4D_bijective_fderiv hρv_pos.ne' z)
  let scaleRt : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (r_tiny • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hscRt_cd : ContDiff ℝ ∞ scaleRt :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul r_tiny).prodMk euc4SndCLM.contDiff)
  have hscRt_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scaleRt z) := fun z => by
    let invRt : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (r_tiny⁻¹ • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hinv_cd : ContDiff ℝ ∞ invRt :=
      euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul r_tiny⁻¹).prodMk euc4SndCLM.contDiff)
    have hLR : ∀ w, invRt (scaleRt w) = w := fun w => by
      dsimp only [invRt, scaleRt]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hrt_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hfd : (fderiv ℝ invRt (scaleRt z)).comp (fderiv ℝ scaleRt z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _) (hscRt_cd.differentiable (by simp) _),
        show invRt ∘ scaleRt = id from funext hLR, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scaleRt z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, hxy, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let E_M0' : Euc4 → M := E_M_thin ∘ scaleRt
  have hEM0'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_M0' := hEMt_cd.comp hscRt_cd.contMDiff
  have hEM0'_inj : Injective (fun p : StandardHandle => E_M0' (handleToEuc4 p)) := fun p q hEq => by
    have hsc1 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).2‖ ≤ 3 / 2 := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      exact ⟨by nlinarith [mem_closedBall_zero_iff.mp p.1.2], by linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    have hsc2 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 q))).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 q))).2‖ ≤ 3 / 2 := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      exact ⟨by nlinarith [mem_closedBall_zero_iff.mp q.1.2], by linarith [mem_closedBall_zero_iff.mp q.2.2]⟩
    have hsEq := hEMt_inj hsc1 hsc2 hEq
    have h1 : p.1.1 = q.1.1 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).1) hsEq
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at this
      exact smul_right_injective Euc2 hrt_pos.ne' this
    have h2 : p.2.1 = q.2.1 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) hsEq
      simpa [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hEM0'_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_M0' (handleToEuc4 p)) ∘ E_M0') (handleToEuc4 p)) := fun p => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (E_M_thin (scaleRt (handleToEuc4 p))) ∘ E_M_thin) (scaleRt (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := E_M_thin (scaleRt (handleToEuc4 p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hEMt_cd.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E_M_thin (scaleRt (handleToEuc4 p))) ∘ E_M_thin) ∘ scaleRt) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hd1 (hscRt_cd.differentiable (by simp) _)]
    refine (hEMt_bij (scaleRt (handleToEuc4 p)) ?_ ?_).comp (hscRt_bij (handleToEuc4 p))
    · simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    · simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
  have hEM0'_sub_S1M : ∀ p : StandardHandle, E_M0' (handleToEuc4 p) ∈ range S₁.M0.disc.framing := fun p => by
    have h1 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).1‖ ≤ 1 := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    have h2 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).2‖ ≤ 3 / 2 := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
    change E_M_thin (scaleRt (handleToEuc4 p)) ∈ _
    rw [hEMt_eq_S1 _ h1 h2]; exact mem_range_self _
  let b_m' : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => E_M0' (handleToEuc4 p.1)
      isEmbedding := (hEM0'_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
        (fun p q h => Subtype.ext (hEM0'_inj h)) |>.isEmbedding
      disjoint_obstacle := disjoint_left.mpr fun _ ⟨p, hp⟩ hK =>
        disjoint_left.mp S₁.M0.disc.disjoint_K (hp ▸ hEM0'_sub_S1M p.1) hK }
  let M0' : SmoothCap4D b_m' :=
    { disc := cinfFramedDisc_of_global_smooth_l4 b_m' E_M0' hEM0'_cd (fun _ => rfl)
        (disjoint_left.mpr fun _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ hK =>
          disjoint_left.mp S₁.M0.disc.disjoint_K (hEM0'_sub_S1M p) hK)
        hEM0'_bij
      bij_fderiv := hEM0'_bij
      open_disj_bdy := disjoint_left.mpr fun _ ⟨p, hp, rfl⟩ ⟨q, hq⟩ => by
        have hpq := hEM0'_inj hq.symm
        have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        rw [hpq] at hlt; linarith }
  -- Open precompact seam neighborhood `V_seam'` around `range b_m'.map` inside `range S₁.M0.disc.framing`:
  let W_ring : Set Euc4 :=
    {z : Euc4 | (3 / 4 : ℝ) * r_tiny < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < (5 / 4 : ℝ) * r_tiny ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let K_ring : Set Euc4 :=
    {z : Euc4 | (3 / 4 : ℝ) * r_tiny ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ (5 / 4 : ℝ) * r_tiny ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 3 / 2}
  have hWring_o : IsOpen W_ring :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hKring_cpt : IsCompact K_ring := by
    have hcl : IsClosed K_ring :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_ring :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  let V_seam' : Set M := E_M_thin '' W_ring
  have hVseam'_o : IsOpen V_seam' :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hWring_o hEMt_cd.contMDiffOn
      (fun z hz => hEMt_bij z (by linarith [hz.2.1]) hz.2.2.le) hWring_o Subset.rfl
  have hVseam'_bdy : range b_m'.map ⊆ V_seam' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨scaleRt (handleToEuc4 p.1), ?_, rfl⟩
    have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have h2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    simp only [W_ring, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg hrt_pos.le, h1, mul_one, mem_setOf_eq]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hClV'_sub : closure V_seam' ⊆ E_M_thin '' K_ring :=
    closure_minimal (image_mono fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
      (hKring_cpt.image hEMt_cd.continuous).isClosed
  have hKring_sub_M0 : E_M_thin '' K_ring ⊆ range S₁.M0.disc.framing := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hEMt_eq_S1 z (by linarith [hz.2.1]) hz.2.2]; exact mem_range_self _
  have hClV'_cpt : IsCompact (closure V_seam') :=
    (hKring_cpt.image hEMt_cd.continuous).of_isClosed_subset isClosed_closure hClV'_sub
  have hClV'_nBase : Disjoint (closure V_seam') T6.baseCarrier :=
    Disjoint.mono_left hClV'_sub (hM0_ann_nBase.mono_left (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨scaleV4D ρ_v z, ⟨?_, ?_, ?_⟩, rfl⟩
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hz.1]
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hz.2.1]
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]; nlinarith [hz.2.2]))
  have hClV'_nK : Disjoint (closure V_seam') K_avoid :=
    Disjoint.mono_left hClV'_sub (hM0_small_nK.mono_left (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨scaleV4D ρ_v z, ⟨?_, ?_⟩, rfl⟩
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hz.2.1]
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]; nlinarith [hz.2.2]))
  have hM0'_nK : Disjoint (range M0'.disc.framing) K_avoid :=
    hM0_small_nK.mono_left (by
      rintro _ ⟨p, rfl⟩
      refine ⟨scaleV4D ρ_v (scaleRt (handleToEuc4 p)), ⟨?_, ?_⟩, rfl⟩
      · simp only [scaleV4D, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2]
      · simp only [scaleV4D, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2])
  -- Step 8: Glue the embedded `M0`-annulus onto `Δ_thin` via `s1_02a_attach_annulus_balanced` → `Δ0'`!
  obtain ⟨U_M0, hUM0_o, hUM0_sub, hUM0_bij⟩ := S₁.M0.exists_open_bij_fderiv
  let U_out0 : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + r_tiny / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  have hUout0_o : IsOpen U_out0 :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  let ann4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (s1_02a_annMap r_tiny (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F_out : Euc4 → M := E_M_thin ∘ ann4
  have hUout0_pos : ∀ z ∈ U_out0, (euc4ToEuc2Prod z).1 ≠ 0 ∧ 0 < 1 - 2 * (1 - r_tiny) * (‖(euc4ToEuc2Prod z).1‖ - 1) :=
    fun z hz => ⟨norm_pos_iff.mp (by linarith [hz.1]), by nlinarith [hz.2.1]⟩
  have hann4_cd0 : ContDiffOn ℝ ∞ ann4 U_out0 := fun z hz =>
    (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((s1_02a_annMap_contDiffAt (r_tiny := r_tiny) (hUout0_pos z hz).1).comp z euc4FstCLM.contDiff.contDiffAt).prodMk
        euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt
  let U_out : Set Euc4 := U_out0 ∩ (scaleV4D ρ_v ∘ ann4) ⁻¹' U_M0
  have hUout_o : IsOpen U_out :=
    ((contDiff_scaleV4D ρ_v).continuous.comp_continuousOn hann4_cd0.continuousOn).isOpen_inter_preimage hUout0_o hUM0_o
  have hAnn_bounds : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      r_tiny ≤ ‖(euc4ToEuc2Prod (ann4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (ann4 z)).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (ann4 z)).2‖ ≤ 1 := fun z h1 h2 hv => by
    have hzu : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hzp : 0 < 1 - 2 * (1 - r_tiny) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by nlinarith
    have hna : ‖(euc4ToEuc2Prod (ann4 z)).1‖ = 1 - 2 * (1 - r_tiny) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by
      simp only [ann4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact s1_02a_annMap_norm hzu hzp
    refine ⟨by nlinarith, by nlinarith, by simpa [ann4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have hb := hAnn_bounds z h1 h2 hv
    refine ⟨⟨by linarith, by linarith, by linarith⟩, hUM0_sub ⟨?_, ?_⟩⟩
    · simpa [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hb.2.1
    · simp only [Function.comp_apply, scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg hρv_pos.le]
      nlinarith [hb.2.2]
  have hann4_cd : ContDiffOn ℝ ∞ ann4 U_out := hann4_cd0.mono inter_subset_left
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    hEMt_cd.contMDiffOn.comp hann4_cd.contMDiffOn (fun _ _ => mem_univ _)
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    obtain ⟨hzu, hzp⟩ := hUout0_pos z hz.1
    have hnorm_ann : ‖s1_02a_annMap r_tiny (euc4ToEuc2Prod z).1‖ = 1 - 2 * (1 - r_tiny) * (‖(euc4ToEuc2Prod z).1‖ - 1) :=
      s1_02a_annMap_norm hzu hzp
    have hann4_bij : Function.Bijective (fderiv ℝ ann4 z) := by
      let ann4Inv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (s1_02a_annMapInv r_tiny (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
      have hne_img : s1_02a_annMap r_tiny (euc4ToEuc2Prod z).1 ≠ 0 := by rw [← norm_pos_iff, hnorm_ann]; exact hzp
      have hInv_cd : ContDiffAt ℝ ∞ ann4Inv (ann4 z) :=
        euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (ann4 z)
          (((s1_02a_annMapInv_contDiffAt (r_tiny := r_tiny) (by simpa [ann4, euc4ToEuc2Prod_euc2ProdToEuc4] using hne_img)).comp
            (ann4 z) euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
      have hev : (ann4Inv ∘ ann4) =ᶠ[𝓝 z] id := by
        filter_upwards [hUout0_o.mem_nhds hz.1] with w hw
        dsimp only [Function.comp_apply, ann4Inv, ann4, id_eq]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, s1_02a_annMap_inv_left (by linarith) (hUout0_pos w hw).1 (hUout0_pos w hw).2]
        exact euc2ProdToEuc4_euc4ToEuc2Prod w
      have hfd : (fderiv ℝ ann4Inv (ann4 z)).comp (fderiv ℝ ann4 z) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp z (hInv_cd.differentiableAt (by simp)) ((hann4_cd0.contDiffAt (hUout0_o.mem_nhds hz.1)).differentiableAt (by simp)),
          hev.fderiv_eq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ ann4 z) := fun x y hxy => by
        have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
        have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
        rw [← hx, hxy, hy]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hsc_bij : Function.Bijective (fderiv ℝ (scaleV4D ρ_v ∘ ann4) z) := by
      rw [fderiv_comp z ((contDiff_scaleV4D ρ_v).differentiable (by simp) _)
        ((hann4_cd.contDiffAt (hUout_o.mem_nhds hz)).differentiableAt (by simp))]
      exact (scaleV4D_bijective_fderiv hρv_pos.ne' (ann4 z)).comp hann4_bij
    have hd_ext : DifferentiableAt ℝ (chartAt Euc4 (S₁.M0.disc.extMap (scaleV4D ρ_v (ann4 z))) ∘ S₁.M0.disc.extMap)
        (scaleV4D ρ_v (ann4 z)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S₁.M0.disc.extMap (scaleV4D ρ_v (ann4 z)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          S₁.M0.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd_sc : DifferentiableAt ℝ (scaleV4D ρ_v ∘ ann4) z :=
      ((contDiff_scaleV4D ρ_v).differentiable (by simp) _).comp z
        ((hann4_cd.contDiffAt (hUout_o.mem_nhds hz)).differentiableAt (by simp))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S₁.M0.disc.extMap (scaleV4D ρ_v (ann4 z))) ∘ S₁.M0.disc.extMap) ∘
      (scaleV4D ρ_v ∘ ann4)) z)
    rw [fderiv_comp z hd_ext hd_sc]
    exact (hUM0_bij (scaleV4D ρ_v (ann4 z)) hz.2).comp hsc_bij
  have hFout_inj : InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hb1 := hAnn_bounds z₁ hz₁.1 hz₁.2.1 hz₁.2.2
    have hb2 := hAnn_bounds z₂ hz₂.1 hz₂.2.1 hz₂.2.2
    have haEq : ann4 z₁ = ann4 z₂ :=
      hEMt_inj ⟨hb1.2.1, by linarith [hb1.2.2]⟩ ⟨hb2.2.1, by linarith [hb2.2.2]⟩ hEq
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have ha1 : s1_02a_annMap r_tiny (euc4ToEuc2Prod z₁).1 = s1_02a_annMap r_tiny (euc4ToEuc2Prod z₂).1 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).1) haEq
        simpa [ann4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have := congrArg (s1_02a_annMapInv r_tiny) ha1
      rw [s1_02a_annMap_inv_left (by linarith) (norm_pos_iff.mp (by linarith [hz₁.1])) (by nlinarith [hz₁.2.1]),
        s1_02a_annMap_inv_left (by linarith) (norm_pos_iff.mp (by linarith [hz₂.1])) (by nlinarith [hz₂.2.1])] at this
      exact this
    have h2 : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) haEq
      simpa [ann4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, h1, h2]
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_thin.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hann_p : ann4 (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      simp only [ann4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, s1_02a_annMap, hp1]
      norm_num
    change E_M_thin (ann4 (handleToEuc4 p.1)) = S₁.b_m.map ⟨mkThinP p.1, p.2⟩
    rw [hann_p, hEMt_eq_S1 (handleToEuc4 p.1)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1.2 : Euc2)‖ ≤ 3 / 2))]
    have hmk : (⟨(euc4ToEuc2Prod (handleToEuc4 p.1)).1, _⟩, ⟨ρ_v • (euc4ToEuc2Prod (handleToEuc4 p.1)).2, _⟩) = mkThinP p.1 := by
      apply Prod.ext <;> (apply Subtype.ext; simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mkThinP])
    rw [hmk]; exact S₁.M0.disc.agrees_boundary ⟨mkThinP p.1, p.2⟩
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_m'.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hann_p : ann4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = scaleRt (handleToEuc4 p.1) := by
      simp only [ann4, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, s1_02a_annMap,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hp1, mul_one]
      congr 1; rw [smul_smul]; congr 1; ring
    change E_M_thin (ann4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2)))) = E_M_thin (scaleRt (handleToEuc4 p.1))
    rw [hann_p]
  have hΔt_open_sub_S1 : Δ_thin.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      S₁.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    change E_Δt (handleToEuc4 p) ∈ _
    rw [hEΔt_eq_S1 p]
    exact ⟨_, mem_ball_zero_iff.mpr (s1_02a_radExpand_norm_lt_one ha_nn (mem_ball_zero_iff.mp hp)), rfl⟩
  have hDisj_in_out : Disjoint
      (Δ_thin.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [disjoint_left]; rintro _ hΔ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have hΔ1 := hΔt_open_sub_S1 hΔ
    rcases eq_or_lt_of_le h1 with heq1 | hlt1
    · let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr heq1.symm.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr heq1.symm⟩
      have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hb_mem : F_out z ∈ range S₁.b_m.map := by
        rw [← hz_eq, hAgree_in p]; exact ⟨⟨mkThinP p.1, p.2⟩, rfl⟩
      exact disjoint_left.mp S₁.Δ0.open_disj_bdy hΔ1 hb_mem
    · have hb := hAnn_bounds z h1 h2 hv
      have hna_lt1 : ‖(euc4ToEuc2Prod (ann4 z)).1‖ < 1 := by
        simp only [ann4, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [s1_02a_annMap_norm (norm_pos_iff.mp (by linarith)) (by nlinarith)]
        nlinarith
      have hM1 : F_out z ∈ S₁.M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        change E_M_thin (ann4 z) ∈ _
        rw [hEMt_eq_S1 (ann4 z) hb.2.1 (by linarith [hb.2.2])]
        exact ⟨_, mem_ball_zero_iff.mpr hna_lt1, rfl⟩
      exact disjoint_left.mp S₁.Δ_open_disj_M hΔ1 hM1
  have hFout_ann_sub_M0 : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ range S₁.M0.disc.framing := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have hb := hAnn_bounds z h1 h2 hv
    change E_M_thin (ann4 z) ∈ _
    rw [hEMt_eq_S1 (ann4 z) hb.2.1 (by linarith [hb.2.2])]; exact mem_range_self _
  have hOut_disj_K : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) OG.obstacleWExt :=
    S₁.M0.disc.disjoint_K.mono_left hFout_ann_sub_M0
  have hM0'_sub_S1Mopen : range M0'.disc.framing ⊆ S₁.M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, rfl⟩
    change E_M_thin (scaleRt (handleToEuc4 p)) ∈ _
    have h1 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).1‖ < 1 := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    rw [hEMt_eq_S1 (scaleRt (handleToEuc4 p)) h1.le
      (by simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2])]
    exact ⟨_, mem_ball_zero_iff.mpr h1, rfl⟩
  have hIn_disj_bout : Disjoint
      (Δ_thin.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_m'.map) :=
    S₁.Δ_open_disj_M.mono hΔt_open_sub_S1
      ((by rintro _ ⟨p, rfl⟩; exact ⟨p.1, M0'.disc.agrees_boundary p⟩ : range b_m'.map ⊆ range M0'.disc.framing).trans
        hM0'_sub_S1Mopen)
  have hFout_open_disj_M0' : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) (range M0'.disc.framing) := by
    rw [disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ ⟨p, hp⟩
    have hb := hAnn_bounds z h1 h2.le hv
    have hgt : r_tiny < ‖(euc4ToEuc2Prod (ann4 z)).1‖ := by
      simp only [ann4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [s1_02a_annMap_norm (norm_pos_iff.mp (by linarith)) (by nlinarith)]
      nlinarith
    have hsc1 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).1‖ ≤ r_tiny := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    have hsc2 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).2‖ ≤ 3 / 2 := by
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
    have haEq := hEMt_inj ⟨hb.2.1, by linarith [hb.2.2]⟩ ⟨by linarith, hsc2⟩ hp.symm
    rw [haEq] at hgt; linarith
  have hOut_open_disj_bout : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) (range b_m'.map) :=
    hFout_open_disj_M0'.mono_right (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, M0'.disc.agrees_boundary p⟩)
  let V_glue : Set M := S₁.V_seam \ (range M0'.disc.framing ∪ T6.baseCarrier)
  have hVglue_o : IsOpen V_glue :=
    S₁.V_seam_open.sdiff ((isCompact_range M0'.disc.framing.continuous).isClosed.union T6.isCompact_baseCarrier.isClosed)
  have hVglue_bin : range b_thin.map ⊆ V_glue := by
    rintro _ ⟨p, rfl⟩
    refine ⟨S₁.V_seam_bdy ⟨⟨mkThinP p.1, p.2⟩, rfl⟩, ?_⟩
    rintro (hM | hB)
    · rcases hM with ⟨q, hq⟩
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hb_eq : b_thin.map p = E_M_thin (handleToEuc4 p.1) := by
        have := hAgree_in p
        have hann_p : ann4 (handleToEuc4 p.1) = handleToEuc4 p.1 := by
          simp only [ann4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, s1_02a_annMap, hp1]; norm_num
        change E_M_thin (ann4 (handleToEuc4 p.1)) = _ at this
        rw [hann_p] at this; exact this.symm
      have haEq := hEMt_inj
        ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
         by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1.2 : Euc2)‖ ≤ 3 / 2)⟩
        ⟨by simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
            nlinarith [mem_closedBall_zero_iff.mp q.1.2],
         by simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.2.2]⟩
        (hb_eq.symm.trans hq.symm)
      have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) haEq
      simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp1, norm_smul, Real.norm_of_nonneg hrt_pos.le] at h1
      nlinarith [mem_closedBall_zero_iff.mp q.1.2]
    · exact disjoint_left.mp S₁.Δ_clV_disj_base (Or.inr (subset_closure (S₁.V_seam_bdy ⟨⟨mkThinP p.1, p.2⟩, rfl⟩))) hB
  have hVglue_K : Disjoint V_glue OG.obstacleWExt :=
    S₁.V_seam_cl_obs.mono_left (sdiff_subset.trans subset_closure)
  have hVglue_M0' : Disjoint V_glue (range M0'.disc.framing) :=
    disjoint_left.mpr fun _ hv hm => hv.2 (Or.inl hm)
  have hVglue_bout : Disjoint V_glue (range b_m'.map) :=
    hVglue_M0'.mono_right (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, M0'.disc.agrees_boundary p⟩)
  obtain ⟨Δ0', hΔ0'_rng, hΔ0'_open, hΔ0'_sign, hΔ0'_fin, hΔ0'_nt, hΔ0'_bal_eq⟩ :=
    s1_02a_attach_annulus_balanced P.orient Δ_thin hΔt_sign hΔt_fin hΔt_nt hΔt_col_inj hΔt_core_half
      hUout_o hOut_sub hFout_cd hFout_bij hFout_inj hAgree_in hAgree_out
      hDisj_in_out hOut_disj_K hIn_disj_bout hOut_open_disj_bout
      V_glue hVglue_o hVglue_bin hVglue_K hVglue_bout
  -- Step 9: Assemble `S' : P1BStep3Stage2DualSphere T6 dec i₁` and check all inclusions & disjointness!
  have hΔ0'_sub_S1car : range Δ0'.disc.framing ⊆ range S₁.Δ0.disc.framing ∪ range S₁.M0.disc.framing ∪ closure S₁.V_seam := by
    refine hΔ0'_rng.trans (union_subset (union_subset ?_ ?_) ?_)
    · rintro _ ⟨p, rfl⟩; left; left; change E_Δt (handleToEuc4 p) ∈ _; rw [hEΔt_eq_S1 p]; exact mem_range_self _
    · exact hFout_ann_sub_M0.trans (subset_union_right.trans subset_union_left)
    · exact (sdiff_subset.trans subset_closure).trans subset_union_right
  have hFout_ann_nBase : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) T6.baseCarrier :=
    hM0_ann_nBase.mono_left (by
      rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
      have hb := hAnn_bounds z h1 h2 hv
      refine ⟨scaleV4D ρ_v (ann4 z), ⟨?_, ?_, ?_⟩, rfl⟩
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hb.1]
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.1
      · simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]
        nlinarith [hb.2.2])
  have hΔ0'_nBase : Disjoint (range Δ0'.disc.framing) T6.baseCarrier :=
    Disjoint.mono_left hΔ0'_rng (Disjoint.union_left (Disjoint.union_left
      ((S₁.Δ_clV_disj_base.mono_left subset_union_left).mono_left (by
        rintro _ ⟨p, rfl⟩; change E_Δt (handleToEuc4 p) ∈ _; rw [hEΔt_eq_S1 p]; exact mem_range_self _))
      hFout_ann_nBase)
      (disjoint_left.mpr fun _ hv hb => hv.2 (Or.inr hb)))
  have hM0'_col_nBase : Disjoint (M0'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) T6.baseCarrier :=
    hM0_ann_nBase.mono_left (by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨scaleV4D ρ_v (scaleRt (handleToEuc4 p)), ⟨?_, ?_, ?_⟩, rfl⟩
      · simp only [scaleV4D, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
        nlinarith [show (2 / 3 : ℝ) ≤ ‖(p.1 : Euc2)‖ from hp]
      · simp only [scaleV4D, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2]
      · simp only [scaleV4D, scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρv_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2])
  have hM0'_core_eq : ∀ u : Euc2, discCoreMap4D M0'.disc u = discCoreMap4D S₁.M0.disc (r_tiny • u) := fun u => by
    change S₁.M0.disc.extMap (scaleV4D ρ_v (scaleRt (euc2ProdToEuc4 (u, 0)))) = _
    congr 1; unfold scaleV4D scaleRt; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hM0'_hit_transv : manifoldTransverseSign4D P.orient (discCoreMap4D S₁.F_patch) (discCoreMap4D M0'.disc) S₁.x_end 0 ≠ 0 := by
    let Lrt : Euc2 →L[ℝ] Euc2 := r_tiny • ContinuousLinearMap.id ℝ Euc2
    have hLdet : LinearMap.det Lrt.toLinearMap = r_tiny ^ 2 := by
      have hEq : Lrt.toLinearMap = r_tiny • LinearMap.id := rfl
      rw [hEq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]; ring
    have hLpos : 0 < LinearMap.det (fderiv ℝ Lrt 0).toLinearMap := by rw [Lrt.fderiv, hLdet]; positivity
    have hM0_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D S₁.M0.disc 0) ∘ discCoreMap4D S₁.M0.disc) 0 :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D S₁.M0.disc 0)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp 0
          (S₁.M0.disc.contMDiff_extMap.contMDiffAt.comp 0
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt))).differentiableAt (by simp)
    have hHit0 : discCoreMap4D M0'.disc 0 = discCoreMap4D S₁.F_patch S₁.x_end := by
      rw [hM0'_core_eq 0, smul_zero]; exact S₁.M_hit_eq
    have hfn : discCoreMap4D M0'.disc = discCoreMap4D S₁.M0.disc ∘ Lrt := funext hM0'_core_eq
    rw [manifoldTransverseSign4D_symm P.orient (discCoreMap4D S₁.F_patch) (discCoreMap4D M0'.disc) S₁.x_end 0 hHit0.symm]
    rw [hfn, manifoldTransverseSign4D_comp_diffeo_left P.orient (by simpa [Lrt] using hM0_diff) Lrt.differentiableAt hLpos.ne',
      ite_eq_left hLpos, one_mul]
    simp only [Lrt, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_zero]
    rw [← manifoldTransverseSign4D_symm P.orient (discCoreMap4D S₁.F_patch) (discCoreMap4D S₁.M0.disc) S₁.x_end 0 S₁.M_hit_eq.symm]
    exact S₁.M_hit_transv
  let S' : P1BStep3Stage2DualSphere T6 dec i₁ :=
    { S₁ with
      b_m := b_m'
      Δ0 := Δ0'
      M0 := M0'
      V_seam := V_seam'
      M_clV_sub_W := (union_subset (fun _ ⟨p, hp⟩ => hp ▸ hEM0'_sub_S1M p) (hClV'_sub.trans hKring_sub_M0)).trans
        (subset_union_left.trans S₁.M_clV_sub_W)
      V_seam_open := hVseam'_o
      V_seam_bdy := hVseam'_bdy
      V_seam_cpt_cl := hClV'_cpt
      V_seam_cl_obs := S₁.M0.disc.disjoint_K.mono_left (hClV'_sub.trans hKring_sub_M0)
      M0_inj := hEM0'_inj
      Δ_open_disj_M := Disjoint.mono_left hΔ0'_open (Disjoint.union_left (Disjoint.union_left
        (S₁.Δ_open_disj_M.mono hΔt_open_sub_S1 ((image_subset_range _ _).trans hM0'_sub_S1Mopen))
        (hFout_open_disj_M0'.mono_right (image_subset_range _ _)))
        (hVglue_M0'.mono_right (image_subset_range _ _)))
      Δ_sign := hΔ0'_sign
      Δ_fin := hΔ0'_fin
      Δ_nt := hΔ0'_nt
      Δ_bal := hΔ0'_bal_eq.trans hΔt_bal
      Δ_obs := Δ0'.disc.disjoint_K
      Δ_clV_disj_base := hΔ0'_nBase.union_left hClV'_nBase
      M_col_disj_base := hM0'_col_nBase
      M_hit_eq := by rw [hM0'_core_eq 0, smul_zero]; exact S₁.M_hit_eq
      M_hit_transv := hM0'_hit_transv
      M_hit_uniq := fun w u hEq => by
        let w' : ClosedD2 := ⟨r_tiny • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hrt_pos.le]; nlinarith [mem_closedBall_zero_iff.mp w.2])⟩
        have hEq' : S₁.M0.disc.core w' = S₁.F_patch.core u := by
          rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at hEq ⊢
          rw [← hM0'_core_eq w.1]; exact hEq
        obtain ⟨hw', hu⟩ := S₁.M_hit_uniq w' u hEq'
        exact ⟨smul_eq_zero.mp hw' |>.resolve_left hrt_pos.ne', hu⟩
      M_base_loc := fun p hp => by
        change E_M_thin (scaleRt (handleToEuc4 p)) ∈ _ at hp ⊢
        have h1 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).1‖ ≤ 1 := by
          simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrt_pos.le]
          nlinarith [mem_closedBall_zero_iff.mp p.1.2]
        have h2 : ‖(euc4ToEuc2Prod (scaleRt (handleToEuc4 p))).2‖ ≤ 3 / 2 := by
          simp only [scaleRt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
        rw [hEMt_eq_S1 _ h1 h2] at hp ⊢
        exact S₁.M_base_loc _ hp }
  have hS'_mvf_sub_S1 : S'.mvfClosedCarrier ⊆ S₁.mvfClosedCarrier :=
    union_subset (union_subset ((fun _ ⟨p, hp⟩ => hp ▸ hEM0'_sub_S1M p).trans (subset_union_left.trans subset_union_left))
      ((hClV'_sub.trans hKring_sub_M0).trans (subset_union_left.trans subset_union_left))) subset_union_right
  have hS'_car_sub_S1 : S'.closedCarrier ⊆ S₁.closedCarrier :=
    union_subset (union_subset (union_subset (hΔ0'_sub_S1car.trans subset_union_left)
      ((fun _ ⟨p, hp⟩ => hp ▸ hEM0'_sub_S1M p).trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      ((hClV'_sub.trans hKring_sub_M0).trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      subset_union_right
  refine ⟨S', hS'_car_sub_S1.trans hS1_car, hS'_mvf_sub_S1.trans hS1_mvf,
    (hM0'_nK.union_left hClV'_nK).union_left hS1_F_disj⟩

/-! ## Section 4 — Global Corollary: Thin `P0.S_raw` Off Far Tori AND All Parent Disks `S0.D_parent` -/

private lemma s1_02a_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma s1_02a_Fpatch_core_sub_r2
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    range S.F_patch.core ⊆ T6.Φ '' (dec.r₂ i₁).surface.image := by
  rintro _ ⟨x, rfl⟩
  rw [(S.z_props x).2]
  have hsrc : S.z_patch x ∈ (dec.r₂ i₁).surface.sites.planeChartSource :=
    s1_02a_rem34_sub_chart _ (S.z_props x).1.2
  have hmem : (dec.r₂ i₁).surface.sites.planeInclusion (S.z_patch x) ∈ (dec.r₂ i₁).surface.sites.surface :=
    ((dec.r₂ i₁).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props x).1.1).le)
  exact ⟨_, ⟨_, hmem, rfl⟩, rfl⟩

set_option maxHeartbeats 1800000 in
/-- **Global Parent-Disk-Clear Thinning (`p1bStep3_uniDual_s1_thin_P0_avoid_parents`)**:
Upgrades `cdxUltra3A_thin_precontractData P0` via equator-slide thinning so that the resulting
`P0_tiny : P1BStep3Prop181Step0Data C1 S0`:
1. Preserves all carrier monotonicity, `U_clean`, `W_pi1_clean`, and far-torus disjointness;
2. Places every `(P0_tiny.S_raw k i₁).mvfClosedCarrier` inside the guarded Stage-1/2 room
   `(C1.T6 k).Φ '' U_k` (`Disjoint U_k (cdxUltra3A_parentDiskObstacle S0 k)`), so BOTH `P0_tiny`
   AND any further thinning `Q.P0_thin` from `cdxUltra3A_prepared_lifts` satisfy
   `∀ k j, Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1)) (cdxS1_protectedDomain P0' k)`! -/
theorem p1bStep3_uniDual_s1_thin_P0_avoid_parents
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    (P0 : P1BStep3Prop181Step0Data C1 S0) :
    ∃ P0_tiny : P1BStep3Prop181Step0Data C1 S0,
      (∀ k i₁, (P0_tiny.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier) ∧
      (∀ k i₁, (P0_tiny.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier) ∧
      (∀ k i₁ l j₁, Disjoint (P0_tiny.S_raw k i₁).closedCarrier
        (cdxUltra3A_farTori (C1.T6 l) (S0.dec l) j₁)) ∧
      (∀ k, ∃ U : Set complexTwoSpace, U ⊆ (C1.T6 k).W ∧
        Disjoint U (cdxUltra3A_parentDiskObstacle S0 k) ∧
        ∀ i₁, (P0_tiny.S_raw k i₁).mvfClosedCarrier ⊆ (C1.T6 k).Φ '' U) ∧
      (∀ k j, Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
        (cdxS1_protectedDomain P0_tiny k)) ∧
      P0_tiny.U_clean = P0.U_clean ∧ P0_tiny.W_pi1_clean = P0.W_pi1_clean := by
  classical
  obtain ⟨P0_far, hC_far, hM_far, hFar, hUeq, hWeq⟩ := cdxUltra3A_thin_precontractData P0
  choose U_k _ _ hU_r2 _ hU_clW hU_disj hΦU_o _ using fun k => cdxUltra3A_guarded_stage12_room S0 k
  have hThin : ∀ k i₁, ∃ S' : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁,
      S'.closedCarrier ⊆ (P0_far.S_raw k i₁).closedCarrier ∧
      S'.mvfClosedCarrier ⊆ (P0_far.S_raw k i₁).mvfClosedCarrier ∧
      S'.mvfClosedCarrier ⊆ (C1.T6 k).Φ '' U_k k := fun k i₁ => by
    have hCore_disj : Disjoint (range (P0_far.S_raw k i₁).F_patch.core) ((C1.T6 k).Φ '' U_k k)ᶜ :=
      disjoint_compl_right_iff_subset.mpr ((s1_02a_Fpatch_core_sub_r2 (P0_far.S_raw k i₁)).trans (image_mono (hU_r2 k i₁)))
    obtain ⟨S', hC, hM, hD⟩ :=
      p1bStep3_uniDual_s1_shrink_Sraw_M0_avoid (P0_far.S_raw k i₁) (hΦU_o k).isClosed_compl hCore_disj
    exact ⟨S', hC, hM, disjoint_compl_right_iff_subset.mp hD⟩
  choose S' hC' hM' hSubU using hThin
  let P0_tiny : P1BStep3Prop181Step0Data C1 S0 :=
    { P0_far with
      S_raw := S'
      S_raw_foreign_base := fun k i₁ l hne => (P0_far.S_raw_foreign_base k i₁ l hne).mono_left (hC' k i₁)
      S_raw_MVF_disj_cap7 := fun k i₁ l t => (P0_far.S_raw_MVF_disj_cap7 k i₁ l t).mono_left (hM' k i₁)
      S_raw_MVF_disj_h2 := fun k i₁ i₁' i₂ => (P0_far.S_raw_MVF_disj_h2 k i₁ i₁' i₂).mono_left (hM' k i₁)
      S_raw_mixed := fun k i₁ x hx => P0_far.S_raw_mixed k i₁ x (hC' k i₁ hx)
      U_clean_disj_Sraw := fun k i₁ l j₁ => (P0_far.U_clean_disj_Sraw k i₁ l j₁).mono_right (hC' l j₁) }
  have hU_subW : ∀ k, U_k k ⊆ (C1.T6 k).W := fun k => subset_closure.trans (hU_clW k)
  have hU_disj' : ∀ k, Disjoint (U_k k) (cdxUltra3A_parentDiskObstacle S0 k) :=
    fun k => (hU_disj k).mono_left subset_closure
  refine ⟨P0_tiny, fun k i₁ => (hC' k i₁).trans (hC_far k i₁), fun k i₁ => (hM' k i₁).trans (hM_far k i₁),
    fun k i₁ l j₁ => (hFar k i₁ l j₁).mono_left (hC' k i₁),
    fun k => ⟨U_k k, hU_subW k, hU_disj' k, hSubU k⟩,
    fun k => cdxUltra3A_source_guard_of_stage12_room S0 P0_tiny k (hU_subW k) (hU_disj' k) (hSubU k),
    hUeq, hWeq⟩

end ShrinkSrawM0
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_s1_shrink_Sraw_M0_avoid
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_s1_thin_P0_avoid_parents
