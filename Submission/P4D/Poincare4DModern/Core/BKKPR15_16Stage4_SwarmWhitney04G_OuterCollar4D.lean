import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04F_OuterCollarAndStage34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyDiscGlueBandMargin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TransverseTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01B_Psi2AndCollarEmbed4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04G — Unconditional `SwarmW04FCollarData` and `Stage3CleanDualOutput`

Constructs `SwarmW04FCollarData` unconditionally and discharges `Stage3CleanDualOutput` (keeping the
exact disc and dual cores of the piece-scale Casson datum `A`) and `SwarmW02WhitneyDiscObligation`
via `swarmW04F_stage3_of_exists_collar`.

## Mathematical construction

1. **Euclidean handle and core reparametrisation (`Section 1`)**:
   - `swarmW04G_close2CollarEmbed_bidisc_mem_thickening`: `close2CollarEmbed r_e` maps the full open
     bidisc `close2BidiscDomain = {‖u‖ < 5/4, ‖v‖ < 5/4}` into `Metric.thickening r_e parabLens4D`.
   - `swarmW04GHandleMap r_e`: globally `C^∞` map `Euc4 → Euc4` defined by composing
     `close2CollarEmbed r_e` with `((1/2) • swarmW04DSqR (17/16) (1/16) u, swarmW04DSqR (17/16) (1/16) v)`.
     It lands everywhere in `Metric.thickening r_e parabLens4D`, agrees with
     `close2CollarEmbed r_e ((1/2) • u, v)` on `{‖u‖ < 17/16, ‖v‖ < 17/16}` (an open neighbourhood of
     `StandardHandle`), and has bijective `fderiv` there.
   - `swarmW04GCoreParam r_e u = close2Psi2 r_e (close2RadU ((1/2) • u))`: globally `C^∞`, globally
     injective, everywhere bijective `fderiv`, mapping `ClosedD2` into `parabLensInt2D` and
     `BoundaryS1` into `Metric.thickening (r_e / 2) parabLensBdry2D`.
   - `swarmW04G_exists_dp_margin`: extracts a positive margin `δ_dp > 0` separating all finitely many
     interior double points of `W.wCore` from `parabLensBdry2D`.

2. **Whole-interior generic A4 Whitney family (`Section 2`)**:
   - For each Whitney pair `k`, shrinks A4's oriented collar chart `Φ_col` to a clean collar radius
     `ρ ≤ min ρ_cl (min (D.stripRadius k) c₀)` where `Φ_col z ∈ stage3WhitneyObstacle P A.F` iff
     `z ∈ Set.range parabSheetF ∪ Set.range parabSheetG`, and calls
     `exists_framed_whitney_disc_on_collar_band_margin_4d` with closed band-avoidance set
     `Q = (⋃ i, Set.range (A.F i).core) ∪ (⋃ i, Set.range (A.G i).core)` and the finite surface and
     Casson double-point probes.
   - The transition band avoids `Q` completely. In the outer collar region, `W.wCore` avoids all
     `G'` cores (`N_avoid`), avoids `parabSheetF`, and meets `parabSheetG` only at the `|m|` explicit
     boundary-twist slots, where `collarTwistMap_core_transverse_parabSheetG`,
     `stage3_model_transverse_transport`, `stage3_transverse_transfer_right`, and
     `swarmW04B_window_partner` prove exact transversality to `A.F secondDisc` and uniqueness of the
     `F'` preimage (excluding Casson double points).
   - Packaged as `SwarmW04GWholeFamily A` extending `SwarmW04EGPFamily A` (`swarmW04G_exists_wholeFamily`).

3. **Matched smooth outer collar + tubed Whitney disc (`Section 3`)**:
   - Chooses `r_e ≤ min (δ_dp / 2) (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4)))` so that
     `collarExt z = Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e z))` gives an embedded
     `OuterWhitneyCollar4D b_W b_W_K` inside `interior (F.N k)` containing both paired double points
     (`pair_in_collar`).
   - The inner disc `D₀` built from `W.Ψ_W ∘ swarmW04GHandleMap r_e` matches `b_W` pointwise on
     `attachingRegion`, stays inside `W.Ψ_W '' Metric.thickening W.r_W parabLens4D`, and satisfies all
     eleven fields of `SwarmW04EDiscGP0 A D₀`.
   - Module `04E8`'s `swarmW04E_exists_dpAvoid` and Module `04E5`'s `swarmW04E_whitney_of_discGP`
     tube all `F'` hits into `G'` push-offs while keeping `b_W` fixed verbatim.

4. **Global assembly (`Section 4`)**:
   - `swarmW04G_exists_collarData`: builds `F : SwarmW04EGPFamily A`, `b_W`, `Wd`, all five Whitney
     fields, and `SwarmW04FCollarData F b_W`.
   - **`swarmW04G_exists_stage3CleanDualOutput`**: unconditional `Stage3CleanDualOutput` keeping the
     exact disc and dual cores of `A`, via `swarmW04F_stage3_of_exists_collar`.
   - **`swarmW04G_whitneyDiscObligation`**: unconditionally proves `SwarmW02WhitneyDiscObligation`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Euclidean Handle Parametrisation, Core Map & Double-Point Margin -/

section EuclideanModel

private lemma swarmW04G_parabLensBdry4D_subset_parabLens4D :
    parabLensBdry4D ⊆ parabLens4D := by
  intro z ⟨h0, h3, h1, hpar⟩
  have hsq : z 1 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (z 1), h1]
  rcases hpar with hF | hG
  · exact ⟨h0, h3, h1, hF.ge, by linarith⟩
  · exact ⟨h0, h3, h1, by linarith, hG.le⟩

lemma swarmW04G_topTwistDiffeo_mem_sheets_iff (m : ℤ) {z : Euc4}
    (hinv : topTwistDiffeo (-m) (topTwistDiffeo m z) = z) :
    topTwistDiffeo m z ∈ Set.range parabSheetF ∪ Set.range parabSheetG ↔
      z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    have h := congrArg (topTwistDiffeo (-m)) hp
    rw [hinv, show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetF] at h
    exact ⟨WithLp.toLp 2 ![p 0, p 1], h⟩
  · rintro ⟨p, rfl⟩
    rw [show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetF]
    exact ⟨WithLp.toLp 2 ![p 0, p 1], rfl⟩
  · rintro ⟨p, hp⟩
    have h := congrArg (topTwistDiffeo (-m)) hp
    rw [hinv, show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetG] at h
    exact ⟨WithLp.toLp 2 ![p 0, p 1], h⟩
  · rintro ⟨p, rfl⟩
    rw [show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetG]
    exact ⟨WithLp.toLp 2 ![p 0, p 1], rfl⟩

/-- `close2CollarEmbed r_e` maps the full open bidisc `close2BidiscDomain` into
`Metric.thickening r_e parabLens4D`. -/
lemma swarmW04G_close2CollarEmbed_bidisc_mem_thickening {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hx : x ∈ close2BidiscDomain) :
    close2CollarEmbed r_e x ∈ Metric.thickening r_e parabLens4D := by
  by_cases hu : ‖(euc4ToEuc2Prod x).1‖ ≤ 1 / 2
  · have hy_le : ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ 1 / 8 :=
      norm_close2RadU_le_iff_half.mpr hu
    have hfix : close2ToStraightW x =
        mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
          (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
          (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1) := by
      refine close2Straighten_eq_self_of_norm_le ?_
      have hsq : close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 =
          ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      change close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 ≤ (1 / 5 : ℝ) ^ 2
      rw [hsq]
      nlinarith [hy_le, norm_nonneg (close2RadU (euc4ToEuc2Prod x).1)]
    have hw2_eq : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
        close2RadU (euc4ToEuc2Prod x).1 := by
      ext i; fin_cases i <;> simp [hfix]
    set p : Euc 2 := close2Psi2 r_e (close2RadU (euc4ToEuc2Prod x).1)
    obtain ⟨hp0, hplo, hphi⟩ := close2Psi2_inner_mem_intLens hr hr4 hy_le
    let q4 : Euc4 := mkEuc4 0 (p 0) (p 1) 0
    have hq4_mem : q4 ∈ parabLens4D := ⟨rfl, rfl, hp0.le, hplo.le, hphi.le⟩
    have hvr_le : ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ < 25 / 2 := by
      unfold close2RadV
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one
        (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])).1)]
      have hf := (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])
        (s := ‖(euc4ToEuc2Prod x).2‖ ^ 2)).2
      have hv := hx.2
      nlinarith [norm_nonneg (euc4ToEuc2Prod x).2]
    have h03_sq : (close2SigmaV r_e * close2ToStraightW x 0) ^ 2 +
        (close2SigmaV r_e * close2ToStraightW x 3) ^ 2 < (r_e / 4) ^ 2 := by
      have hsq : close2ToStraightW x 0 ^ 2 + close2ToStraightW x 3 ^ 2 =
          ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hfix]
        simp [Real.norm_eq_abs, sq_abs]
      have hsum : (close2SigmaV r_e * close2ToStraightW x 0) ^ 2 +
          (close2SigmaV r_e * close2ToStraightW x 3) ^ 2 =
          close2SigmaV r_e ^ 2 * ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ ^ 2 := by
        rw [← hsq]; ring
      rw [hsum]
      unfold close2SigmaV
      have hsq_lt : ‖close2RadV close2EtaH (euc4ToEuc2Prod x).2‖ ^ 2 < (25 / 2 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (close2RadV close2EtaH (euc4ToEuc2Prod x).2)]
      nlinarith [sq_pos_of_pos hr]
    rw [Metric.mem_thickening_iff]
    refine ⟨q4, hq4_mem, ?_⟩
    rw [dist_eq_norm]
    have hnsq : ‖close2CollarEmbed r_e x - q4‖ ^ 2 < r_e ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h0eq : close2CollarEmbed r_e x 0 - q4 0 = close2SigmaV r_e * close2ToStraightW x 0 := by
        simp [close2CollarEmbed, q4]
      have h1eq : close2CollarEmbed r_e x 1 - q4 1 = 0 := by
        simp [close2CollarEmbed, q4, p, hw2_eq]
      have h2eq : close2CollarEmbed r_e x 2 - q4 2 = 0 := by
        simp [close2CollarEmbed, q4, p, hw2_eq]
      have h3eq : close2CollarEmbed r_e x 3 - q4 3 = close2SigmaV r_e * close2ToStraightW x 3 := by
        simp [close2CollarEmbed, q4]
      rw [h0eq, h1eq, h2eq, h3eq]
      nlinarith [sq_pos_of_pos hr]
    nlinarith [norm_nonneg (close2CollarEmbed r_e x - q4)]
  · push Not at hu
    have hcol : x ∈ close2CollarDomain := ⟨by linarith, hx.1, hx.2⟩
    exact Metric.thickening_subset_of_subset r_e swarmW04G_parabLensBdry4D_subset_parabLens4D
      (close2CollarEmbed_mem_thickening hr hr4 hcol)

/-- Globally smooth inner-handle map `Euc4 → Euc4` matching `close2CollarEmbed r_e ((1/2) • u, v)`
on `{‖u‖ < 17/16, ‖v‖ < 17/16}` and landing in `Metric.thickening r_e parabLens4D` everywhere. -/
def swarmW04GHandleMap (r_e : ℝ) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  let u' := (1 / 2 : ℝ) • swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) uv.1
  let v' := swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) uv.2
  close2CollarEmbed r_e (euc2ProdToEuc4 (u', v'))

/-- Unsquashed inner-handle map `z ↦ close2CollarEmbed r_e ((1/2) • u, v)`. -/
def swarmW04GHandleMapLin (r_e : ℝ) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  close2CollarEmbed r_e (euc2ProdToEuc4 ((1 / 2 : ℝ) • uv.1, uv.2))

/-- Open neighbourhood of `StandardHandle` on which `swarmW04GHandleMap` equals
`swarmW04GHandleMapLin`. -/
def swarmW04GHandleOmega : Set Euc4 :=
  {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 17 / 16 ∧ ‖(euc4ToEuc2Prod z).2‖ < 17 / 16}

lemma swarmW04G_isOpen_handleOmega : IsOpen swarmW04GHandleOmega :=
  (isOpen_lt swarmW04C_contDiff_fst.continuous.norm continuous_const).inter
    (isOpen_lt swarmW04C_contDiff_snd.continuous.norm continuous_const)

lemma swarmW04G_handleToEuc4_mem_omega (p : StandardHandle) :
    handleToEuc4 p ∈ swarmW04GHandleOmega := by
  refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
  · linarith [norm_le_one_of_closedD2 p.1]
  · linarith [norm_le_one_of_closedD2 p.2]

private lemma swarmW04G_sqR_norm_lt (w : Euc 2) :
    ‖swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) w‖ < 5 / 4 := by
  have hsq := swarmW04D_sqR_normSq_le (a := 17 / 16) (τ := 1 / 16) (by norm_num) (by norm_num) w
  have hlt : (17 / 16 : ℝ) ^ 2 * (1 + 1 / 16) < (5 / 4 : ℝ) ^ 2 := by norm_num
  nlinarith [norm_nonneg (swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) w)]

lemma swarmW04G_handleMap_mem_thickening {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (z : Euc4) :
    swarmW04GHandleMap r_e z ∈ Metric.thickening r_e parabLens4D := by
  refine swarmW04G_close2CollarEmbed_bidisc_mem_thickening hr hr4 ?_
  refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [swarmW04G_sqR_norm_lt (euc4ToEuc2Prod z).1]
  · exact swarmW04G_sqR_norm_lt (euc4ToEuc2Prod z).2

lemma swarmW04G_contDiff_handleMap {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ContDiff ℝ ∞ (swarmW04GHandleMap r_e) := by
  have hu : ContDiff ℝ ∞ (fun z : Euc4 => (1 / 2 : ℝ) •
      swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) (euc4ToEuc2Prod z).1) :=
    ((swarmW04D_contDiff_sqR (by norm_num)).comp swarmW04C_contDiff_fst).const_smul (1 / 2 : ℝ)
  have hv : ContDiff ℝ ∞ (fun z : Euc4 =>
      swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) (euc4ToEuc2Prod z).2) :=
    (swarmW04D_contDiff_sqR (by norm_num)).comp swarmW04C_contDiff_snd
  exact (contDiff_close2CollarEmbed hr hr4).comp
    (swarmW04C_contDiff_euc2ProdToEuc4.comp (hu.prodMk hv))

lemma swarmW04G_handleMap_eq_lin {r_e : ℝ} {z : Euc4} (hz : z ∈ swarmW04GHandleOmega) :
    swarmW04GHandleMap r_e z = swarmW04GHandleMapLin r_e z := by
  unfold swarmW04GHandleMap swarmW04GHandleMapLin
  dsimp only
  rw [swarmW04D_sqR_eq (by norm_num) (by norm_num) hz.1.le,
    swarmW04D_sqR_eq (by norm_num) (by norm_num) hz.2.le]

lemma swarmW04G_handleMap_eventuallyEq {r_e : ℝ} {z : Euc4} (hz : z ∈ swarmW04GHandleOmega) :
    swarmW04GHandleMap r_e =ᶠ[𝓝 z] swarmW04GHandleMapLin r_e :=
  Filter.eventually_of_mem (swarmW04G_isOpen_handleOmega.mem_nhds hz) fun _ hq =>
    swarmW04G_handleMap_eq_lin hq

/-- Linear half-scaling on the first `Euc 2` factor of `Euc4`. -/
private def swarmW04GHalfLin : Euc4 →L[ℝ] Euc4 :=
  (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
    ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)).prodMap
      (ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))

private lemma swarmW04GHalfLin_apply (z : Euc4) :
    swarmW04GHalfLin z = euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
  rfl

private lemma swarmW04GHalfLin_bijective : Function.Bijective swarmW04GHalfLin := by
  have hs : Function.Bijective ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) := by
    refine ⟨fun x y h => ?_, fun y => ⟨(2 : ℝ) • y, ?_⟩⟩
    · have h' : (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • y := by simpa using h
      exact smul_right_injective (Euc 2) (by norm_num) h'
    · simp [smul_smul]
  have hprod : Function.Bijective
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ContinuousLinearMap.id ℝ (Euc 2))) := by
    rw [ContinuousLinearMap.coe_prodMap']
    exact hs.prodMap ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  unfold swarmW04GHalfLin
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact euc4ProdCLE.symm.bijective.comp (hprod.comp euc4ProdCLE.bijective)

lemma swarmW04G_handleMap_bij {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {z : Euc4} (hz : z ∈ swarmW04GHandleOmega) :
    DifferentiableAt ℝ (swarmW04GHandleMap r_e) z ∧
      Function.Bijective (fderiv ℝ (swarmW04GHandleMap r_e) z) := by
  have hdiff := (swarmW04G_contDiff_handleMap hr hr4).differentiable (by simp) z
  refine ⟨hdiff, ?_⟩
  rw [(swarmW04G_handleMap_eventuallyEq hz).fderiv_eq]
  have heq : swarmW04GHandleMapLin r_e = close2CollarEmbed r_e ∘ swarmW04GHalfLin := by
    funext w; rfl
  rw [heq]
  have hd1 := (contDiff_close2CollarEmbed hr hr4).differentiable (by simp) (swarmW04GHalfLin z)
  have hd2 := swarmW04GHalfLin.differentiableAt (x := z)
  rw [fderiv_comp z hd1 hd2, swarmW04GHalfLin.fderiv, ContinuousLinearMap.coe_comp]
  exact (bijective_fderiv_close2CollarEmbed hr hr4 _).comp swarmW04GHalfLin_bijective

/-- The 2D core reparametrisation `u ↦ close2Psi2 r_e (close2RadU ((1/2) • u))`. -/
def swarmW04GCoreParam (r_e : ℝ) (u : Euc 2) : Euc 2 :=
  close2Psi2 r_e (close2RadU ((1 / 2 : ℝ) • u))

lemma swarmW04G_contDiff_coreParam {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ContDiff ℝ ∞ (swarmW04GCoreParam r_e) :=
  (contDiff_close2Psi2 hr hr4).comp (contDiff_close2RadU.comp (contDiff_id.const_smul (1 / 2 : ℝ)))

lemma swarmW04G_injective_coreParam {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    Function.Injective (swarmW04GCoreParam r_e) := fun u₁ u₂ h =>
  smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (injective_close2RadU (injective_close2Psi2 hr hr4 h))

lemma swarmW04G_bijective_fderiv_coreParam {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (u : Euc 2) :
    DifferentiableAt ℝ (swarmW04GCoreParam r_e) u ∧
      Function.Bijective (fderiv ℝ (swarmW04GCoreParam r_e) u) := by
  have hd_sm : HasFDerivAt (fun v : Euc 2 => (1 / 2 : ℝ) • v)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) u := (hasFDerivAt_id u).const_smul (1 / 2 : ℝ)
  have hd_rad := contDiff_close2RadU.differentiable (by simp) ((1 / 2 : ℝ) • u)
  have hd_psi := (contDiff_close2Psi2 hr hr4).differentiable (by simp) (close2RadU ((1 / 2 : ℝ) • u))
  have hcomp := hd_psi.hasFDerivAt.comp u (hd_rad.hasFDerivAt.comp u hd_sm)
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [show swarmW04GCoreParam r_e = close2Psi2 r_e ∘ close2RadU ∘ (fun v : Euc 2 => (1 / 2 : ℝ) • v) from rfl,
    hcomp.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  have hsm_bij : Function.Bijective ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) := by
    refine ⟨fun x y h => ?_, fun y => ⟨(2 : ℝ) • y, ?_⟩⟩
    · have h' : (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • y := by simpa using h
      exact smul_right_injective (Euc 2) (by norm_num) h'
    · simp [smul_smul]
  exact (bijective_fderiv_close2Psi2 hr hr4 _).comp ((bijective_fderiv_close2RadU _).comp hsm_bij)

lemma swarmW04G_coreParam_mem_intLens {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    swarmW04GCoreParam r_e u ∈ parabLensInt2D := by
  have h12 : ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  exact close2Psi2_inner_mem_intLens hr hr4 (norm_close2RadU_le_iff_half.mpr h12)

lemma swarmW04G_handleMap_core {r_e : ℝ} {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    swarmW04GHandleMap r_e (euc2ProdToEuc4 (u, 0)) =
      swarmW04LensLift (swarmW04GCoreParam r_e u) := by
  have hΩ : euc2ProdToEuc4 (u, 0) ∈ swarmW04GHandleOmega := by
    refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · linarith
    · norm_num
  rw [swarmW04G_handleMap_eq_lin hΩ]
  unfold swarmW04GHandleMapLin
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hv0 : close2RadV close2EtaH 0 = 0 := by simp [close2RadV]
  have hfix : close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • u, 0)) =
      mkEuc4 0 (close2RadU ((1 / 2 : ℝ) • u) 0) (close2RadU ((1 / 2 : ℝ) • u) 1) 0 := by
    unfold close2ToStraightW
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv0]
    simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
      (by linarith [close2EtaH_le_const])
      (y := mkEuc4 0 (close2RadU ((1 / 2 : ℝ) • u) 0) (close2RadU ((1 / 2 : ℝ) • u) 1) 0) rfl
  have hw2 : (WithLp.toLp 2 ![close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • u, 0)) 1,
      close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • u, 0)) 2] : Euc 2) =
      close2RadU ((1 / 2 : ℝ) • u) := by
    rw [hfix]; ext i; fin_cases i <;> rfl
  unfold close2CollarEmbed swarmW04LensLift swarmW04GCoreParam
  dsimp only
  rw [hw2, hfix]
  ext i; fin_cases i <;> simp [mkEuc4]

lemma swarmW04G_coreParam_bdry_mem_thickening {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    swarmW04GCoreParam r_e u ∈ Metric.thickening (r_e / 2) parabLensBdry2D := by
  have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hu]
    norm_num
  obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr hr4 (norm_close2RadU_quarter_ge h12)
  exact Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩

lemma swarmW04G_isCompact_parabLensBdry2D : IsCompact parabLensBdry2D := by
  let proj : Euc4 → Euc 2 := fun z => WithLp.toLp 2 ![z 1, z 2]
  have hcont : Continuous proj :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
  have heq : parabLensBdry2D = proj '' parabLensBdry4D := by
    ext p; constructor
    · rintro ⟨hp0, hpar⟩
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨rfl, rfl, hp0, hpar⟩, ?_⟩
      ext i; fin_cases i <;> simp [proj]
    · rintro ⟨z, ⟨_, _, h1, hpar⟩, rfl⟩
      exact ⟨h1, hpar⟩
  rw [heq]
  exact isCompact_parabLensBdry4D.image hcont

/-- Every `FramedWhitneyDiscOnCollar4D` has a positive margin `δ_dp > 0` separating all its
interior double points from `parabLensBdry2D`. -/
lemma swarmW04G_exists_dp_margin {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {δ_W : ControlRadius}
    {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    ∃ δ_dp : ℝ, 0 < δ_dp ∧
      ∀ p ∈ Metric.thickening δ_dp parabLensBdry2D, p ∈ parabLens2D →
        ∀ q ∈ parabLens2D, p ≠ q → W.wCore p ≠ W.wCore q := by
  let DP1 : Set (Euc 2) := Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧
    pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2}
  have hDP1_fin : DP1.Finite := W.core_finite_dp.image Prod.fst
  have hsub : parabLensBdry2D ⊆ DP1ᶜ := by
    intro p hp ⟨pq, ⟨h1, h2, hne, heq⟩, hpq⟩
    have hint := (W.core_dp_int pq.1 h1 pq.2 h2 hne heq).1
    rw [hpq] at hint
    rcases hp.2 with hF | hG
    · linarith [hint.2.1]
    · linarith [hint.2.2]
  obtain ⟨δ_dp, hδ0, hδsub⟩ :=
    swarmW04G_isCompact_parabLensBdry2D.exists_thickening_subset_open
      hDP1_fin.isClosed.isOpen_compl hsub
  refine ⟨δ_dp, hδ0, fun p hpT hp q hq hne heq => ?_⟩
  exact hδsub hpT ⟨(p, q), ⟨hp, hq, hne, heq⟩, rfl⟩

end EuclideanModel

/-! ## Section 2: Whole-Interior Generic A4 Whitney Family -/

section WholeInteriorGP

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmW04G_slotCenter_lt {m : ℤ} (j : Fin m.natAbs) :
    |-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))| < 1 / 4 := by
  have hn : 0 < (m.natAbs : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hbound : (j.1 : ℝ) + 1 ≤ (m.natAbs : ℝ) := by exact_mod_cast j.isLt
  have hp : 0 < ((j.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) := by positivity
  have hq : ((j.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (m.natAbs : ℝ))]
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma swarmW04G_slot_outer_open {ε lam c : ℝ}
    (hε : 0 < ε) (hεlt : ε < 1 / 4) (hlam : lam < (3 / 4 : ℝ) * ε) (hc : |c| < 1 / 4) :
    (WithLp.toLp 2 ![c, 1 - c ^ 2 - lam] : Euc 2) ∉
      lensInnerMap ε '' Metric.closedBall (0 : Euc 2) 1 := by
  rintro ⟨u, hu, he⟩
  have hcoord : (lensInnerMap ε u) 0 = c := congrArg (fun p : Euc 2 => p 0) he
  have hmargin := lensInnerMap_top_margin hε hεlt hu (by rw [hcoord]; linarith)
  have hsecond : (lensInnerMap ε u) 1 = 1 - c ^ 2 - lam := congrArg (fun p : Euc 2 => p 1) he
  rw [hcoord, hsecond] at hmargin
  linarith

private lemma swarmW04G_lensInner_closedImage_compact {ε : ℝ} (hε : 0 < ε) :
    IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) 1) := by
  refine (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
    ((lensInnerMap_contDiffOn hε).continuousOn.mono ?_)
  intro u hu
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)
  have hb : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  change u 0 ^ 2 < 1 + ε ^ 2
  rw [← sq_abs]
  nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε]

/-- **Transversality and unique preimage at each explicit boundary-twist slot** of a disc–disc
A4 Whitney disc `W` on a collar chart `Φ` of `D : Stage3DiscWhitneyArcs_A4 A`. -/
theorem swarmW04G_outer_twist_slot {δ_geom δ δW : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)
    (k : D.κ) {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ) (hρlt : ρ < 1 / 4) (hρS : ρ ≤ D.stripRadius k)
    (hΦsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t, s])) = D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]))
    (hlamε : 34 * W.lam_box < (3 / 4 : ℝ) * W.ε)
    (hlamρ : 81 * W.lam_box < ρ / 8)
    (j : Fin W.m.natAbs) :
    let c := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))
    let p : Euc 2 := WithLp.toLp 2 ![c, 1 - c ^ 2 - W.lam_box]
    let q : Euc 2 := WithLp.toLp 2 ![W.lam_box, c]
    let y : Euc 2 := D.secondStripBase k q
    p ∈ parabLensInt2D ∧
    y ∈ OpenD2 ∧
    W.wCore p = (A.F (D.pair k).secondDisc).core ⟨y, ball_subset_closedBall (by
      have hc : |c| < 1 / 4 := swarmW04G_slotCenter_lt j
      have hlamM : W.lam_box < D.stripMargin k false := by
        have hsr : D.stripRadius k ≤ D.stripMargin k false :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith [W.hlam_pos]
      exact (D.stripRect k false (stage3ArcAffine (D.stripY k false) true q)
        (by
          change |c / 4| ≤ 1 / 4 + D.stripMargin k false
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [D.stripMargin_pos k false])
        (by
          change |D.stripY k false + W.lam_box - D.stripY k false| ≤ D.stripMargin k false
          rw [add_sub_cancel_left, abs_of_pos W.hlam_pos]
          exact hlamM.le)).1)⟩ ∧
    IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F (D.pair k).secondDisc)) p y ∧
    (∀ i (w : ClosedD2), W.wCore p = (A.F i).core w →
      i = (D.pair k).secondDisc ∧ (w : Euc 2) = y) := by
  intro c p q y
  have hc : |c| < 1 / 4 := swarmW04G_slotCenter_lt j
  have hc2 : c ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hlam0 := W.hlam_pos
  have hlam1 := W.hlam_lt
  have hlamε' : W.lam_box < (3 / 4 : ℝ) * W.ε := by linarith
  have hlamρ' : W.lam_box < ρ / 4 := by linarith
  have hεlt : W.ε < 1 / 4 := by linarith [W.hε_le.trans (min_le_right _ _)]
  have hsr : D.stripRadius k ≤ D.stripMargin k false := (min_le_right _ _).trans (min_le_right _ _)
  have hlamM : W.lam_box < D.stripMargin k false := by linarith
  have hp : p ∈ parabLensInt2D :=
    ⟨by change |c| < 1; linarith, by change c ^ 2 - 1 < 1 - c ^ 2 - W.lam_box; linarith,
      by change 1 - c ^ 2 - W.lam_box < 1 - c ^ 2; linarith⟩
  have hpout := swarmW04G_slot_outer_open W.hε_pos hεlt hlamε' hc
  have hy_rect : stage3ArcAffine (D.stripY k false) true q ∈
      swarmW04BRect (D.stripY k false) (D.stripMargin k false) := by
    refine ⟨?_, ?_⟩
    · change |c / 4| < 1 / 4 + D.stripMargin k false
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [D.stripMargin_pos k false]
    · change |D.stripY k false + W.lam_box - D.stripY k false| < D.stripMargin k false
      rw [add_sub_cancel_left, abs_of_pos hlam0]
      exact hlamM
  have hy_win : y ∈ swarmW04BWindow D k false (D.stripMargin k false) :=
    (swarmW04B_mem_window_iff D).mpr ⟨_, hy_rect, rfl⟩
  have hy_open : y ∈ OpenD2 := swarmW04B_window_open D le_rfl hy_win
  let f : Euc 2 → Euc4 := fun v => collarTwistMap W.m W.lam_box (swarmW04LensLift v)
  let g : Euc 2 → Euc4 := parabSheetG
  obtain ⟨hfg, htr_model⟩ := collarTwistMap_core_transverse_parabSheetG W.m W.hlam_pos W.hlam_lt j
  have heqmodel : f p = g q := hfg
  let z_p : Euc4 := swarmW04LensLift p
  let z_q : Euc4 := WithLp.toLp 2 ![(0 : ℝ), c, 1 - c ^ 2, 0]
  have hq_bdry : z_q ∈ parabLensBdry4D := ⟨rfl, rfl, by change |c| ≤ 1; linarith, Or.inr rfl⟩
  have hp_thick : z_p ∈ Metric.thickening ρ parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨z_q, hq_bdry, ?_⟩
    have hsq : dist z_p z_q ^ 2 = W.lam_box ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [z_p, z_q, p, swarmW04LensLift, Real.norm_eq_abs, sq_abs]
    nlinarith [show 0 ≤ dist z_p z_q from dist_nonneg, hlamρ']
  have hg_thick : g q ∈ Metric.thickening ρ parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨z_q, hq_bdry, ?_⟩
    have hsq : dist (g q) z_q ^ 2 = W.lam_box ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [g, z_q, q, parabSheetG, Real.norm_eq_abs, sq_abs]
    nlinarith [show 0 ≤ dist (g q) z_q from dist_nonneg, hlamρ']
  have hf_thick : f p ∈ Metric.thickening ρ parabLensBdry4D := heqmodel.symm ▸ hg_thick
  let V : Set Euc4 := Metric.thickening ρ parabLensBdry4D ∩
    {z | -(W.lam_box / 8) < 1 - z 1 ^ 2 - z 2}
  have hVopen : IsOpen V :=
    Metric.isOpen_thickening.inter (isOpen_lt continuous_const
      ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous))
  have hzV : z_p ∈ V := ⟨hp_thick, by change -(W.lam_box / 8) < 1 - c ^ 2 - (1 - c ^ 2 - W.lam_box); linarith⟩
  have hct_sm : ContDiffOn ℝ ∞ (collarTwistMap W.m W.lam_box) V :=
    (collarTwistMap_contDiffOn W.m W.hlam_pos hρlt).mono (fun _ hz => ⟨hz.1, fun _ _ => hz.2⟩)
  have hf_sm : DifferentiableAt ℝ f p := by
    have hh : ContDiffAt ℝ ∞ (collarTwistMap W.m W.lam_box) z_p :=
      hct_sm.contDiffAt (hVopen.mem_nhds hzV)
    exact (hh.comp p swarmW04_contDiff_lensLift.contDiffAt).differentiableAt (by simp)
  have hW_ev : W.wCore =ᶠ[𝓝 p] Φ ∘ f := by
    let A0 := lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) 1
    have hA0 : IsCompact A0 := swarmW04G_lensInner_closedImage_compact W.hε_pos
    have hopen : IsOpen (parabLensInt2D ∩ A0ᶜ) :=
      isOpen_parabLensInt2D.inter hA0.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds ⟨hp, hpout⟩] with t ht
    exact W.core_outer_eq_collarTwist t (parabLensInt2D_subset_parabLens2D ht.1)
      (fun h => ht.2 (Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε]))) h))
  let β_strip : Euc 2 → M := fun v => D.secondStripMap k (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0])
  have hG_ev : β_strip =ᶠ[𝓝 q] Φ ∘ g := by
    let R : Set (Euc 2) := {v | |v 1| < 1 + ρ / 4 ∧ |v 0| < ρ / 4}
    have hR : IsOpen R :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const)
    have hqR : q ∈ R := ⟨by change |c| < 1 + ρ / 4; linarith,
      by change |W.lam_box| < ρ / 4; rwa [abs_of_pos hlam0]⟩
    filter_upwards [hR.mem_nhds hqR] with v hv
    have hv' : (WithLp.toLp 2 ![v 0, v 1] : Euc 2) = v := by ext i; fin_cases i <;> rfl
    have he := hG (v 0) (v 1) hv.1.le hv.2
    rw [hv'] at he
    exact he.symm
  have htr_strip : IsManifoldTransverseAt 4 W.wCore β_strip p q :=
    stage3_model_transverse_transport heqmodel
      (hΦsm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hf_thick))
      (hΦbij _ hf_thick) hf_sm (parabSheetG_contDiff.differentiable (by simp) q)
      hW_ev hG_ev htr_model
  have hβ_eq : ∀ v : Euc 2, β_strip v = discCoreMap4D (A.F (D.pair k).secondDisc) (D.secondStripBase k v) := by
    intro v
    have h1 := swarmW04B_secondStrip_eq D k (v 0) (v 1)
    have h2 : D.secondStripBase k v =
        D.stripMap k false (WithLp.toLp 2 ![v 1 / 4, D.stripY k false + v 0]) := by
      simp [Stage3DiscWhitneyArcs_A4.secondStripBase, stage3ArcAffine]
    rw [h2]; exact h1
  have htr_disc : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F (D.pair k).secondDisc)) p y :=
    stage3_transverse_transfer_right (h := D.secondStripBase k) rfl
      ((D.secondStripBase_regular k).1.differentiable (by simp) q)
      ((D.secondStripBase_regular k).2 q)
      (swarmW03_contMDiff_discCoreMap4D _).contMDiffAt
      (Filter.Eventually.of_forall hβ_eq) htr_strip
  have hhit : W.wCore p = (A.F (D.pair k).secondDisc).core ⟨y, ball_subset_closedBall hy_open⟩ := by
    have h1 : W.wCore p = Φ (f p) := hW_ev.self_of_nhds
    have h2 : β_strip q = Φ (g q) := hG_ev.self_of_nhds
    rw [h1, heqmodel, ← h2, hβ_eq q]
    exact discCoreMap4D_eq_core _ ⟨y, ball_subset_closedBall hy_open⟩
  refine ⟨hp, hy_open, hhit, htr_disc, fun i w hw => ?_⟩
  have heq : (A.F (pairArcIndex A D.pair (k, false))).core ⟨y, ball_subset_closedBall hy_open⟩ =
      (A.F i).core w := hhit.symm.trans hw
  by_contra hne
  have hpair_ne : (pairArcIndex A D.pair (k, false), (⟨y, ball_subset_closedBall hy_open⟩ : ClosedD2)) ≠ (i, w) := by
    intro h
    exact hne ⟨(congrArg Prod.fst h).symm, (congrArg (fun z : ClosedD2 => (z : Euc 2)) (congrArg Prod.snd h)).symm⟩
  obtain ⟨s, h1, -⟩ := swarmW04B_window_partner D (c := D.stripMargin k false) le_rfl hy_win hpair_ne heq
  have hy_end : y = (((D.pair k).endpoint false s).2 : Euc 2) :=
    congrArg (fun z : ClosedD2 => (z : Euc 2)) (congrArg Prod.snd h1)
  have hend_strip : ∃ u0 : Euc 2, u0 1 = D.stripY k false ∧
      D.stripMap k false u0 = (((D.pair k).endpoint false s).2 : Euc 2) := by
    cases s
    · exact ⟨_, by simp, D.stripLo k false⟩
    · exact ⟨_, by simp, D.stripHi k false⟩
  obtain ⟨u0, hu01, hu0⟩ := hend_strip
  have hcoord : stage3ArcAffine (D.stripY k false) true q = u0 :=
    (D.stripMap k false).injective (hy_end.trans hu0.symm)
  have h1eq := congrArg (fun v : Euc 2 => v 1) hcoord
  simp [stage3ArcAffine, q] at h1eq
  linarith [hlam0]

/-- **Whole-interior generic A4 Whitney family**: extends `SwarmW04EGPFamily A` with whole-interior
transversality to every `F'` and `G'` core, avoidance of all Casson double points on all of
`parabLensInt2D`, exact sheet-union clean-collar equivalence on `Metric.thickening (ρ_cl k)`, and
finite envelope index control. -/
structure SwarmW04GWholeFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    extends SwarmW04EGPFamily A where
  whole_F_tr : ∀ k i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
    IsManifoldTransverseAt 4 (W k).wCore (discCoreMap4D (A.F i)) p y.1
  whole_G_tr : ∀ k i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
    IsManifoldTransverseAt 4 (W k).wCore (sphereLocalCoreMap4D (A.G i) s) p u
  whole_avoid_dp : ∀ k, ∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
    sheetCore A.F A.G a = sheetCore A.F A.G b → (W k).wCore p ≠ sheetCore A.F A.G a
  clean_sheets : ∀ k, ∀ z ∈ Metric.thickening (ρ_cl k) parabLensBdry4D,
    Φ_col k z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG
  env_finite : ∀ k, ∃ I : Set ι, I.Finite ∧
    ∀ i, ∀ p ∈ parabLensInt2D,
      (W k).wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I

omit [SecondCountableTopology M] in
private lemma swarmW04G_GPlus_core_mem {K : Set M} (G : CInfFramedSphere M K) (u : Euc 2) :
    swarmW04EGPlus G u ∈ Set.range G.core :=
  ⟨⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩,
    (G.extMap_eq ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

omit [SecondCountableTopology M] in
private lemma swarmW04G_GMinus_core_mem {K : Set M} (G : CInfFramedSphere M K) (u : Euc 2) :
    swarmW04EGMinus G u ∈ Set.range G.core :=
  ⟨⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩,
    (G.extMap_eq ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩
      ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

omit [SecondCountableTopology M] in
private lemma swarmW04G_sphereLocalCore_mem {K : Set M} (G : CInfFramedSphere M K)
    (s : SphereS2) (u : Euc 2) :
    sphereLocalCoreMap4D G s u ∈ Set.range G.core := by
  rw [swarmW04E_sphereLocalCoreMap4D_eq]
  split_ifs
  · exact swarmW04G_GPlus_core_mem G u
  · exact swarmW04G_GMinus_core_mem G u

set_option maxHeartbeats 1200000 in
/-- **Unconditional existence of a whole-interior generic A4 Whitney family** for every piece-scale
Casson datum `A`. -/
theorem swarmW04G_exists_wholeFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW04GWholeFamily A) := by
  classical
  let δW := p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)
  obtain ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  obtain ⟨N, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall⟩ :=
    D.exists_control_neighborhoods_A4 δW (fun _ => le_rfl)
  have hgeom : ∀ t, p1aPieceInputRadius η_fill t ≤ stage3WhitneyLoopRadius δW t :=
    fun t => p1aPreparedGeometricRadius_le_discLoop (stage4PieceRadius_A3 η_fill) t
  have hz0 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLensBdry4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF], Or.inl ?_⟩
    simp [parabSheetF]
  have hz1 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLens4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF],
      by simp [parabSheetF], by simp [parabSheetF]⟩
  set Q_fg : Set M := (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core with hQ_fg_def
  have hQ_fg_closed : IsClosed Q_fg := swarmW04E_isClosed_ZFG A
  have hW_ex : ∀ k : D.κ, ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
      (c ρ_cl : ℝ),
      0 < ρ ∧ ρ < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      0 < c ∧ c ≤ ρ / 16 ∧ 0 < ρ_cl ∧ ρ_cl ≤ ρ ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core) ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core) ∧
      (∀ z ∈ swarmW04BModelObstacle c, Φ z ∈ stage3WhitneyObstacle P A.F) ∧
      (∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c) ∧
      (∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG) ∧
      (∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y) ∧
      {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite ∧
      (∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite ∧
      (∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) ∧
      (∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y.1) ∧
      (∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      (∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) ∧
      (∃ I : Set ι, I.Finite ∧ ∀ i, ∀ p ∈ parabLensInt2D,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I) := fun k => by
    -- Compact envelope for `N k`
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ N k, (r y).1 ≤ R := by
      obtain ⟨R, hR⟩ := ((hNcpt k).image (continuous_subtype_val.comp P.continuous_r)).bddAbove
      exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic δW R
    let Q_env : Set M := {x | (r x).1 ≤ R + C}
    have hQ_env : IsCompact Q_env := isCompact_preimage_halfLine_Iic P.continuous_r P.proper_r _
    let I : Set ι := {i | ((Set.range (A.F i).framing ∪ Set.range (A.G i).framing) ∩ Q_env).Nonempty}
    have hIfin : I.Finite := A.FG_lf.finite_nonempty_inter_compact hQ_env
    let L : List ι := hIfin.toFinset.toList
    let Ls : List (Euc 2 → M) := L.flatMap fun i =>
      [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i), swarmW04EGMinus (A.G i)]
    have hLs_sm : ∀ j : Fin Ls.length, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ls.get j) := fun j => by
      have hmem : Ls.get j ∈ Ls := List.get_mem _ _
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h <;> rw [h]
      · exact swarmW03_contMDiff_discCoreMap4D _
      · exact swarmW04E_contMDiff_GPlus _
      · exact swarmW04E_contMDiff_GMinus _
    have hLs_mem : ∀ i ∈ I, ∀ f ∈ [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i),
        swarmW04EGMinus (A.G i)], ∃ j : Fin Ls.length, Ls.get j = f := fun i hi f hf =>
      List.mem_iff_get.mp (List.mem_flatMap.mpr
        ⟨i, Finset.mem_toList.mpr (hIfin.mem_toFinset.mpr hi), hf⟩)
    -- Step 1: get oriented collar chart and shrink to clean collar radius `ρ`
    obtain ⟨b, ρ₀, Φ, hρ₀0, hρ₀lt, hsm₀, hinj₀, hbij₀, hsub₀, hF₀, hG₀⟩ :=
      D.exists_oriented_controlled_collar_on_disc_strips_A4 k (hIN k)
    obtain ⟨c₀, ρ₁, hc₀0, hc₀le, hρ₁0, hρ₁le, hFc₀, hGc₀, himg₀, hclean₀⟩ :=
      swarmW04B_exists_cleanCollar D k hρ₀0 hρ₀lt hsm₀.continuousOn hinj₀ hsub₀
        (((hNavoid k).mono_left interior_subset).mono_right Set.subset_union_left) hF₀ hG₀
    let ρ : ℝ := min ρ₁ (min (D.stripRadius k) c₀)
    have hρ0 : 0 < ρ := lt_min hρ₁0 (lt_min (D.stripRadius_pos k) hc₀0)
    have hρ_ρ₁ : ρ ≤ ρ₁ := min_le_left _ _
    have hρ_sr : ρ ≤ D.stripRadius k := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_c₀ : ρ ≤ c₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hρ_ρ₀ : ρ ≤ ρ₀ := hρ_ρ₁.trans hρ₁le
    have hρlt : ρ < 1 / 4 := lt_of_le_of_lt hρ_ρ₀ hρ₀lt
    have hsub_th := Metric.thickening_mono hρ_ρ₀ parabLensBdry4D
    have hsm := hsm₀.mono hsub_th
    have hinj := hinj₀.mono hsub_th
    have hbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := fun z hz => hbij₀ z (hsub_th hz)
    have hsubN : Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) :=
      (Set.image_mono hsub_th).trans hsub₀
    have hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) :=
      fun s t hs ht => hF₀ s t (by linarith) (by linarith)
    have hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) :=
      fun t s hs ht => hG₀ t s (by linarith) (by linarith)
    let c : ℝ := ρ / 16
    let ρ_cl : ℝ := ρ / 16
    have hc0 : 0 < c := by positivity
    have hcle : c ≤ ρ / 16 := le_rfl
    have hc_c₀ : c ≤ c₀ := by dsimp [c]; linarith
    have hρcl0 : 0 < ρ_cl := by positivity
    have hρcl_le : ρ_cl ≤ ρ := by dsimp [ρ_cl]; linarith
    have hclean_ρ : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
      intro z hz
      rw [hclean₀ z (Metric.thickening_mono hρ_ρ₁ _ hz),
        swarmW06C_mem_modelObstacle_iff_sheets hc₀0 (Metric.thickening_mono hρ_c₀ _ hz)]
    have hclean_cl_sheets : ∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG :=
      fun z hz => hclean_ρ z (Metric.thickening_mono hρcl_le _ hz)
    have hclean_cl : ∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c := by
      intro z hz
      rw [hclean_cl_sheets z hz, swarmW06C_mem_modelObstacle_iff_sheets hc0 hz]
    -- `Q_fg` avoids `Φ (0, p₀, p₁, 0)` on `parabLensInt2D ∩ thickening ρ parabLensBdry4D`
    have hQ_clear : ∀ p ∈ parabLensInt2D,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ parabLensBdry4D →
        Φ (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q_fg := by
      intro p hp hz hmem
      rcases hmem with hFmem | hGmem
      · have hobs : Φ (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ stage3WhitneyObstacle P A.F :=
          Or.inr hFmem
        rcases (hclean_ρ _ hz).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h1 : q 0 = p 0 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 1) hq
          have h2 : q 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 2) hq
          rw [h1] at h2; linarith [hp.2.1]
        · have h1 : q 1 = p 0 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 1) hq
          have h2 : 1 - q 1 ^ 2 = p 1 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 2) hq
          rw [h1] at h2; linarith [hp.2.2]
      · exact Set.disjoint_left.mp (hNavoid k) (interior_subset (hsubN ⟨_, hz, rfl⟩)) (Or.inr hGmem)
    -- Step 2: call `exists_framed_whitney_disc_on_collar_band_margin_4d`!
    obtain ⟨W, τ, hτlo, hτhi, hlamε, hlamρ, hsurf, hpts, -, hband, houter⟩ :=
      exists_framed_whitney_disc_on_collar_band_margin_4d P.continuous_r
        (fun t => chainControlRadius_le_self _ (by omega) t)
        (fun _ => le_rfl) (fun _ => le_rfl)
        P.isClosed_K_union_bdy (stage3_whitney_one_connected P δW hgeom)
        hρ0 hρlt hsm hinj hbij ((hNsmall k).mono (hsubN.trans interior_subset))
        (((hNavoid k).mono_right Set.subset_union_left).mono_left (hsubN.trans interior_subset))
        hQ_fg_closed hQ_clear hLs_sm (swarmW04E_cassonDP_finite A hIfin)
        (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
    -- Carrier lies in `Q_env`
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening ρ parabLensBdry4D :=
      Metric.self_subset_thickening hρ0 _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening W.r_W parabLens4D :=
      Metric.self_subset_thickening W.hrW_pos _ hz1
    have hEqA : W.Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      W.eq_parabSheetF 0 0 (by norm_num; linarith [W.hrtop_pos])
        (by norm_num; linarith [W.hrtop_pos])
    have hanchor : (N k ∩ W.Ψ_W '' Metric.thickening W.r_W parabLens4D).Nonempty :=
      ⟨Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
        interior_subset (hsubN ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEqA⟩⟩
    have hXQ : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ Q_env :=
      swarmW04_subset_envelope hR hC W.small hanchor
    have hε0 : 0 < W.ε := W.hε_pos
    have hε1 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
    have hInt_th : ∀ p ∈ parabLensInt2D, swarmW04LensLift p ∈ Metric.thickening W.r_W parabLens4D :=
      fun p hp => Metric.self_subset_thickening W.hrW_pos _
        ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩
    have hwQ_int : ∀ p ∈ parabLensInt2D, W.wCore p ∈ Q_env := fun p hp =>
      hXQ ⟨_, hInt_th p hp, rfl⟩
    have hIdx_int : ∀ i, ∀ p ∈ parabLensInt2D,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I :=
      fun i p hp hm => ⟨W.wCore p, hm, hwQ_int p hp⟩
    have hτ_sub_int : lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ ⊆ parabLensInt2D := by
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : u ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε, hτhi]) hu
      exact lensInnerMap_mem_intLens hε0 hε1 hu1
    have hinner_sub_τ : swarmW04InnerDisc W.ε ⊆ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ :=
      Set.image_mono (Metric.closedBall_subset_closedBall hτlo.le)
    have hFmem : ∀ i, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (A.F i) u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing :=
      fun i u hu => Or.inl (by
        rw [discCoreMap4D_eq_core (A.F i) ⟨u, hu⟩]
        exact (A.F i).range_core_subset ⟨_, rfl⟩)
    -- Helper: transversality on `closedBall 0 τ`
    have htr_τ : ∀ (i : ι) (f : Euc 2 → M), (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        f u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing) →
        (i ∈ I → ∃ j : Fin Ls.length, Ls.get j = f) →
        ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
          ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore f p y := by
      intro i f hf hj p hp y hy
      by_cases hi : i ∈ I
      · obtain ⟨j, hj⟩ := hj hi
        have h := hsurf j p hp y hy
        rw [hj] at h
        exact h
      · intro hEq
        exact absurd (hIdx_int i p (hτ_sub_int hp) (hEq ▸ hf y hy)) hi
    -- Whole-interior transversality to `F'`
    have hwhole_F_tr : ∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y.1 := by
      intro i p hp y
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · exact htr_τ i _ (hFmem i) (fun hi => hLs_mem i hi _ (by simp)) p hτ y.1 y.2
        · intro hEq
          exact False.elim (hband p hin hτ (Or.inl (mem_iUnion.mpr
            ⟨i, y, (hEq.trans (discCoreMap4D_eq_core (A.F i) y)).symm⟩)))
      · intro hEq
        have hEq' : W.wCore p = (A.F i).core y := hEq.trans (discCoreMap4D_eq_core (A.F i) y)
        have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hobs : Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
          rw [← hct, hEq']
          exact Or.inr (mem_iUnion.mpr ⟨i, y, rfl⟩)
        rcases (hclean_ρ _ hct_th).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact False.elim ((collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
            hp.1 hp.2.1 hp.2.2).1 q hq.symm)
        · obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
            hp.1 hp.2.1 hp.2.2).2.mp ⟨q, hq.symm⟩
          have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
              1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
            ext l; fin_cases l
            · exact hp0
            · simpa [hp0] using hp1
          obtain ⟨-, -, -, htr_slot, huniq⟩ :=
            swarmW04G_outer_twist_slot D k W hρ0 hρlt hρ_sr hsm hbij hG hlamε hlamρ j
          obtain ⟨hi_eq, hy_eq⟩ := huniq i y (hp_eq ▸ hEq')
          rw [hi_eq, hy_eq, hp_eq]
          exact htr_slot (by rw [← hp_eq, ← hi_eq, ← hy_eq]; exact hEq)
    -- Whole-interior transversality to `G'`
    have hwhole_G_tr : ∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u := by
      intro i s p hp u hu
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · rw [swarmW04E_sphereLocalCoreMap4D_eq]
          split_ifs
          · exact htr_τ i _ (fun v _ => Or.inr (swarmW04E_GPlus_mem _ v))
              (fun hi => hLs_mem i hi _ (by simp)) p hτ u hu
          · exact htr_τ i _ (fun v _ => Or.inr (swarmW04E_GMinus_mem _ v))
              (fun hi => hLs_mem i hi _ (by simp)) p hτ u hu
        · intro hEq
          exact False.elim (hband p hin hτ (Or.inr (mem_iUnion.mpr
            ⟨i, hEq ▸ swarmW04G_sphereLocalCore_mem (A.G i) s u⟩)))
      · intro hEq
        have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hNmem : W.wCore p ∈ N k := by
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        exact False.elim (Set.disjoint_left.mp (hNavoid k) hNmem
          (Or.inr (mem_iUnion.mpr ⟨i, hEq ▸ swarmW04G_sphereLocalCore_mem (A.G i) s u⟩)))
    -- Whole-interior avoidance of Casson double points
    have hwhole_avoid_dp : ∀ p ∈ parabLensInt2D, ∀ a b' : SheetDom ι, a ≠ b' →
        sheetCore A.F A.G a = sheetCore A.F A.G b' → W.wCore p ≠ sheetCore A.F A.G a := by
      intro p hp a b' hab hEq hW
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · have hIdxS : ∀ s : SheetDom ι, W.wCore p = sheetCore A.F A.G s →
              swarmW04ESheetIdx s ∈ I := by
            rintro (⟨i, x⟩ | ⟨i, u⟩) hs
            · exact hIdx_int i p hp (Or.inl (by rw [hs]; exact (A.F i).range_core_subset ⟨x, rfl⟩))
            · exact hIdx_int i p hp (Or.inr (by rw [hs]; exact (A.G i).range_core_subset ⟨u, rfl⟩))
          exact hpts p hτ ⟨a, b', hab, hIdxS a hW, hIdxS b' (hW.trans hEq), hW.symm,
            (hW.trans hEq).symm⟩
        · apply hband p hin hτ
          rcases a with ⟨i, x⟩ | ⟨i, u⟩
          · exact Or.inl (mem_iUnion.mpr ⟨i, x, hW.symm⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨i, u, hW.symm⟩)
      · have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hNmem : W.wCore p ∈ N k := by
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        have hnotG : ∀ (i : ι) (u : SphereS2), W.wCore p ≠ (A.G i).core u := fun i u h =>
          Set.disjoint_left.mp (hNavoid k) hNmem (Or.inr (mem_iUnion.mpr ⟨i, u, h.symm⟩))
        rcases a with ⟨i, x⟩ | ⟨i, u⟩
        · rcases b' with ⟨i', x'⟩ | ⟨i', u'⟩
          · have hobs : Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
              rw [← hct, hW]; exact Or.inr (mem_iUnion.mpr ⟨i, x, rfl⟩)
            rcases (hclean_ρ _ hct_th).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
            · exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
                hp.1 hp.2.1 hp.2.2).1 q hq.symm
            · obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
                hp.1 hp.2.1 hp.2.2).2.mp ⟨q, hq.symm⟩
              have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
                  1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
                ext l; fin_cases l
                · exact hp0
                · simpa [hp0] using hp1
              obtain ⟨-, -, -, -, huniq⟩ :=
                swarmW04G_outer_twist_slot D k W hρ0 hρlt hρ_sr hsm hbij hG hlamε hlamρ j
              obtain ⟨hi1, hx1⟩ := huniq i x (hp_eq ▸ hW)
              obtain ⟨hi2, hx2⟩ := huniq i' x' (hp_eq ▸ (hW.trans hEq))
              exact hab (congrArg Sum.inl (Prod.ext (hi1.trans hi2.symm)
                (Subtype.ext (hx1.trans hx2.symm))))
          · exact hnotG i' u' (hW.trans hEq)
        · exact hnotG i u hW
    -- Inner-disc transversality & finiteness fields for `SwarmW04EGPFamily`
    have hKA_sub : swarmW04InnerDisc W.ε ⊆
        swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := fun p hp =>
      hInt_th p (hτ_sub_int (hinner_sub_τ hp))
    have htrF_in : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y :=
      fun i p hp y hy => hwhole_F_tr i p (hτ_sub_int (hinner_sub_τ hp)) ⟨y, hy⟩
    have htrG_in : ∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u :=
      fun i s p hp u hu => hwhole_G_tr i s p (hτ_sub_int (hinner_sub_τ hp)) u hu
    have htrGP_in' : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G i)) p y :=
      fun i p hp y hy => htr_τ i _ (fun u _ => Or.inr (swarmW04E_GPlus_mem _ u))
        (fun hi => hLs_mem i hi _ (by simp)) p (hinner_sub_τ hp) y hy
    have htrGM_in' : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G i)) p y :=
      fun i p hp y hy => htr_τ i _ (fun u _ => Or.inr (swarmW04E_GMinus_mem _ u))
        (fun hi => hLs_mem i hi _ (by simp)) p (hinner_sub_τ hp) y hy
    have hfin_of : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
        (∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore f p y) →
        {pq : Euc 2 × Euc 2 | pq.1 ∈ swarmW04InnerDisc W.ε ∧
          pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore pq.1 = f pq.2}.Finite :=
      fun f hf htr =>
        finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
          (swarmW04_isCompact_innerDisc hε0)
          (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hKA_sub
          (swarmW04_wCore_contMDiffOn W)
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          hf.contMDiffOn (fun x hx y hy => htr x hx y hy)
    have hfinF_in : {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        (hfin_of _ (swarmW03_contMDiff_discCoreMap4D _) (htrF_in i)).image
          (fun pq : Euc 2 × Euc 2 => (pq.1, i, pq.2))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hy, hEq⟩
      have hi : i ∈ I := hIdx_int i p (hτ_sub_int (hinner_sub_τ hp)) (hEq ▸ hFmem i y hy)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨(p, y), ⟨hp, hy, hEq⟩, rfl⟩⟩
    have hfinG_in : {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        ((hfin_of _ (swarmW04E_contMDiff_GPlus _) (htrGP_in' i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemispherePlus pq.2, sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2))).union
        ((hfin_of _ (swarmW04E_contMDiff_GMinus _) (htrGM_in' i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemisphereMinusOriented pq.2,
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2)))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hEq⟩
      have hi : i ∈ I :=
        hIdx_int i p (hτ_sub_int (hinner_sub_τ hp)) (Or.inr (hEq ▸ (A.G i).range_core_subset ⟨y, rfl⟩))
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      have hcore := swarmW04E_core_eq_hemi (A.G i) y
      have hpar := sphereLocalParam4D_sphereLocalCoord4D y
      have hu := swarmW04E_sphereLocalCoord4D_norm_le y
      unfold sphereLocalParam4D at hpar
      by_cases hy2 : 0 ≤ (y : Euc 3) 2
      · rw [ite_eq_left hy2] at hcore hpar
        refine Or.inl ⟨(p, sphereLocalCoord4D y),
          ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact Subtype.ext hpar
      · rw [ite_eq_right hy2] at hcore hpar
        refine Or.inr ⟨(p, sphereLocalCoord4D y),
          ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact Subtype.ext hpar
    have havoid_in : ∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b' : SheetDom ι, a ≠ b' →
        sheetCore A.F A.G a = sheetCore A.F A.G b' → W.wCore p ≠ sheetCore A.F A.G a :=
      fun p hp => hwhole_avoid_dp p (hτ_sub_int (hinner_sub_τ hp))
    exact ⟨b, ρ, Φ, W, c, ρ_cl, hρ0, hρlt, hsm, hinj, hbij, hsubN, hF, hG,
      hc0, hcle, hρcl0, hρcl_le,
      fun s t hs ht => hFc₀ s t (by linarith) (by linarith),
      fun s t hs ht => hGc₀ s t (by linarith) (by linarith),
      fun z hz => by
        obtain ⟨s, t, hs, ht, rfl | rfl⟩ := hz
        · exact himg₀ _ ⟨s, t, by linarith, by linarith, Or.inl rfl⟩
        · exact himg₀ _ ⟨s, t, by linarith, by linarith, Or.inr rfl⟩,
      hclean_cl, hclean_cl_sheets, htrF_in, hfinF_in, htrG_in, hfinG_in, havoid_in,
      hwhole_F_tr, hwhole_G_tr, hwhole_avoid_dp, ⟨I, hIfin, hIdx_int⟩⟩
  choose b ρ Φ W c ρ_cl hρ0 hρlt hsm hinj hbij hsubN hF hG hc0 hcle hρcl0 hρcl_le
    hFc hGc himg hclean hclean_sh htrF_in hfinF_in htrG_in hfinG_in havoid_in
    hwholeF hwholeG hwholeDP henv using hW_ex
  have hW_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := N) (W := fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
      hNlf (fun k => ?_) δW (fun k => (W k).small)
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (ρ k) parabLensBdry4D :=
      Metric.self_subset_thickening (hρ0 k) _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (W k).r_W parabLens4D :=
      Metric.self_subset_thickening (W k).hrW_pos _ hz1
    have hEq : (W k).Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      (W k).eq_parabSheetF 0 0 (by norm_num; linarith [(W k).hrtop_pos])
        (by norm_num; linarith [(W k).hrtop_pos])
    exact ⟨Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
      interior_subset (hsubN k ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEq⟩⟩
  exact ⟨{
    D := D, N := N, orient := b, ρ_c := ρ, Φ_col := Φ, W := W, c := c, ρ_cl := ρ_cl
    N_compact := hNcpt, image_sub := hIN, N_avoid := hNavoid, N_pw := hNpw
    N_lf := hNlf, N_small := hNsmall, ρ_c_pos := hρ0, ρ_c_lt := hρlt
    Φ_smooth := hsm, Φ_inj := hinj, Φ_bij := hbij, Φ_sub := hsubN
    Φ_F := hF, Φ_G := hG, W_lf := hW_lf, inner_transverse := htrF_in
    inner_finite := hfinF_in, c_pos := hc0, c_le := hcle, ρ_cl_pos := hρcl0
    ρ_cl_le := hρcl_le, model_F_core := hFc, model_G_core := hGc
    model_in_obstacle := himg, clean := hclean, G_transverse := htrG_in
    G_finite := hfinG_in, avoid_dp := havoid_in
    whole_F_tr := hwholeF, whole_G_tr := hwholeG, whole_avoid_dp := hwholeDP
    clean_sheets := hclean_sh, env_finite := henv }⟩

end WholeInteriorGP

/-! ## Section 3: Matched Smooth Outer Collar and Tubed Whitney Disc Per Pair -/

section PerPairCollarAndDisc

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma swarmW04G_bij_comp_euc4 {Φ : Euc4 → M} {g : Euc4 → Euc4} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    (hΦ_bij : ∀ y ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hg_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ g z))
    {z : Euc4} (hz : z ∈ U) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ g) z) ∘ (Φ ∘ g)) z) :=
  swarmW04D_bij_comp (hΦ.contMDiffAt (hV.mem_nhds (hmap hz))) (hΦ_bij _ (hmap hz))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hg_bij z hz)

omit [SecondCountableTopology M] in
private lemma swarmW04G_tr_transport (orient : SmoothOrientation4D M) {δW : ControlRadius}
    {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col)
    {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {β : Euc 2 → M} {z y : Euc 2} (hz : ‖z‖ ≤ 1)
    (hEq : W.wCore (swarmW04GCoreParam r_e z) = β y)
    (htr : IsManifoldTransverseAt 4 W.wCore β (swarmW04GCoreParam r_e z) y) :
    manifoldTransverseSign4D orient (fun v => W.wCore (swarmW04GCoreParam r_e v)) β z y ≠ 0 := by
  obtain ⟨hd, hb⟩ := swarmW04G_bijective_fderiv_coreParam hr hr4 z
  have hint := swarmW04G_coreParam_mem_intLens hr hr4 hz
  have hlens : swarmW04LensLift (swarmW04GCoreParam r_e z) ∈ Metric.thickening W.r_W parabLens4D :=
    Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hfun : (fun v => W.wCore (swarmW04GCoreParam r_e v)) = W.wCore ∘ swarmW04GCoreParam r_e := rfl
  rw [hfun, manifoldTransverseSign4D_comp_diffeo_left orient
    (h := swarmW04GCoreParam r_e) (x := z)
    (swarmW04E_wCore_chart_diff W hlens) hd (det_ne_zero_of_bijective_euc2 hb)]
  refine mul_ne_zero ?_ ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr)
  split_ifs <;> norm_num

set_option maxHeartbeats 1200000 in
/-- **Per-pair matched smooth outer collar and tubed Whitney disc**: for every Whitney pair `k` of
a whole-interior generic A4 family `F`, constructs:
- `b_W`, `b_W_K`, and `outerCollar : OuterWhitneyCollar4D b_W b_W_K` inside `interior (F.N k)`
  containing both paired double points (`pair_in_collar`),
- the tubed Whitney disc `Wd : CInfFramedDisc b_W` with bijective chart derivative, finitely many
  interior double points, `stage4PieceRadius_A3`-small thickening, and anchored on `F.W k`'s carrier. -/
theorem SwarmW04GWholeFamily.exists_pair_collar_and_whitney {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) :
    ∃ (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (b_W_K : FramedDiskBoundary M K)
      (outerCollar : OuterWhitneyCollar4D b_W b_W_K)
      (Wd : CInfFramedDisc b_W),
      Set.range outerCollar.collarMap ⊆ F.N k ∧
      (∀ s : Bool, (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
        outerCollar.collarMap '' outerCollarClosedHalf) ∧
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range Wd.framing) ∧
      SwarmW04EDiscBij Wd ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → Wd.core z₁ = Wd.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ Wd.core zz.1 = Wd.core zz.2}.Finite ∧
      ((F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∩ Set.range Wd.framing).Nonempty := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Φ := F.Φ_col k
  let W := F.W k
  -- Step 1: Choose `r_e` below the twist-inverse radius, `W.r_top`, `1/4`, AND the double-point margin!
  have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
  have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, htw_inj⟩ :=
    topTwistDiffeo_inv_on_thickening W.m hρlim0 hρlim_lt
  obtain ⟨δ_dp, hδ_dp_pos, hδ_dp⟩ := swarmW04G_exists_dp_margin W
  let r_e : ℝ := min (δ_dp / 2) (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4)))
  have hr_e0 : 0 < r_e := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by linarith [W.hrtop_pos]) (by norm_num)))
  have hr_e4 : r_e ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_e_dp : r_e ≤ δ_dp := (min_le_left _ _).trans (by linarith)
  have hr_e_ρ' : r_e ≤ ρ'_top :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have hr_e_top : r_e ≤ W.r_top :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [W.hrtop_pos])))
  have hr_e_W : r_e ≤ W.r_W := hr_e_top.trans W.hrtop_le
  have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_right _ _)) (by norm_num)
  -- Step 2: Build the smooth outer collar `collarExt`, `b_W`, `b_W_K`, `outerCollar`
  let collarExt : Euc4 → M := fun z => Φ (topTwistDiffeo W.m (close2CollarEmbed r_e z))
  have hce_th : Set.MapsTo (close2CollarEmbed r_e) close2CollarDomain
      (Metric.thickening ρ'_top parabLensBdry4D) := fun z hz =>
    Metric.thickening_mono hr_e_ρ' _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz)
  have htw_sub_cl : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening (F.ρ_cl k) parabLensBdry4D) := fun y hy =>
    Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨y, hy, rfl⟩)
  have htw_sub_ρc : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening (F.ρ_c k) parabLensBdry4D) := fun y hy =>
    Metric.thickening_mono (F.ρ_cl_le k) _ (htw_sub_cl hy)
  have hΦtw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ topTwistDiffeo W.m)
      (Metric.thickening ρ'_top parabLensBdry4D) :=
    (F.Φ_smooth k).comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc
  have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain :=
    hΦtw_sm.comp (contDiff_close2CollarEmbed hr_e0 hr_e4).contMDiff.contMDiffOn hce_th
  have hΦtw_bij : ∀ y ∈ Metric.thickening ρ'_top parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ topTwistDiffeo W.m) y) ∘
        (Φ ∘ topTwistDiffeo W.m)) y) := fun y hy =>
    swarmW04G_bij_comp_euc4 Metric.isOpen_thickening Metric.isOpen_thickening
      (F.Φ_smooth k) (topTwistDiffeo_contDiffOn W.m hρ'_lt4) htw_sub_ρc (F.Φ_bij k)
      (fun w hw => topTwistDiffeo_bijective_fderiv W.m hρ'_lt4 hw) hy
  have hce_bij : ∀ z ∈ close2CollarDomain,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z) := fun z hz =>
    swarmW04G_bij_comp_euc4 isOpen_close2CollarDomain Metric.isOpen_thickening
      hΦtw_sm (contDiff_close2CollarEmbed hr_e0 hr_e4).contDiffOn hce_th hΦtw_bij
      (fun w _ => bijective_fderiv_close2CollarEmbed hr_e0 hr_e4 w) hz
  have hce_inj : Set.InjOn collarExt close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
    injective_close2CollarEmbed hr_e0 hr_e4
      (htw_inj (hce_th hz₁) (hce_th hz₂)
        (F.Φ_inj k (htw_sub_ρc (hce_th hz₁)) (htw_sub_ρc (hce_th hz₂)) hEq))
  have hce_sub_N : collarExt '' close2CollarDomain ⊆ interior (F.N k) := by
    rintro _ ⟨z, hz, rfl⟩
    exact F.Φ_sub k ⟨topTwistDiffeo W.m (close2CollarEmbed r_e z), htw_sub_ρc (hce_th hz), rfl⟩
  have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_e z) :=
    fun z hz =>
      (W.eq_topTwist_near_bdry (close2CollarEmbed r_e z)
        (Metric.thickening_mono hr_e_top _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz))).symm
  have hce_obs_iff : ∀ z ∈ close2CollarDomain,
      collarExt z ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := fun z hz => by
    change Φ (topTwistDiffeo W.m (close2CollarEmbed r_e z)) ∈ stage3WhitneyObstacle P A.F ↔ _
    rw [F.clean_sheets k _ (htw_sub_cl (hce_th hz)),
      swarmW04G_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ (hce_th hz))]
  have hAtt_sub_dom : ∀ p : attachingRegion,
      handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
    refine ⟨?_, ?_, ?_⟩
    · rw [euc4ToEuc2Prod_handleToEuc4]
      change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num
    · rw [euc4ToEuc2Prod_handleToEuc4]
      change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num
    · rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.1.2]
  have hAtt_full_sub_dom : ∀ p : attachingRegion, handleToEuc4 p.1 ∈ close2CollarDomain := fun p =>
    outerCollarAnnulus_mem_close2CollarDomain ⟨p.1, by
      change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
  let b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F) := {
    map := fun p => collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion =>
          collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
        refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
        have h1 : Continuous (fun p : attachingRegion => (1 / 2 : ℝ) • (p.1.1 : Euc 2)) :=
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)
        have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        exact continuous_euc2ProdToEuc4.comp (h1.prodMk h2)
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      have h1 := hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq
      have h2 := isEmbedding_handleToEuc4.injective h1
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        have hu : (1 / 2 : ℝ) • (p₁.1.1 : Euc 2) = (1 / 2 : ℝ) • (p₂.1.1 : Euc 2) :=
          congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2
        exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hu
      · exact (Prod.mk.inj h2).2
    disjoint_obstacle := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hmem
      rw [hce_obs_iff _ (hAtt_sub_dom p)] at hmem
      refine close2CollarEmbed_inner_disj_sheets hr_e0 hr_e4 ?_ hmem
      rw [euc4ToEuc2Prod_handleToEuc4]
      change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num
  }
  let b_W_K : FramedDiskBoundary M K := {
    map := fun p => collarExt (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion => collarExt (handleToEuc4 p.1)) :=
        hce_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hAtt_full_sub_dom
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      exact Subtype.ext (isEmbedding_handleToEuc4.injective
        (hce_inj (hAtt_full_sub_dom p₁) (hAtt_full_sub_dom p₂) hEq))
    disjoint_obstacle :=
      ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, hAtt_full_sub_dom p, rfl⟩))
  }
  obtain ⟨e_col, _, _, he_col_tgt, he_col_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain hce_sm hce_inj hce_bij
  let outerCollar : OuterWhitneyCollar4D b_W b_W_K := {
    hK_sub := Set.subset_union_left.trans Set.subset_union_left
    collarMap := fun p => collarExt (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) :=
        hce_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
          outerCollarAnnulus_mem_close2CollarDomain
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      exact Subtype.ext (isEmbedding_handleToEuc4.injective
        (hce_inj (outerCollarAnnulus_mem_close2CollarDomain p₁)
          (outerCollarAnnulus_mem_close2CollarDomain p₂) hEq))
    isOpen_collarInt := by
      let U_int : Set Euc4 :=
        {x : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod x).2‖ < 1}
      have hU_open : IsOpen U_int :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hU_sub : U_int ⊆ close2CollarDomain := fun x ⟨h1, h2, h3⟩ =>
        ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
      have hImg_eq : (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) ''
          {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧
            ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1} = e_col.symm '' U_int := by
        ext y; constructor
        · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
          have hp_mem : handleToEuc4 p.1 ∈ U_int := by
            change 1 / 4 < _ ∧ _ ∧ _
            rw [euc4ToEuc2Prod_handleToEuc4]
            exact ⟨h1, h2, h3⟩
          exact ⟨handleToEuc4 p.1, hp_mem, he_col_symm _ (hU_sub hp_mem)⟩
        · rintro ⟨x, hx, rfl⟩
          let p : outerCollarAnnulus :=
            ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hx.2.1.le⟩,
              ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hx.2.2.le⟩), hx.1.le⟩
          have hpx : handleToEuc4 p.1 = x := euc2ProdToEuc4_euc4ToEuc2Prod x
          refine ⟨p, ⟨hx.1, hx.2.1, hx.2.2⟩, ?_⟩
          dsimp only
          rw [hpx, he_col_symm x (hU_sub hx)]
      rw [hImg_eq]
      have hU_tgt : U_int ⊆ e_col.target := by rw [he_col_tgt]; exact hU_sub
      exact (e_col.symm.isOpen_image_iff_of_subset_source (by simpa using hU_tgt)).mpr hU_open
    seam_eq := fun _ => rfl
    outer_eq := fun _ => rfl
    disjoint_K :=
      ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩
            exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
  }
  have hCol_sub_N : Set.range outerCollar.collarMap ⊆ F.N k := by
    rintro _ ⟨p, rfl⟩
    exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  -- `pair_in_collar` via `close2CollarEmbed_doublePoints`
  have hPt_eq : ∀ s : Bool,
      Φ (mkEuc4 0 (if s then 1 else -1) 0 0) =
        (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) := fun s => by
    let sval : ℝ := if s then 1 else -1
    have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
      ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
    dsimp only [Φ]
    rw [hpt, F.Φ_F k sval 0 (by cases s <;> norm_num [sval] <;> linarith [F.ρ_c_pos k])
      (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
    have hbase_eq : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
        ((F.D.sideParam k true (endParam s) : ClosedD2) : Euc 2) := by
      change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
        (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
        F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam s))
      congr 1
      cases F.orient k <;> cases s <;> ext j <;> fin_cases j <;>
        simp [sval, stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
    have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by
      ext j; fin_cases j <;> rfl
    have hori : F.D.orientedFirstStripMap k (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0]) =
        (A.F (F.D.pair k).firstDisc).core (F.D.sideParam k true (endParam s)) := by
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        stage3StripBaseLift
      rw [hz]
      simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k)
          (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
          handleToEuc4 (F.D.sideParam k true (endParam s), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase_eq]; rfl
      rw [harg]
      exact (A.F (F.D.pair k).firstDisc).extMap_eq _
    rw [hori, F.D.sideParam_end k true s]
    rfl
  have hPair_col : ∀ s : Bool,
      (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
        outerCollar.collarMap '' outerCollarClosedHalf := by
    intro s
    let pt : Euc4 := if s then fingerPosPt else fingerNegPt
    have hpt_dom : pt ∈ twistedWhitneyCollarDomain := by
      cases s
      · exact twistedWhitneyModel_doublePoints.2
      · exact twistedWhitneyModel_doublePoints.1
    let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt)
    have h12 : (1 / 2 : ℝ) < ‖(h.1 : Euc 2)‖ := by
      have h1 : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖ := hpt_dom.2
      change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖)⁻¹ •
        (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
      exact (lt_div_iff₀ (by positivity)).2 (by linarith)
    let p : outerCollarAnnulus := ⟨h, by change (1 / 4 : ℝ) ≤ ‖(h.1 : Euc 2)‖; linarith only [h12]⟩
    refine ⟨p, h12.le, ?_⟩
    change Φ (topTwistDiffeo W.m (close2CollarEmbed r_e (handleToEuc4 h))) = _
    have hdp : close2CollarEmbed r_e (handleToEuc4 h) = mkEuc4 0 (if s then 1 else -1) 0 0 := by
      cases s
      · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).2
      · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).1
    rw [hdp, topTwistDiffeo_eq_self_of_abs_ge W.m (by cases s <;> norm_num)]
    exact hPt_eq s
  -- Step 3: Build the inner framed disc `D₀` on `b₀` (= `b_W` retyped to `K`)
  let b₀ : FramedDiskBoundary M K :=
    ⟨b_W.map, b_W.isEmbedding,
      b_W.disjoint_obstacle.mono_right (Set.subset_union_left.trans Set.subset_union_left)⟩
  let ext : Euc4 → M := W.Ψ_W ∘ swarmW04GHandleMap r_e
  have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_e z ∈ Metric.thickening W.r_W parabLens4D :=
    fun z => Metric.thickening_mono hr_e_W _ (swarmW04G_handleMap_mem_thickening hr_e0 hr_e4 z)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext := fun z =>
    (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
      (swarmW04G_contDiff_handleMap hr_e0 hr_e4).contMDiff.contMDiffAt
  have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ext z) ∘ ext) z) := fun z hz => by
    obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hr_e0 hr_e4 hz
    exact swarmW04D_bij_comp
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
      (W.bij_fderiv_Ψ _ (hmem_W z)) hd hb
  have hrange_W : Set.range (fun p : StandardHandle => ext (handleToEuc4 p)) ⊆
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, hmem_W _, rfl⟩
  have hdisj_K : Disjoint (Set.range (fun p : StandardHandle => ext (handleToEuc4 p))) K :=
    (W.disj_K.mono_right Set.subset_union_left).mono_left hrange_W
  have hdisj_bdy : Disjoint (Set.range (fun p : StandardHandle => ext (handleToEuc4 p)))
      (⋃ l, Set.range (P.boundary l).map) :=
    (W.disj_K.mono_right Set.subset_union_right).mono_left hrange_W
  have hagrees : ∀ p : attachingRegion, ext (handleToEuc4 p.1) = b₀.map p := fun p => by
    change W.Ψ_W (swarmW04GHandleMap r_e (handleToEuc4 p.1)) =
      collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), _⟩, p.1.2))
    rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p.1)]
    rw [hce_eq_W _ (hAtt_sub_dom p)]
    rfl
  have hloc : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : StandardHandle => ext (handleToEuc4 q)) U := fun p => by
    obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
      swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
      swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
    exact ⟨handleToEuc4 ⁻¹' V,
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
      fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
  let D₀ : CInfFramedDisc b₀ := {
    framing := ⟨fun p => ext (handleToEuc4 p),
      hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := hagrees
    disjoint_K := hdisj_K
    locally_injective := hloc
    extMap := ext
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl
  }
  have hD₀_core : ∀ x : ClosedD2, D₀.core x = W.wCore (swarmW04GCoreParam r_e x) := fun x => by
    change W.Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
    rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]
    rfl
  -- Step 4: Verify all 11 fields of `SwarmW04EDiscGP0 A D₀`!
  obtain ⟨I_env, hI_env_fin, hI_env⟩ := F.env_finite k
  have hD₀_b_avoid_F : ∀ (q : attachingRegion) (l : ι) (w : ClosedD2), b₀.map q ≠ (A.F l).core w :=
    fun q l w h => Set.disjoint_left.mp b_W.disjoint_obstacle ⟨q, rfl⟩
      (Or.inr (mem_iUnion.mpr ⟨l, w, h.symm⟩))
  have hD₀_b_avoid_G : ∀ (q : attachingRegion) (l : ι) (u : SphereS2), b₀.map q ≠ (A.G l).core u :=
    fun q l u h => Set.disjoint_left.mp (F.N_avoid k)
      (hCol_sub_N ⟨_, outerCollar.seam_eq q⟩) (Or.inr (mem_iUnion.mpr ⟨l, u, h.symm⟩))
  have hD₀_open_of_hit : ∀ z : ClosedD2,
      D₀.core z ∈ (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core →
      (z : Euc 2) ∈ OpenD2 := fun z hz =>
    swarmW04E_core_open_of_not_bdy D₀ fun ⟨q, hq⟩ => by
      rcases hz with hF | hG
      · obtain ⟨l, w, hw⟩ := mem_iUnion.mp hF
        exact hD₀_b_avoid_F q l w (hq.trans hw.symm)
      · obtain ⟨l, u, hu⟩ := mem_iUnion.mp hG
        exact hD₀_b_avoid_G q l u (hq.trans hu.symm)
  have hD₀_germ : ∀ z : ClosedD2, (z : Euc 2) ∈ OpenD2 →
      discCoreMap4D D₀ =ᶠ[𝓝 (z : Euc 2)] (fun v => W.wCore (swarmW04GCoreParam r_e v)) := fun z hz => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
    rw [discCoreMap4D_eq_core D₀ ⟨v, Metric.ball_subset_closedBall hv⟩]
    exact hD₀_core ⟨v, Metric.ball_subset_closedBall hv⟩
  have hK_core_cpt : IsCompact (swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall _ _).image (swarmW04G_contDiff_coreParam hr_e0 hr_e4).continuous
  have hK_core_sub : swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) 1 ⊆
      swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨u, hu, rfl⟩
    have hint := swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (mem_closedBall_zero_iff.mp hu)
    exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hfin_core : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
      (∀ p ∈ parabLensInt2D, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore f p y) →
      {pq : ClosedD2 × ClosedD2 | D₀.core pq.1 = f pq.2.1}.Finite := by
    intro f hf htr
    have hfin2 : {pq : Euc 2 × Euc 2 |
        pq.1 ∈ swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) 1 ∧
        pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore pq.1 = f pq.2}.Finite :=
      finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
        hK_core_cpt
        (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hK_core_sub
        (swarmW04_wCore_contMDiffOn W)
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        hf.contMDiffOn (fun x hx y hy => by
          obtain ⟨u, hu, rfl⟩ := hx
          exact htr _ (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (mem_closedBall_zero_iff.mp hu)) y hy)
    refine Set.Finite.of_finite_image
      (f := fun pq : ClosedD2 × ClosedD2 => (swarmW04GCoreParam r_e pq.1.1, pq.2.1))
      (hfin2.subset ?_) ?_
    · rintro _ ⟨pq, hpq, rfl⟩
      refine ⟨⟨pq.1.1, pq.1.2, rfl⟩, pq.2.2, ?_⟩
      have hpq' : D₀.core pq.1 = f pq.2.1 := hpq
      rwa [hD₀_core] at hpq'
    · intro pq _ pq' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h.1))
        (Subtype.ext h.2)
  have hGP0 : SwarmW04EDiscGP0 A D₀ := by
    refine
      { bij := fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p)
        dp_fin := ?_
        dp_open := ?_
        bdy_avoid := fun z hz => Set.disjoint_left.mp hdisj_bdy (D₀.range_core_subset ⟨z, rfl⟩) hz
        b_avoid_F := hD₀_b_avoid_F
        b_avoid_G := hD₀_b_avoid_G
        hitF_fin := ?_
        hitF_tr := ?_
        hitG_fin := ?_
        hitG_tr := ?_
        avoid_dp := fun z a b' hab hEq => by
          rw [hD₀_core]
          exact F.whole_avoid_dp k _
            (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z)) a b' hab hEq }
    · -- `dp_fin`
      refine Set.Finite.of_finite_image
        (f := fun pq : ClosedD2 × ClosedD2 =>
          (swarmW04GCoreParam r_e pq.1.1, swarmW04GCoreParam r_e pq.2.1))
        (W.core_finite_dp.subset ?_) ?_
      · rintro _ ⟨pq, ⟨hne, heq⟩, rfl⟩
        rw [hD₀_core, hD₀_core] at heq
        exact ⟨parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 pq.1)),
          parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 pq.2)),
          fun h => hne (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h)), heq⟩
      · intro pq _ pq' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h.1))
          (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h.2))
    · -- `dp_open` (via `r_e ≤ δ_dp`)
      intro z₁ z₂ hne heq
      rw [hD₀_core, hD₀_core] at heq
      have hne' : swarmW04GCoreParam r_e z₁.1 ≠ swarmW04GCoreParam r_e z₂.1 :=
        fun h => hne (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h))
      have h1_lens := parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z₁))
      have h2_lens := parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z₂))
      have hz1 : ‖(z₁ : Euc 2)‖ < 1 :=
        lt_of_le_of_ne (norm_le_one_of_closedD2 z₁) fun h1 =>
          hδ_dp _ (Metric.thickening_mono (by linarith) _
            (swarmW04G_coreParam_bdry_mem_thickening hr_e0 hr_e4 h1)) h1_lens _ h2_lens hne' heq
      have hz2 : ‖(z₂ : Euc 2)‖ < 1 :=
        lt_of_le_of_ne (norm_le_one_of_closedD2 z₂) fun h2 =>
          hδ_dp _ (Metric.thickening_mono (by linarith) _
            (swarmW04G_coreParam_bdry_mem_thickening hr_e0 hr_e4 h2)) h2_lens _ h1_lens hne'.symm heq.symm
      exact ⟨mem_ball_zero_iff.mpr hz1, mem_ball_zero_iff.mpr hz2⟩
    · -- `hitF_fin`
      refine (hI_env_fin.biUnion fun l _ =>
        (hfin_core (discCoreMap4D (A.F l)) (swarmW03_contMDiff_discCoreMap4D _)
          (fun p hp y hy => F.whole_F_tr k l p hp ⟨y, hy⟩)).image
          (fun pq : ClosedD2 × ClosedD2 => (pq.1, l, pq.2))).subset ?_
      rintro ⟨z, l, w⟩ hEq
      have hEq' : D₀.core z = (A.F l).core w := hEq
      have hl : l ∈ I_env := hI_env l _
        (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z))
        (Or.inl (by rw [← hD₀_core, hEq']; exact (A.F l).range_core_subset ⟨w, rfl⟩))
      refine mem_iUnion₂.mpr ⟨l, hl, ⟨(z, w), ?_, rfl⟩⟩
      change D₀.core z = discCoreMap4D (A.F l) w.1
      rw [discCoreMap4D_eq_core]; exact hEq'
    · -- `hitF_tr`
      intro z l w hzw
      have hz : (z : Euc 2) ∈ OpenD2 := hD₀_open_of_hit z (Or.inl (mem_iUnion.mpr ⟨l, w, hzw.symm⟩))
      rw [swarmW04E_sign_congr_nhds P.orient (hD₀_germ z hz)]
      have hEq : W.wCore (swarmW04GCoreParam r_e z.1) = discCoreMap4D (A.F l) w.1 := by
        rw [discCoreMap4D_eq_core, ← hD₀_core, hzw]
      exact swarmW04G_tr_transport P.orient W hr_e0 hr_e4 (norm_le_one_of_closedD2 z) hEq
        (F.whole_F_tr k l _ (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z)) w)
    · -- `hitG_fin`
      intro l
      have hGPlus_tr : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G l)) p u := by
        intro p hp u hu
        have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
        rw [swarmW04E_sphereLocalCoreMap4D_eq] at h
        simpa using h
      have hGMinus_tr : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G l)) p u := by
        intro p hp u hu
        have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
        rw [swarmW04E_sphereLocalCoreMap4D_eq] at h
        have hneg : ¬ (0 : ℝ) ≤ (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) 2 := by
          change ¬ (0 : ℝ) ≤ -1; norm_num
        rw [ite_eq_right hneg] at h
        exact h
      refine (((hfin_core _ (swarmW04E_contMDiff_GPlus _) hGPlus_tr).image
        (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemispherePlus pq.2.1,
          sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)))).union
        ((hfin_core _ (swarmW04E_contMDiff_GMinus _) hGMinus_tr).image
        (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemisphereMinusOriented pq.2.1,
          sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2))))).subset ?_
      rintro ⟨z, u⟩ hEq
      have hEq' : D₀.core z = (A.G l).core u := hEq
      have hcore := swarmW04E_core_eq_hemi (A.G l) u
      have hpar := sphereLocalParam4D_sphereLocalCoord4D u
      have hu := swarmW04E_sphereLocalCoord4D_norm_le u
      unfold sphereLocalParam4D at hpar
      by_cases hu2 : 0 ≤ (u : Euc 3) 2
      · rw [ite_eq_left hu2] at hcore hpar
        refine Or.inl ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩),
          hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
      · rw [ite_eq_right hu2] at hcore hpar
        refine Or.inr ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩),
          hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
    · -- `hitG_tr`
      intro z l u hzu
      have hz : (z : Euc 2) ∈ OpenD2 := hD₀_open_of_hit z (Or.inr (mem_iUnion.mpr ⟨l, u, hzu.symm⟩))
      rw [swarmW04E_sign_congr_nhds P.orient (hD₀_germ z hz)]
      have hEq : W.wCore (swarmW04GCoreParam r_e z.1) =
          sphereLocalCoreMap4D (A.G l) u (sphereLocalCoord4D u) := by
        rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hD₀_core, hzu]
      exact swarmW04G_tr_transport P.orient W hr_e0 hr_e4 (norm_le_one_of_closedD2 z) hEq
        (F.whole_G_tr k l u _ (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z)) _
          (mem_closedBall_zero_iff.mpr (swarmW04E_sphereLocalCoord4D_norm_le u)))
  -- Step 5: Remove bad double points (04E8) and tube all `F'` hits into `G'` push-offs (04E5)!
  obtain ⟨D₁, hGP, hr₁⟩ := swarmW04E_exists_dpAvoid A D₀ hGP0 hdisj_bdy
  obtain ⟨Wd, hbij, hdo, hdf, I_t, -, hImeet, hr_t⟩ :=
    swarmW04E_whitney_of_discGP A hGP b_W (fun _ => rfl)
  have hrange_Wd : Set.range Wd.framing ⊆
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∪
        ⋃ l ∈ I_t, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := fun v hv => by
    rcases hr_t hv with h | h
    · exact Or.inl (hrange_W (hr₁ h))
    · exact Or.inr h
  have hsmall : HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range Wd.framing) :=
    swarmW04E_small_of_range A W.small
      (fun l hl => (hImeet l hl).mono (Set.inter_subset_inter_right _ (hr₁.trans hrange_W)))
      hrange_Wd
  -- Anchor `Wd` on `W`'s carrier via a boundary point
  set x₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hx₀_def
  have hx₀n : ‖x₀‖ = 1 := by rw [hx₀_def, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hx₀D : x₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hx₀n.le
  have hx₀S : x₀ ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr hx₀n
  have hanch : (W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∩ Set.range Wd.framing).Nonempty := by
    let p₀ : attachingRegion := ⟨(⟨x₀, hx₀D⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hx₀S⟩
    refine ⟨Wd.framing p₀.1, ?_, ⟨p₀.1, rfl⟩⟩
    rw [Wd.agrees_boundary p₀]
    have hD0_eq : b_W.map p₀ = D₀.framing p₀.1 := (D₀.agrees_boundary p₀).symm
    rw [hD0_eq]
    exact hrange_W ⟨p₀.1, rfl⟩
  exact ⟨b_W, b_W_K, outerCollar, Wd, hCol_sub_N, hPair_col, hsmall, hbij, hdo, hdf, hanch⟩

end PerPairCollarAndDisc

/-! ## Section 4: Global `SwarmW04FCollarData`, Unconditional `Stage3CleanDualOutput` & `SwarmW02WhitneyDiscObligation` -/

section GlobalAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional producer of `SwarmW04FCollarData` and the matched Whitney disc family**:
discharges the exact existential hypothesis `hC` of `swarmW04F_stage3_of_exists_collar` (Module 04F). -/
theorem swarmW04G_exists_collarData (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (F : SwarmW04EGPFamily A)
      (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (Wd : ∀ k, CInfFramedDisc (b_W k)),
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing)) ∧
      LocallyFinite (fun k => Set.range (Wd k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap)
          (handleToEuc4 p))) ∧
      (∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      (∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) ∧
      Nonempty (SwarmW04FCollarData F b_W) := by
  classical
  obtain ⟨F⟩ := swarmW04G_exists_wholeFamily A
  choose b_W b_W_K outerCollar Wd hCol_N hPair hsmall hbij hdo hdf hanch using
    fun k => F.exists_pair_collar_and_whitney k
  have hlf : LocallyFinite (fun k => Set.range (Wd k).framing) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    exact stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := fun k => (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) F.W_lf
      hanch (stage4PieceRadius_A3 η_fill) hsmall
  have hbW_sub_N : ∀ k, Set.range (b_W k).map ⊆ F.N k := fun k => by
    rintro _ ⟨p, rfl⟩
    exact hCol_N k ⟨_, (outerCollar k).seam_eq p⟩
  let C : SwarmW04FCollarData F.toSwarmW04EGPFamily b_W := {
    b_W_pw := fun k l hkl => (F.N_pw hkl).mono (hbW_sub_N k) (hbW_sub_N l)
    b_W_K := b_W_K
    outerCollar := outerCollar
    pair_in_collar := hPair
    collar_in_N := hCol_N
  }
  exact ⟨F.toSwarmW04EGPFamily, b_W, Wd, hsmall, hlf, hbij, hdo, hdf, ⟨C⟩⟩

/-- **UNCONDITIONAL `Stage3CleanDualOutput` keeping the exact disc and dual cores of `A`**
at the Stage 4 piece scale, discharging Frontier #2's Stage 3 Whitney disc & outer collar engine. -/
theorem swarmW04G_exists_stage3CleanDualOutput (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill),
      (∀ i, (S.F' i).core = (A.F i).core) ∧ (∀ i, (S.G' i).core = (A.G i).core) :=
  swarmW04F_stage3_of_exists_collar η_fill P A (swarmW04G_exists_collarData η_fill P A)

/-- **UNCONDITIONAL discharge of `SwarmW02WhitneyDiscObligation`** (Module 02). -/
theorem swarmW04G_whitneyDiscObligation : SwarmW02WhitneyDiscObligation := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨F, b_W, Wd, hsmall, hlf, hbij, hdo, hdf, ⟨C⟩⟩ :=
    swarmW04G_exists_collarData η_fill P A
  exact ⟨F.D, ⟨F.whitneyData_of_collar b_W Wd hsmall hlf hbij hdo hdf C⟩⟩

end GlobalAssembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04G_close2CollarEmbed_bidisc_mem_thickening
#print axioms Poincare4DModern.Core.swarmW04G_outer_twist_slot
#print axioms Poincare4DModern.Core.swarmW04G_exists_wholeFamily
#print axioms Poincare4DModern.Core.SwarmW04GWholeFamily.exists_pair_collar_and_whitney
#print axioms Poincare4DModern.Core.swarmW04G_exists_collarData
#print axioms Poincare4DModern.Core.swarmW04G_exists_stage3CleanDualOutput
#print axioms Poincare4DModern.Core.swarmW04G_whitneyDiscObligation
