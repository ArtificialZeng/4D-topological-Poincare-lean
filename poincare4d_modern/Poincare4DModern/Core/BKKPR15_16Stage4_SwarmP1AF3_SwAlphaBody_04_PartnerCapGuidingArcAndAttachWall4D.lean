/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01_ActualCrossingToRealWallPatch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D

/-!
# Path Alpha `V3B` Partner-Cap Clean Guiding Arc, Real-Wall Attaching Identity & Pre-Compressed Source Patches (`SwAlphaBody_04`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_04_PartnerCapGuidingArcAndAttachWall4D`)

Zero-overlap real-Stage-4 bridge built strictly on **ALREADY-COMPILED** `.olean`s
(`Sub25BInj_04B`, `SwCaseAAlt_05`, `CdxSolUltra_01`, `Sub24Seal_03`), supplying the two missing
geometric links for `@alpha-finger-patch` (`SwFPatch_01`), `@sub25-bb-push` (`SwBBPush_03`),
`CdxSolUltra_01`, and `SwAlphaBody_03`:

1. **`swAlphaBody04_parB_attachCore_eq_realWallChart` & `swAlphaBody04_parB_cap_bdry_eq_realWallChart`**:
   For ANY actual Stage-1 `.parallelTorus` B-partner `(k_y, j_y)` and ANY boundary point `u : BoundaryS1`,
   pins the actual attaching core `(G.C y).disc.core (boundaryS1ToD2 u) = cdxUltra25_attachCore ((S1.T k_y).stage.toThickened.basisB j_y) u`
   LITERALLY to the center `swCaseAAltRealWallChart Qv l_y θ_y θ₀ e (WithLp.toLp 2 ![1, 0, 0, 0])`
   (for EVERY `e : ℝ`, with `θ_y = Real.arcsin (-(8 * α_y))`, `|θ_y| ≤ 3/4`, `Real.sin θ_y = -(8 * α_y)`).
2. **`swAlphaBody04_openD2_clean_arc_to_boundary` & `swAlphaBody04_genericCap_crossingPreimages_finite`**:
   Proves that the set of ALL other crossing preimages on `G.C y` (across ALL caps `G.C w`, both
   self-hits and cross-hits) is finite inside `ball 0 (G.r_col y)`, and builds an explicit continuous
   guiding arc `γ : C(unitInterval, ClosedD2)` from `v₀ ∈ OpenD2` to ANY `w_att : BoundaryS1`
   strictly avoiding any finite bad set on `[0, 1)`.
3. **`swAlphaBody04_actualPartnerCap_clean_guidingArc_to_wall`**:
   On the ACTUAL `(G, Sel, p : S2BPuncIdx Sel)` with partner `y = (Sel.partner p.1 p.2).1`, produces
   a continuous guiding arc `γ_M : C(unitInterval, M)` on `Set.range (G.C y).disc.core` from the
   actual selected crossing `(G.C p.1).disc.core p.2.1` to ANY chosen boundary point of `G.C y`
   (hitting `swCaseAAltRealWallChart Qv l_y θ_y θ₀ e ![1, 0, 0, 0]` on B-partners!) whose interior
   `0 < t < 1` avoids EVERY other cap core `(G.C w).disc.core`, avoids `s2bZopen Qv S1` (all Stage-1
   bodies, `v0Stage4Obs Qv`, `extra05E_crescentUnion Qv`), and avoids `s2bZcore sep y`!
4. **`swAlphaBody04_compressed_source_real_wall_patches`**:
   Removes `CdxSolUltra_01`'s `ball 0 (1/2)` restriction for ANY `R₀ < 1` (e.g. `G.r_col x < 1`!)
   by pre-composing `Sub24Seal_03.sub24Seal_radialCompress_cap` into `ball 0 (3/8) ⊂ ball 0 (1/2)`
   before invoking compiled `CdxSolUltra_01.cdxSolUltra_source_real_wall_patches_of_compatible_diffeos`!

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

/-! ## Section 1: Exact B-Partner Attaching-Core Match to `SwCaseAAlt_05.swCaseAAltRealWallChart` -/

section AttachWallMatch

private lemma swAlphaBody04_rotAngle2D_arg_eq (w : BoundaryS1) :
    rotAngle2D (Complex.arg (⟨w.1 0, w.1 1⟩ : ℂ)) torusBaseE0 = w.1 := by
  have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hsq : w.1 0 * w.1 0 + w.1 1 * w.1 1 = 1 := by
    have h := EuclideanSpace.norm_sq_eq w.1
    rw [Fin.sum_univ_two, hw1, one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith
  have hzn : ‖(⟨w.1 0, w.1 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [hsq]
  have hne : (⟨w.1 0, w.1 1⟩ : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at hzn; norm_num at hzn
  ext i; fin_cases i
  · simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
    rw [Complex.cos_arg hne, hzn, div_one]; rfl
  · simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero]
    rw [Complex.sin_arg, hzn, div_one]; rfl

private lemma swAlphaBody04_arcsin_bounds {α : ℝ} (hα : |α| ≤ 1 / 16) :
    |Real.arcsin (-(8 * α))| ≤ 3 / 4 ∧ Real.sin (Real.arcsin (-(8 * α))) = -(8 * α) := by
  have hx : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
  have hsin_eq : Real.sin (Real.arcsin (-(8 * α))) = -(8 * α) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  refine ⟨?_, hsin_eq⟩
  have hsin34 : (1 / 2 : ℝ) < Real.sin (3 / 4) := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)
    linarith
  have hpi := Real.pi_gt_three
  have hmem_θ : Real.arcsin (-(8 * α)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have h1 : -(3 / 4 : ℝ) ≤ Real.arcsin (-(8 * α)) := by
    by_contra! hlt
    have hlt_s := Real.strictMonoOn_sin hmem_θ ⟨by linarith, by linarith⟩ hlt
    rw [hsin_eq, Real.sin_neg] at hlt_s; linarith [(abs_le.mp hx).1]
  have h2 : Real.arcsin (-(8 * α)) ≤ 3 / 4 := by
    by_contra! hgt
    have hlt_s := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem_θ hgt
    rw [hsin_eq] at hlt_s; linarith [(abs_le.mp hx).2]
  exact abs_le.mpr ⟨h1, h2⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Exact Stage-1 `.parallelTorus` B-Partner Attaching Core = `swCaseAAltRealWallChart` Center**:
For ANY Stage-1 `.parallelTorus` B-partner `(k_y, j_y)` and ANY boundary point `u : BoundaryS1`,
`cdxUltra25_attachCore ((S1.T k_y).stage.toThickened.basisB j_y) u` equals
`swCaseAAltRealWallChart Qv l_y θ_y θ₀ e (WithLp.toLp 2 ![1, 0, 0, 0])` for EVERY `e : ℝ`! -/
theorem swAlphaBody04_parB_attachCore_eq_realWallChart
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    {hG : (S1.T k_y).stage.toThickened.genus = (S1.C k_y).g}
    (hpar : S1.isParTorus k_y (j_y.cast hG)) (u : BoundaryS1) (e : ℝ) :
    let j' := j_y.cast hG
    let l_y := S1.parTorusLabel k_y j' hpar
    let α_y := S1.parTorusAlpha k_y j' hpar
    let θ_y := Real.arcsin (-(8 * α_y))
    let u' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
    let θ₀ := Complex.arg (⟨u'.1 0, u'.1 1⟩ : ℂ)
    |θ_y| ≤ 3 / 4 ∧ Real.sin θ_y = -(8 * α_y) ∧
    cdxUltra25_attachCore ((S1.T k_y).stage.toThickened.basisB j_y) u =
      swCaseAAltRealWallChart Qv l_y θ_y θ₀ e (WithLp.toLp 2 ![1, 0, 0, 0]) := by
  intro j' l_y α_y θ_y u' θ₀
  have hα : |α_y| ≤ 1 / 16 := (S1.parTorus_bounds k_y j' hpar).1
  obtain ⟨hθ_le, hsin_eq⟩ := swAlphaBody04_arcsin_bounds hα
  refine ⟨hθ_le, hsin_eq, ?_⟩
  rw [sub25BInj_parBBridge_t1_eq_parB_attachCore S1 k_y j_y hpar u]
  unfold sub25BInjParBBridgePt swCaseAAltRealWallChart swCaseAAltRealWallModel
  rw [hLift.basisB_map_eq l_y (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩),
    ← swarmModelMeridianB.agrees_boundary (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩)]
  congr 1
  change swarmMeridianBExt (handleToEuc4 (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩).1) = _
  congr 1
  unfold handleToEuc4 sub25BInjParBBridgeAttPt boundaryS1ToD2
  congr 1
  apply Prod.ext
  · change u'.1 = (1 : ℝ) • rotAngle2D (θ₀ + e * 0) torusBaseE0
    rw [mul_zero, add_zero, one_smul]
    exact (swAlphaBody04_rotAngle2D_arg_eq u').symm
  · ext i; fin_cases i
    · change (0 : ℝ) = (0 : ℝ) * (Real.cos (θ_y + e * 0) / Real.cos θ_y)
      rw [zero_mul]
    · change -(8 * (1 : ℝ) * α_y) = Real.sin (θ_y + e * 0)
      rw [mul_one, mul_zero, add_zero, hsin_eq]

/-- Corollary on an actual generic B-partner cap `G.C y`: its boundary core at `u : BoundaryS1`
equals `swCaseAAltRealWallChart Qv l_y θ_y θ₀ e ![1, 0, 0, 0]`! -/
theorem swAlphaBody04_parB_cap_bdry_eq_realWallChart
    {η_fill : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P'}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P'.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (hpar : S1.isParTorus k_y (j_y.cast (sep.hG_eq k_y)))
    (u : BoundaryS1) (e : ℝ) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k_y, ⟨.inr j_y, hpar⟩⟩
    let j' := j_y.cast (sep.hG_eq k_y)
    let l_y := S1.parTorusLabel k_y j' hpar
    let α_y := S1.parTorusAlpha k_y j' hpar
    let θ_y := Real.arcsin (-(8 * α_y))
    let u' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
    let θ₀ := Complex.arg (⟨u'.1 0, u'.1 1⟩ : ℂ)
    |θ_y| ≤ 3 / 4 ∧ Real.sin θ_y = -(8 * α_y) ∧
    (G.C y).disc.core (boundaryS1ToD2 u) =
      swCaseAAltRealWallChart Qv l_y θ_y θ₀ e (WithLp.toLp 2 ![1, 0, 0, 0]) := by
  intro y j' l_y α_y θ_y u' θ₀
  have hbdry : (G.C y).disc.core (boundaryS1ToD2 u) =
      cdxUltra25_attachCore ((S1.T k_y).stage.toThickened.basisB j_y) u := by
    let q : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    exact (G.C y).disc.agrees_boundary q
  rw [hbdry]
  exact swAlphaBody04_parB_attachCore_eq_realWallChart Qv hLift S1 k_y j_y hpar u e

end AttachWallMatch

/-! ## Section 2: Clean Embedded-in-`OpenD2` Guiding Arc on Actual Partner Cap `G.C y` -/

section PartnerCapGuidingArc

/-- **Clean 2D Guiding Arc in `ClosedD2` From `v₀ ∈ OpenD2` to Any `w_att ∈ ∂D²` Avoiding a Finite Set**:
Constructs `γ : C(unitInterval, ClosedD2)` with `γ 0 = ⟨v₀, _⟩`, `(γ 1).1 = w_att.1`, and
`∀ t < 1, ‖(γ t).1‖ < 1 ∧ (γ t).1 ∉ (F_bad : Set (Euc 2))`! -/
theorem swAlphaBody04_openD2_clean_arc_to_boundary
    {v₀ : Euc 2} (hv₀ : ‖v₀‖ < 1) (F_bad : Finset (Euc 2)) (hv₀_ok : v₀ ∉ F_bad)
    (w_att : BoundaryS1) :
    ∃ γ : C(unitInterval, ClosedD2),
      (γ 0 : Euc 2) = v₀ ∧ (γ 1 : Euc 2) = w_att.1 ∧
      ∀ t : unitInterval, t.1 < 1 →
        ‖(γ t : Euc 2)‖ < 1 ∧ (γ t : Euc 2) ∉ (F_bad : Set (Euc 2)) := by
  classical
  let S : Finset (Euc 2) := F_bad.filter (fun z => ‖z‖ < 1)
  let n : ℕ := S.card
  let e : Fin n ≃ {z : Euc 2 // z ∈ S} := S.equivFin.symm
  let u : Fin n → Euc 2 := fun j => (e j).1
  have hu_lt : ∀ j : Fin n, ‖u j‖ < 1 := fun j => (Finset.mem_filter.mp (e j).2).2
  have hu_ne_v₀ : ∀ j : Fin n, u j ≠ v₀ := fun j h =>
    hv₀_ok (h ▸ (Finset.mem_filter.mp (e j).2).1)
  have hu_inj : Function.Injective u := fun j₁ j₂ h => e.injective (Subtype.ext h)
  -- Choose `R_in ∈ (max ‖v₀‖ (max_j ‖u j‖), 1)` so `R_in • w_att.1` lies strictly outside all `u j`.
  have hM_ex : ∃ M_norm : ℝ, ‖v₀‖ ≤ M_norm ∧ (∀ j : Fin n, ‖u j‖ ≤ M_norm) ∧ M_norm < 1 := by
    have hstep : ∀ s : Finset (Fin n), ∃ M_norm : ℝ,
        ‖v₀‖ ≤ M_norm ∧ (∀ j ∈ s, ‖u j‖ ≤ M_norm) ∧ M_norm < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨‖v₀‖, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, hv₀⟩
      | insert a s ha ih =>
        obtain ⟨M', hM0, hMs, hM1⟩ := ih
        refine ⟨max M' ‖u a‖, hM0.trans (le_max_left _ _), fun j hj => ?_, max_lt hM1 (hu_lt a)⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact le_max_right _ _
        · exact (hMs j hjs).trans (le_max_left _ _)
    obtain ⟨M_norm, h0, hall, h1⟩ := hstep Finset.univ
    exact ⟨M_norm, h0, fun j => hall j (Finset.mem_univ j), h1⟩
  obtain ⟨M_norm, hM_v₀, hM_u, hM_lt1⟩ := hM_ex
  let R_in : ℝ := (M_norm + 1) / 2
  have hRin_gt_M : M_norm < R_in := by dsimp [R_in]; linarith
  have hRin_lt1 : R_in < 1 := by dsimp [R_in]; linarith
  have hRin_pos : 0 < R_in := lt_of_le_of_lt ((norm_nonneg v₀).trans hM_v₀) hRin_gt_M
  let x₁ : Euc 2 := R_in • w_att.1
  have hx₁_norm : ‖x₁‖ = R_in := by
    dsimp only [x₁]; rw [norm_smul, Real.norm_of_nonneg hRin_pos.le, mem_sphere_zero_iff_norm.mp w_att.2, mul_one]
  -- Choose uniform `δ > 0` separating all `u j` from `v₀`, `x₁`, `∂D²`, and each other.
  let gaps : Finset ℝ :=
    {(1 - R_in) / 2} ∪
    (Finset.univ.image fun j : Fin n => ‖v₀ - u j‖ / 2) ∪
    (Finset.univ.image fun j : Fin n => ‖x₁ - u j‖ / 2) ∪
    ((Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).image
      (fun p => ‖u p.1 - u p.2‖ / 3)
  have hgaps_ne : gaps.Nonempty := ⟨(1 - R_in) / 2, by simp [gaps]⟩
  have hgaps_pos : ∀ r ∈ gaps, 0 < r := by
    intro r hr
    simp only [gaps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_filter] at hr
    rcases hr with (((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨j₁, j₂⟩, hne, rfl⟩)
    · linarith
    · exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hu_ne_v₀ j).symm))
    · have hgt : ‖u j‖ < ‖x₁‖ := by rw [hx₁_norm]; exact (hM_u j).trans_lt hRin_gt_M
      have hne : x₁ ≠ u j := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
      exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hu_inj.ne hne.2))) (by norm_num)
  let δ : ℝ := gaps.inf' hgaps_ne id
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hgaps_ne).mpr hgaps_pos
  have hδ_le : ∀ r ∈ gaps, δ ≤ r := fun r hr => Finset.inf'_le id hr
  have hδ_in : ∀ j : Fin n, ‖u j‖ + δ < 1 := fun j => by
    have h1 : δ ≤ (1 - R_in) / 2 := hδ_le _ (by simp [gaps])
    linarith [hM_u j, hRin_gt_M, hRin_lt1]
  have hδ_v₀ : ∀ j : Fin n, δ < ‖v₀ - u j‖ := fun j => by
    have h1 : δ ≤ ‖v₀ - u j‖ / 2 := hδ_le _ (by simp [gaps])
    have hp : 0 < ‖v₀ - u j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hu_ne_v₀ j).symm)
    linarith
  have hδ_x₁ : ∀ j : Fin n, δ < ‖x₁ - u j‖ := fun j => by
    have h1 : δ ≤ ‖x₁ - u j‖ / 2 := hδ_le _ (by simp [gaps])
    have hgt : ‖u j‖ < ‖x₁‖ := by rw [hx₁_norm]; exact (hM_u j).trans_lt hRin_gt_M
    have hp : 0 < ‖x₁ - u j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by rw [h] at hgt; exact lt_irrefl _ hgt)
    linarith
  have hδ_sep : Pairwise fun j₁ j₂ : Fin n => δ + δ < ‖u j₁ - u j₂‖ := fun j₁ j₂ hne => by
    have h1 : δ ≤ ‖u j₁ - u j₂‖ / 3 :=
      hδ_le _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j₁, j₂), by simp [hne], rfl⟩))
    have hp : 0 < ‖u j₁ - u j₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hu_inj.ne hne))
    linarith
  obtain ⟨α, hα0, hα1, hα_ok⟩ :=
    s32c_puncturedDisk_path_avoiding_balls (fun _ => hδ_pos) hδ_in hδ_sep hv₀
      (by rw [hx₁_norm]; exact hRin_lt1) hδ_v₀ hδ_x₁
  let β_fun : unitInterval → Euc 2 := fun s => ((1 - s.1) * R_in + s.1) • w_att.1
  have hβ_cont : Continuous β_fun :=
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      continuous_subtype_val).smul continuous_const
  let p₁ : Path v₀ x₁ := ⟨α, hα0, hα1⟩
  let p₂ : Path x₁ w_att.1 :=
    ⟨⟨β_fun, hβ_cont⟩, by simp [β_fun, x₁], by simp [β_fun]⟩
  let p : Path v₀ w_att.1 := p₁.trans p₂
  have hp_norm_le1 : ∀ t : unitInterval, ‖p t‖ ≤ 1 := fun t => by
    rw [Path.trans_apply]; split_ifs with ht
    · exact (hα_ok _).1.le
    · dsimp only [p₂, β_fun, Path.coe_mk_mk, ContinuousMap.coe_mk]
      have hsc_nn : 0 ≤ (1 - (2 * t.1 - 1)) * R_in + (2 * t.1 - 1) := by
        have ht1 : 1 / 2 ≤ t.1 := le_of_not_ge ht
        nlinarith [t.2.2, hRin_pos]
      have hsc_le1 : (1 - (2 * t.1 - 1)) * R_in + (2 * t.1 - 1) ≤ 1 := by
        have ht1 : 1 / 2 ≤ t.1 := le_of_not_ge ht
        nlinarith [t.2.2, hRin_lt1]
      rw [norm_smul, Real.norm_of_nonneg hsc_nn, mem_sphere_zero_iff_norm.mp w_att.2, mul_one]
      exact hsc_le1
  let γ : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨p t, mem_closedBall_zero_iff.mpr (hp_norm_le1 t)⟩,
      Continuous.subtype_mk p.continuous _⟩
  refine ⟨γ, by simp [γ], by simp [γ], fun t ht1 => ?_⟩
  change ‖p t‖ < 1 ∧ p t ∉ (F_bad : Set (Euc 2))
  rw [Path.trans_apply]; split_ifs with ht
  · let t' : unitInterval := ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩
    refine ⟨(hα_ok t').1, fun hmem => ?_⟩
    have hmemS : p₁ t' ∈ S := Finset.mem_filter.mpr ⟨hmem, (hα_ok t').1⟩
    let j : Fin n := e.symm ⟨p₁ t', hmemS⟩
    have hj_eq : u j = p₁ t' := by simp [u, j]
    have hgt := (hα_ok t').2 j
    change δ < ‖p₁ t' - u j‖ at hgt
    rw [hj_eq, sub_self, norm_zero] at hgt
    linarith
  · have ht_half : 1 / 2 < t.1 := not_le.mp ht
    have hs_ge0 : 0 ≤ 2 * t.1 - 1 := by linarith
    have hs_lt1 : 2 * t.1 - 1 < 1 := by linarith
    have hsc_geR : R_in ≤ (1 - (2 * t.1 - 1)) * R_in + (2 * t.1 - 1) := by nlinarith [hRin_lt1]
    have hsc_lt1 : (1 - (2 * t.1 - 1)) * R_in + (2 * t.1 - 1) < 1 := by nlinarith [hRin_lt1]
    have hnorm_eq : ‖p₂ ⟨2 * t.1 - 1, ⟨hs_ge0, hs_lt1.le⟩⟩‖ =
        (1 - (2 * t.1 - 1)) * R_in + (2 * t.1 - 1) := by
      dsimp only [p₂, β_fun, Path.coe_mk_mk, ContinuousMap.coe_mk]
      rw [norm_smul, Real.norm_of_nonneg (hRin_pos.le.trans hsc_geR),
        mem_sphere_zero_iff_norm.mp w_att.2, mul_one]
    refine ⟨by rw [hnorm_eq]; exact hsc_lt1, fun hmem => ?_⟩
    have hmemS : p₂ ⟨2 * t.1 - 1, ⟨hs_ge0, hs_lt1.le⟩⟩ ∈ S :=
      Finset.mem_filter.mpr ⟨hmem, by rw [hnorm_eq]; exact hsc_lt1⟩
    let j : Fin n := e.symm ⟨p₂ ⟨2 * t.1 - 1, ⟨hs_ge0, hs_lt1.le⟩⟩, hmemS⟩
    have hj_eq : u j = p₂ ⟨2 * t.1 - 1, ⟨hs_ge0, hs_lt1.le⟩⟩ := by simp [u, j]
    have hleM := hM_u j
    rw [hj_eq, hnorm_eq] at hleM
    linarith

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- On ANY `Extra05EGenericCapFamily G` and branch `y`, the set of ALL crossing preimages on `G.C y`
(both self-hits and cross-hits against ALL branches `w`) is finite! -/
theorem swAlphaBody04_genericCap_crossingPreimages_finite
    {Idx : Type} {K_obs : Set M} {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core) (y : Idx) :
    {v : ClosedD2 | ∃ (w : Idx) (u : ClosedD2), (w, u) ≠ (y, v) ∧
      (G.C y).disc.core v = (G.C w).disc.core u}.Finite := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCpt : IsCompact (Set.range (G.C y).disc.core) := isCompact_range (G.C y).disc.core.continuous
  have hHitIdx_fin : {w : Idx | (Set.range (G.C w).disc.framing ∩ Set.range (G.C y).disc.core).Nonempty}.Finite :=
    G.lf.finite_nonempty_inter_compact hCpt
  have hSelf : {v : ClosedD2 | ∃ u : ClosedD2, u ≠ v ∧ (G.C y).disc.core v = (G.C y).disc.core u}.Finite :=
    ((G.self_fin y).image Prod.fst).subset fun v ⟨u, huv, heq⟩ => ⟨(v, u), ⟨huv.symm, heq⟩, rfl⟩
  have hCross : (⋃ w ∈ {w : Idx | (Set.range (G.C w).disc.framing ∩ Set.range (G.C y).disc.core).Nonempty},
      if hne : y = w then (∅ : Set ClosedD2) else
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C y).disc.core p.1 = (G.C w).disc.core p.2}).Finite :=
    hHitIdx_fin.biUnion fun w _ => by
      split_ifs with hne
      · exact Set.finite_empty
      · exact (G.pair_fin y w hne).image Prod.fst
  refine (hSelf.union hCross).subset ?_
  rintro v ⟨w, u, hne, heq⟩
  by_cases hwy : y = w
  · subst hwy
    refine Or.inl ⟨u, fun huv => hne (by rw [huv]), heq⟩
  · refine Or.inr (Set.mem_iUnion₂.mpr ⟨w, ⟨(G.C y).disc.core v,
      heq ▸ (G.C w).disc.range_core_subset ⟨u, rfl⟩, ⟨v, rfl⟩⟩, ?_⟩)
    rw [dite_eq_right hwy]
    exact ⟨(v, u), heq, rfl⟩

/-- **Actual Partner-Cap Clean Guiding Arc to Boundary & Real-Wall Center**:
On the ACTUAL `(G, Sel, p : S2BPuncIdx Sel)` with partner `y = (Sel.partner p.1 p.2).1`, constructs
a continuous guiding arc `γ_M : C(unitInterval, M)` inside `Set.range (G.C y).disc.core` from the
selected crossing `(G.C p.1).disc.core p.2.1` (`t = 0`) to `(G.C y).disc.core (boundaryS1ToD2 w_att)`
(`t = 1`), such that for EVERY `t ∈ (0, 1)`:
- `γ_M t` avoids EVERY other cap core `(G.C w).disc.core u` (including `w = p.1` and `w = y` off `γ t`),
- `γ_M t ∉ s2bZopen Qv S1` (avoids all Stage-1 bodies, `v0Stage4Obs Qv`, and `extra05E_crescentUnion Qv`),
- `γ_M t ∉ s2bZcore sep y` (avoids `v5cStage1ExtObstacle S1 y.1`, all `sep.M_A1`, and all `exactDualCore M_B1`),
- AND whenever `y` is a B-partner (`y.2.1 = .inr j_y`), `γ_M 1 = swCaseAAltRealWallChart Qv l_y θ_y θ₀ e ![1, 0, 0, 0]`! -/
theorem swAlphaBody04_actualPartnerCap_clean_guidingArc_to_wall
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P'}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P'.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel) (w_att : BoundaryS1) :
    let y := (Sel.partner p.1 p.2).1
    ∃ γ : C(unitInterval, ClosedD2),
      γ 0 = (Sel.partner p.1 p.2).2 ∧
      γ 1 = boundaryS1ToD2 w_att ∧
      (G.C y).disc.core (γ 0) = (G.C p.1).disc.core p.2.1 ∧
      (∀ t : unitInterval, t.1 < 1 →
        (G.C y).disc.core (γ t) ∉ s2bZopen Qv S1 ∧
        (G.C y).disc.core (γ t) ∉ s2bZcore sep y) ∧
      (∀ t : unitInterval, 0 < t.1 → t.1 < 1 →
        ∀ (w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
          (w, u) ≠ (y, γ t) → (G.C y).disc.core (γ t) ≠ (G.C w).disc.core u) := by
  classical
  intro y
  let v_p : ClosedD2 := (Sel.partner p.1 p.2).2
  have hv_lt : ‖(v_p : Euc 2)‖ < 1 :=
    (Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col y).2
  let S_all : Set ClosedD2 := {v : ClosedD2 | ∃ (w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u : ClosedD2), (w, u) ≠ (y, v) ∧ (G.C y).disc.core v = (G.C w).disc.core u}
  have hS_fin : S_all.Finite := swAlphaBody04_genericCap_crossingPreimages_finite G y
  let F_other : Finset (Euc 2) := (hS_fin.image (fun v : ClosedD2 => (v : Euc 2))).toFinset.erase v_p.1
  have hv_ok : v_p.1 ∉ F_other := Finset.notMem_erase v_p.1 _
  obtain ⟨γ, hγ0, hγ1, hγ_ok⟩ := swAlphaBody04_openD2_clean_arc_to_boundary hv_lt F_other hv_ok w_att
  -- Note: `γ t` might revisit `v_p` at some `t > 0` if `s32c` looped back to `v_p`, so truncate at last visit to `v_p`!
  let T_vp : Set ℝ := {s : ℝ | ∃ hs : s ∈ Set.Icc (0 : ℝ) 1, (γ ⟨s, hs⟩ : Euc 2) = v_p.1}
  have hT_cpt : IsCompact T_vp := by
    have hcl : IsClosed {t : unitInterval | (γ t : Euc 2) = v_p.1} :=
      isClosed_eq (continuous_subtype_val.comp γ.continuous) continuous_const
    have hEq : T_vp = Subtype.val '' {t : unitInterval | (γ t : Euc 2) = v_p.1} := by
      ext s; constructor
      · rintro ⟨hs, h⟩; exact ⟨⟨s, hs⟩, h, rfl⟩
      · rintro ⟨⟨s, hs⟩, h, rfl⟩; exact ⟨hs, h⟩
    rw [hEq]
    exact hcl.isCompact.image continuous_subtype_val
  have hT_ne : T_vp.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
  obtain ⟨s_star, hs_star_mem, hs_star_max⟩ := hT_cpt.exists_isMaxOn hT_ne continuousOn_id
  rcases hs_star_mem with ⟨hs_icc, hs_eq⟩
  have hs_lt1 : s_star < 1 := by
    rcases eq_or_lt_of_le hs_icc.2 with h1 | h1
    · exfalso
      have hnorm : ‖(γ ⟨s_star, hs_icc⟩ : Euc 2)‖ = 1 := by
        have hEq1 : (⟨s_star, hs_icc⟩ : unitInterval) = 1 := Subtype.ext h1
        rw [hEq1, hγ1]; exact mem_sphere_zero_iff_norm.mp w_att.2
      rw [hs_eq] at hnorm; linarith
    · exact h1
  let reparam : unitInterval → unitInterval := fun t =>
    ⟨s_star + t.1 * (1 - s_star), ⟨by nlinarith [hs_icc.1, t.2.1, hs_lt1], by nlinarith [t.2.2, hs_lt1]⟩⟩
  have hrep_c : Continuous reparam :=
    Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
  let γ' : C(unitInterval, ClosedD2) := γ.comp ⟨reparam, hrep_c⟩
  have hγ'0 : γ' 0 = v_p := by
    apply Subtype.ext
    change (γ (reparam 0) : Euc 2) = v_p.1
    have hEq : reparam 0 = ⟨s_star, hs_icc⟩ := Subtype.ext (by simp [reparam])
    rw [hEq, hs_eq]
  have hγ'1 : γ' 1 = boundaryS1ToD2 w_att := by
    apply Subtype.ext
    change (γ (reparam 1) : Euc 2) = w_att.1
    have hEq : reparam 1 = 1 := Subtype.ext (by simp [reparam])
    rw [hEq, hγ1]
  refine ⟨γ', hγ'0, hγ'1, by rw [hγ'0]; exact (Sel.partner_hit p.1 p.2).symm, fun t ht1 => ?_, fun t ht0 ht1 w u hne hhit => ?_⟩
  · have hrt1 : (reparam t).1 < 1 := by change s_star + t.1 * (1 - s_star) < 1; nlinarith [hs_lt1]
    have hnorm : ‖(γ' t : Euc 2)‖ < 1 := (hγ_ok (reparam t) hrt1).1
    exact ⟨G.open_disj y (γ' t) (mem_ball_zero_iff.mpr hnorm),
      Set.disjoint_left.mp (G.core_disj y) ⟨γ' t, rfl⟩⟩
  · have hrt1 : (reparam t).1 < 1 := by change s_star + t.1 * (1 - s_star) < 1; nlinarith [hs_lt1]
    have hrt_gt : s_star < (reparam t).1 := by change s_star < s_star + t.1 * (1 - s_star); nlinarith [hs_lt1]
    have hne_vp : (γ' t : Euc 2) ≠ v_p.1 := fun heq => by
      have hle : (reparam t).1 ≤ s_star := hs_star_max ⟨(reparam t).2, heq⟩
      linarith
    have hmem_other : (γ' t : Euc 2) ∈ F_other :=
      Finset.mem_erase.mpr ⟨hne_vp, Set.Finite.mem_toFinset _ |>.mpr ⟨γ' t, ⟨w, u, hne, hhit⟩, rfl⟩⟩
    exact (hγ_ok (reparam t) hrt1).2 hmem_other

end PartnerCapGuidingArc

/-! ## Section 3: Pre-Compressed Source-Local Real-Wall Patches for Arbitrary `R₀ < 1` (`G.r_col x < 1`) -/

section PreCompressedSourceWallPatches

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Pre-Compressed Source-Local Real-Wall Patch Builder (`swAlphaBody04_compressed_source_real_wall_patches`)**:
Removes `CdxSolUltra_01`'s `ball 0 (1/2)` restriction for ANY `0 < R₀ < 1` (e.g. `G.r_col x < 1`!)
by pre-composing `Sub24Seal_03.sub24Seal_radialCompress_cap` (scaling `ball 0 R₀` affinely into
`ball 0 (3/8) ⊂ ball 0 (1/2)`) before applying compiled `CdxSolUltra_01.cdxSolUltra_source_real_wall_patches_of_compatible_diffeos`! -/
theorem swAlphaBody04_compressed_source_real_wall_patches
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {R₀ : ℝ} (hR₀0 : 0 < R₀) (hR₀1 : R₀ < 1)
    {m : ℕ} (c : Fin m → Euc 2) (a d : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (had : ∀ i, a i < d i)
    (hInR₀ : ∀ i, ‖c i‖ + d i ≤ R₀)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (d i)) (ball (c j) (d j)))
    (Φ : Fin m → SmoothDiffeo4D M)
    (hAnn : ∀ i (z : Euc4), a i < ‖(euc4ToEuc2Prod z).1 - c i‖ →
      ‖(euc4ToEuc2Prod z).1 - c i‖ < d i → Φ i (C.disc.extMap z) = C.disc.extMap z)
    (hAvoid : ∀ i, Disjoint ((Φ i) '' (C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c i) (d i)})) (K_obs ∪ range b.map))
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hru_pos : ∀ i u, u ∈ closedBall (c i) (a i) → 0 < ru_of i u)
    (hru_le : ∀ i u, u ∈ closedBall (c i) (a i) → ru_of i u ≤ 3 / 2)
    (hw_le : ∀ i u, u ∈ closedBall (c i) (a i) → |w_of i u| ≤ 2)
    (hExact : ∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1]))
    (hTransition : ∀ i u, u ∈ ball (c i) (d i) →
      u ∉ closedBall (c i) (a i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∉ v6StepDKbB Qv)
    (hOutside : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ ball (c i) (d i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    let scale : ℝ := (3 / 8 : ℝ) / R₀
    let c' : Fin m → Euc 2 := fun i => scale • c i
    let a' : Fin m → ℝ := fun i => scale * a i
    ∃ (ψ : SmoothEucDiffeo 2) (C' : SmoothCap4D b),
      (∀ z : Euc 2, ‖z‖ ≤ 3 / 8 → ψ.toEquiv z = (R₀ / (3 / 8 : ℝ)) • z) ∧
      (∀ i u, u ∈ closedBall (c' i) (a' i) → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![ru_of i (ψ.toEquiv u), w_of i (ψ.toEquiv u), v.1 0, v.1 1])) ∧
      (∀ u, ‖u‖ < 1 → (∀ i, u ∉ closedBall (c' i) (a' i)) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (ψ.toEquiv p.1.1, p.2.1))) ∧
      (∀ u, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) ∧
      (∀ u, (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  intro scale c' a'
  let d' : Fin m → ℝ := fun i => scale * d i
  have hsc0 : 0 < scale := div_pos (by norm_num) hR₀0
  obtain ⟨ψ, C_comp, hExt_comp, hle1, hlt1, hlin, _, _, _, hBall⟩ :=
    sub24Seal_radialCompress_cap C hR₀0 hR₀1 (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 / 8 : ℝ) < 1)
  have hd_pos : ∀ i, 0 < d i := fun i => (ha i).trans (had i)
  have hBd : ∀ i, ‖c' i‖ + d' i ≤ 3 / 8 ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z - c i‖ < d i ↔ ‖z - c' i‖ < d' i) := fun i =>
    let h := hBall (c i) (d i) (hd_pos i) (hInR₀ i)
    ⟨h.1, h.2.2.1⟩
  have hBa : ∀ i, (∀ z : Euc 2, ‖ψ.toEquiv z - c i‖ ≤ a i ↔ ‖z - c' i‖ ≤ a' i) := fun i =>
    (hBall (c i) (a i) (ha i) (by linarith [hInR₀ i, had i])).2.2.2.2
  have hInHalf : ∀ i, ball (c' i) (d' i) ⊆ ball (0 : Euc 2) (1 / 2) := fun i z hz => by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - c' i‖ < d' i := by simpa [mem_ball, dist_eq_norm] using hz
    have htri := norm_add_le (z - c' i) (c' i)
    rw [sub_add_cancel] at htri
    linarith [(hBd i).1]
  have hInt' : ∀ i, closedBall (c' i) (d' i) ⊆ OpenD2 := fun i z hz => by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - c' i‖ ≤ d' i := by simpa [mem_closedBall, dist_eq_norm] using hz
    have htri := norm_add_le (z - c' i) (c' i)
    rw [sub_add_cancel] at htri
    linarith [(hBd i).1]
  have hSep' : Pairwise fun i j => Disjoint (ball (c' i) (d' i)) (ball (c' j) (d' j)) :=
    fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => by
      have hi : ψ.toEquiv z ∈ ball (c i) (d i) := by
        rw [mem_ball, dist_eq_norm]; exact ((hBd i).2 z).mpr (by simpa [mem_ball, dist_eq_norm] using hzi)
      have hj : ψ.toEquiv z ∈ ball (c j) (d j) := by
        rw [mem_ball, dist_eq_norm]; exact ((hBd j).2 z).mpr (by simpa [mem_ball, dist_eq_norm] using hzj)
      exact Set.disjoint_left.mp (hSep hij) hi hj
  have hAnn' : ∀ i (z : Euc4), a' i < ‖(euc4ToEuc2Prod z).1 - c' i‖ →
      ‖(euc4ToEuc2Prod z).1 - c' i‖ < d' i → Φ i (C_comp.disc.extMap z) = C_comp.disc.extMap z := by
    intro i z hlo hhi
    rw [hExt_comp z]
    apply hAnn i (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact lt_of_not_ge fun hle => not_le_of_gt hlo (((hBa i) _).mp hle)
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ((hBd i).2 _).mpr hhi
  have hAvoid' : ∀ i, Disjoint ((Φ i) '' (C_comp.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c' i) (d' i)})) (K_obs ∪ range b.map) := fun i => by
    refine (hAvoid i).mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    let p' : StandardHandle :=
      (⟨ψ.toEquiv p.1.1, mem_closedBall_zero_iff.mpr ((hle1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
    have hp' : (p'.1 : Euc 2) ∈ ball (c i) (d i) := by
      rw [mem_ball, dist_eq_norm]
      exact ((hBd i).2 p.1.1).mpr (by simpa [mem_ball, dist_eq_norm] using hp)
    have hfr_eq : C_comp.disc.framing p = C.disc.framing p' := by
      rw [← C_comp.disc.extMap_eq p, hExt_comp, ← C.disc.extMap_eq p', euc4ToEuc2Prod_handleToEuc4]
      rfl
    exact ⟨C.disc.framing p', ⟨p', hp', rfl⟩, by rw [hfr_eq]⟩
  have hA_map : ∀ i u, u ∈ closedBall (c' i) (a' i) → ψ.toEquiv u ∈ closedBall (c i) (a i) := fun i u hu => by
    rw [mem_closedBall, dist_eq_norm]
    exact ((hBa i) u).mpr (by simpa [mem_closedBall, dist_eq_norm] using hu)
  have hD_map : ∀ i u, u ∈ ball (c' i) (d' i) → ψ.toEquiv u ∈ ball (c i) (d i) := fun i u hu => by
    rw [mem_ball, dist_eq_norm]
    exact ((hBd i).2 u).mpr (by simpa [mem_ball, dist_eq_norm] using hu)
  obtain ⟨C', hC'_exact, hC'_clear, hC'_half, hC'_fib, hC'_34⟩ :=
    cdxSolUltra_source_real_wall_patches_of_compatible_diffeos Qv hLift hCorner_pw C_comp
      c' a' d' (fun i => mul_pos hsc0 (ha i)) (fun i => mul_lt_mul_of_pos_left (had i) hsc0)
      hInt' hSep' hInHalf Φ hAnn' hAvoid' l_of θ_of θ₀_of e_of hθ_of he_of
      (fun i u => ru_of i (ψ.toEquiv u)) (fun i u => w_of i (ψ.toEquiv u))
      (fun i u hu => hru_pos i _ (hA_map i u hu))
      (fun i u hu => hru_le i _ (hA_map i u hu))
      (fun i u hu => hw_le i _ (hA_map i u hu))
      (fun i u hu v => by
        rw [hExt_comp, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hExact i _ (hA_map i u hu) v)
      (fun i u hu hna v => by
        rw [hExt_comp, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hTransition i _ (hD_map i u hu)
          (fun ha' => hna (by
            rw [mem_closedBall, dist_eq_norm]
            exact ((hBa i) u).mp (by simpa [mem_closedBall, dist_eq_norm] using ha'))) v)
      (fun u hu hout v => by
        rw [hExt_comp, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hOutside _ ((hlt1 u).mpr hu)
          (fun i hi => hout i (by
            rw [mem_ball, dist_eq_norm]
            exact ((hBd i).2 u).mp (by simpa [mem_ball, dist_eq_norm] using hi))) v)
  refine ⟨ψ, C', hlin, hC'_exact, hC'_clear, fun p hp => ?_, hC'_fib, hC'_34⟩
  rw [hC'_half p hp, ← C_comp.disc.extMap_eq p, hExt_comp, euc4ToEuc2Prod_handleToEuc4]

end PreCompressedSourceWallPatches

#print axioms swAlphaBody04_parB_attachCore_eq_realWallChart
#print axioms swAlphaBody04_parB_cap_bdry_eq_realWallChart
#print axioms swAlphaBody04_openD2_clean_arc_to_boundary
#print axioms swAlphaBody04_genericCap_crossingPreimages_finite
#print axioms swAlphaBody04_actualPartnerCap_clean_guidingArc_to_wall
#print axioms swAlphaBody04_compressed_source_real_wall_patches

end Poincare4DModern.Core
