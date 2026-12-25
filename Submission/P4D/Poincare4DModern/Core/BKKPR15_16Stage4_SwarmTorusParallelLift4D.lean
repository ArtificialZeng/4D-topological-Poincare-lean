import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmContractionModel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Manifold-Lifted Parallel Punctured Clifford Tori & V4 Contraction Spheres (`SwarmTorusParallelLift4D`)

Bridges the Euclidean model engines (`SwarmTorusParallelCopy4D`, `SwarmContractionModel4D`) into
`M` on `Qv : P1APreparedStage3Output_v4 η_fill P`:

1. **Contraction-neck vs parallel-copy disjointness (`swarmR1_le_swarmR2`,
   `swarmParTorusMap_disjoint_blendNeckShifted`)**: proves algebraically that every point on the
   long-neck contraction core (`swarmBlendNeckShifted η (x.1, 0)` for `x ∈ swarmContractionNeck`)
   satisfies `‖fst‖ ≤ ‖snd‖`, whereas every point of `swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D`
   satisfies `‖snd‖ < ‖fst‖`, making all parallel punctured torus copies 100% disjoint from the
   contraction neck!
2. **Audit bridge (`SwarmCliffordModelLiftEq` & `swarmLiftCliffordModel_satisfies_liftEq`)**:
   explicitly records the 4 definitional equalities of `swarmLiftCliffordModel` that
   `P1APreparedStage3Output_v4` omits (`body.thickening`, `torusPuncture.framing`, `basisA.map`,
   `basisB.map`), and proves `swarmLiftCliffordModel` satisfies them verbatim.
3. **Lifted Parallel Punctured Torus Family (`SwarmLiftedParallelTorus`, `swarmLiftParTorus`)**:
   lifts `swarmParTorusMap sgnV1 α ρ` through `(Qv.Q.cornerChart l).chart.scaledEmbed` into `M` with
   full smoothness, bijective `fderiv`, injectivity on `swarmFullThickTorus4D`, containment in
   `body.thickening ∪ range torusPuncture.framing`, obstacle/collar/foreign-Whitney/own-Whitney
   clearances, pairwise disjointness across same and distinct labels, exact `basisA`/`basisB`
   matching with `SmoothCap4D.swarmParSubCap`, and lifted contraction-neck disjointness.
4. **Unconditional V4 Regular Contraction Spheres (`SwarmV4ContractionSphere`,
   `exists_swarm_contraction_on_v4`)**: instantiates `exists_swarmLiftContraction` directly from
   `Qv.capSmooth k B` + `Qv.capB_matches_model_collar k`, shrinks the normal framing via
   `exists_shrink_sphere_into_open` to avoid `stage3WhitneyObstacle P Qv.Q.S.F'` and ALL outer
   collars `⋃ l, Set.range (Qv.Q.S.outerCollar l).collarMap`, certifies unique transverse hit at
   `Qv.Q.q k` (`swarmContractionHitPole`), foreign-Whitney clearance, and controlled diameter.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Contraction-Neck Radial Inequality & Euclidean Disjointness -/

section ModelDisjointness

/-- On the entire contraction neck `|s| ≤ 1/2`, the first radial profile never exceeds the second:
`swarmR1 s ≤ swarmR2 s`. -/
lemma swarmR1_le_swarmR2 {s : ℝ} (hs : |s| ≤ 1 / 2) : swarmR1 s ≤ swarmR2 s := by
  by_cases h0 : s ^ 2 ≤ 235 / 1000
  · rw [swarmR2_eq_one h0]
    exact (swarmR1_bounds s).2
  · push Not at h0
    rw [swarmR1_eq_63_64 (by linarith)]
    exact (swarmR2_bounds hs).1

/-- Every point of `swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D` lies inside `Metric.ball 0 2`. -/
lemma swarmParTorusMap_mem_ball2 (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    swarmParTorusMap sgnV1 α ρ z ∈ Metric.ball (0 : Euc4) 2 := by
  rcases swarmParTorusMap_mem_stage_union_puncture sgnV1 hα hρ0 hρ hz with hB | hP
  · exact swarmModelStage_thickening_subset_ball2 hB
  · rcases hP with ⟨p, hp⟩
    rw [← hp, ← swarmModelPuncture.extMap_eq]
    exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)

/-- Every point of `swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D` lies inside `Metric.ball 0 4`. -/
lemma swarmParTorusMap_mem_ball4 (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    swarmParTorusMap sgnV1 α ρ z ∈ Metric.ball (0 : Euc4) 4 :=
  Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmParTorusMap_mem_ball2 sgnV1 hα hρ0 hρ hz)

/-- Exact radial norms of the shifted contraction neck core `swarmBlendNeckShifted η (x.1, 0)` on
`x ∈ swarmContractionNeck`. -/
lemma swarmBlendNeckShifted_core_norms (η : ℝ) {x : SphereS2} (hx : x ∈ swarmContractionNeck) :
    ‖euc4FstCLM (swarmBlendNeckShifted η (x.1, 0))‖ = swarmR1 (x.1 2) ∧
    ‖euc4SndCLM (swarmBlendNeckShifted η (x.1, 0))‖ = swarmR2 (x.1 2) := by
  have hx58 : |x.1 2| ≤ 5 / 8 := hx.trans (by norm_num)
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_norm : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
  have hxy_ge : 3 / 4 ≤ ‖swarmXY x.1‖ := by
    rw [hxy_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    apply Real.sqrt_le_sqrt
    have hsq : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    linarith
  have hrpos : 0 < Real.sqrt (1 - x.1 2 ^ 2) := by
    apply Real.sqrt_pos.mpr; rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2), hx]
  have hr1 : 0 < swarmR1 (x.1 2) := by linarith [(swarmR1_bounds (x.1 2)).1]
  have hr2 : 0 < swarmR2 (x.1 2) := by linarith [(swarmR2_bounds hx).1]
  have hpsi : swarmBlendNeckShifted η (x.1, 0) = swarmPsiShift (swarmBlendNeckRaw η (x.1, 0)) := by
    refine swarmBlendNeckShifted_eq_psi_raw η (x.1, 0) hxy_ge ?_ ?_
    · rw [swarmClamp2D_eq_self (by simp)]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_self, add_zero]
      exact hr1
    · rw [swarmClamp2D_eq_self (by simp), hxy_norm]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
        show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
      exact hr2
  have hraw0 : swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
      euc2ProdToEuc4 (swarmR1 (x.1 2) • rotAngle2D (swarmThetaPreLong (x.1 2)) torusBaseE0,
        swarmR2 (x.1 2) • ((Real.sqrt (1 - x.1 2 ^ 2))⁻¹ • swarmXY x.1)) := by
    have h := swarmBlendNeckRaw_on_sphere_neck (η := η) x ⟨0, mem_closedBall_self zero_le_one⟩ hx58
    rw [h]; dsimp only
    simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero, sub_zero, Real.cos_zero, Real.sin_zero,
      sub_self, show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
    congr 1; exact Prod.ext rfl (by rw [smul_smul, div_eq_mul_inv])
  have hθ_norm : ‖rotAngle2D (swarmThetaPreLong (x.1 2)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hφ_norm : ‖(Real.sqrt (1 - x.1 2 ^ 2))⁻¹ • swarmXY x.1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le), hxy_norm, inv_mul_cancel₀ hrpos.ne']
  rw [hpsi]
  have hpn := swarmPsiShift_norms (swarmBlendNeckRaw η (x.1, 0))
  rw [hpn.1, hpn.2]
  change ‖euc4FstCLM (swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1))‖ = _ ∧
    ‖euc4SndCLM (swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1))‖ = _
  rw [hraw0]
  constructor
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr1.le, hθ_norm, mul_one]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr2.le, hφ_norm, mul_one]

/-- **Model Contraction-Neck Disjointness**: EVERY parallel punctured Clifford torus copy
`swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) is 100%
disjoint from the shifted contraction neck core `swarmBlendNeckShifted η (·, 0) '' swarmContractionNeck`! -/
theorem swarmParTorusMap_disjoint_blendNeckShifted (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) (η : ℝ) :
    Disjoint (swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D)
      ((fun x : SphereS2 => swarmBlendNeckShifted η (x.1, 0)) '' swarmContractionNeck) := by
  rw [Set.disjoint_left]
  rintro w ⟨z, hz, rfl⟩ ⟨x, hx, hEq⟩
  have hpar := (swarmParTorusMap_norm_bounds sgnV1 hα0 hα hρ0 hρ hz).2.2.2.1
  have hneck := swarmBlendNeckShifted_core_norms η hx
  have hle := swarmR1_le_swarmR2 hx
  dsimp only at hEq
  rw [hEq] at hneck
  linarith [hpar, hneck.1, hneck.2, hle]

end ModelDisjointness

/-! ## Section 2: `SwarmCliffordModelLiftEq` Bridge for `P1APreparedStage3Output_v4` -/

section LiftBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- The four definitional equalities of `swarmLiftCliffordModel` that identify `Qv.Q.transverseSurface k`
and `Qv.Q.torusPuncture k` with the exact lifted shifted Clifford model inside `(Qv.Q.cornerChart k).chart`.
These are omitted from the abstract `SwarmLiftedCliffordModel` record in `SwarmTorusV4Interface4D.lean`,
yet hold by `rfl` whenever the producer builds `Qv.clifford_model k` via `swarmLiftCliffordModel`. -/
structure SwarmCliffordModelLiftEq (Qv : P1APreparedStage3Output_v4 η_fill P) where
  body_thickening_eq : ∀ k : Qv.Q.S.κ,
    (Qv.Q.transverseSurface k).body.thickening =
      (Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening
  puncture_framing_eq : ∀ k : Qv.Q.S.κ,
    ∀ p : StandardHandle,
      (Qv.Q.torusPuncture k).framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelPuncture.framing p)
  basisA_map_eq : ∀ (k : Qv.Q.S.κ) (p : attachingRegion),
    (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      (Qv.Q.cornerChart k).chart.scaledEmbed
        ((swarmModelStage.toThickened.basisA swarmModelIdx0).map p)
  basisB_map_eq : ∀ (k : Qv.Q.S.κ) (p : attachingRegion),
    (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      (Qv.Q.cornerChart k).chart.scaledEmbed
        ((swarmModelStage.toThickened.basisB swarmModelIdx0).map p)

/-- Whenever `Qv.clifford_model k` is constructed by `swarmLiftCliffordModel`, `SwarmCliffordModelLiftEq Qv`
holds automatically from `Qv`'s existing `clifford_model_*` fields! -/
theorem swarmLiftCliffordModel_satisfies_liftEq
    (Qv : P1APreparedStage3Output_v4 η_fill P)
    (hObsBody : ∀ k, Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hObsPunc : ∀ k, Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hEq : ∀ k, Qv.clifford_model k =
      swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (hObsBody k) (hObsPunc k)) :
    SwarmCliffordModelLiftEq Qv where
  body_thickening_eq k := by
    rw [← Qv.clifford_model_thickening_eq k, hEq k]; rfl
  puncture_framing_eq k p := by
    have h1 := congrFun (congrArg DFunLike.coe (Qv.clifford_model_puncture_eq k)) p
    rw [← h1, hEq k]; rfl
  basisA_map_eq k p := by
    rw [← Qv.clifford_model_basisA_map k p, hEq k]; rfl
  basisB_map_eq k p := by
    rw [← Qv.clifford_model_basisB_map k p, hEq k]; rfl

/-- Obstacle disjointness for `swarmModelStage` and `swarmModelPuncture` lifted into `M` via `hLift`. -/
lemma SwarmCliffordModelLiftEq.obs_body_disjoint
    {Qv : P1APreparedStage3Output_v4 η_fill P} (hLift : SwarmCliffordModelLiftEq Qv) (k : Qv.Q.S.κ) :
    Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening)
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
  rw [← hLift.body_thickening_eq k]
  exact (Qv.Q.transverseSurface k).body.disjoint_K

lemma SwarmCliffordModelLiftEq.obs_puncture_disjoint
    {Qv : P1APreparedStage3Output_v4 η_fill P} (hLift : SwarmCliffordModelLiftEq Qv) (k : Qv.Q.S.κ) :
    Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
  have hrange : (Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing =
      Set.range (Qv.Q.torusPuncture k).framing := by
    ext y; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hLift.puncture_framing_eq k p⟩
    · rintro ⟨p, rfl⟩; exact ⟨swarmModelPuncture.framing p, ⟨p, rfl⟩, (hLift.puncture_framing_eq k p).symm⟩
  rw [hrange]
  exact (Qv.Q.torusPuncture k).disjoint_K

end LiftBridge

/-! ## Section 3: Manifold-Lifted Parallel Punctured Clifford Torus Family -/

section LiftedParallelTorus

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Complete manifold-level parallel punctured Clifford torus bundle lifted from
`SwarmTorusParallelCopy4D` into `(Qv.Q.cornerChart l).chart` on `Qv`. -/
structure SwarmLiftedParallelTorus
    (Qv : P1APreparedStage3Output_v4 η_fill P) (l : Qv.Q.S.κ)
    (sgnV1 : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) where
  torusMap : Euc4 → M
  torusOpenDom : Set Euc4
  torusMap_eq : ∀ z, torusMap z = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ z)
  htor_open : IsOpen torusOpenDom
  htor_dom_full : swarmFullThickTorus4D ⊆ torusOpenDom
  htor_dom : modelPuncturedTorus4D ⊆ torusOpenDom
  htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom
  htor_bij : ∀ z ∈ torusOpenDom,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)
  htor_inj_full : Set.InjOn torusMap swarmFullThickTorus4D
  htor_inj : Set.InjOn torusMap modelPuncturedTorus4D
  subset_body_union_puncture :
    torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing
  disjoint_obstacle :
    Disjoint (torusMap '' swarmFullThickTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F')
  disjoint_collars : ∀ m : Qv.Q.S.κ,
    Disjoint (torusMap '' swarmFullThickTorus4D) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  disjoint_foreign_whitney : ∀ m : Qv.Q.S.κ, m ≠ l →
    Disjoint (torusMap '' swarmFullThickTorus4D) (Set.range (Qv.Q.S.whitney m).core)
  punctured_disjoint_own_whitney :
    Disjoint (torusMap '' modelPuncturedTorus4D) (Set.range (Qv.Q.S.whitney l).core)
  puncture_center_eq :
    torusMap (torusThickMap torusBaseE0 torusBaseE0 0) =
      (Qv.Q.cornerChart l).chart.scaledEmbed
        (WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0])
  basisA_eq : ∀ p : attachingRegion,
    torusMap (torusBasisAMap p) =
      ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgnV1 (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
        hρ0 hρ).disc.framing p.1
  basisB_eq : ∀ p : attachingRegion,
    torusMap (torusBasisBMap p) =
      ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgnV1 (show |-(8 * α)| ≤ 1 / 2 by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
        hρ0 hρ).disc.framing p.1
  small :
    HasControlDiameter r (stage4PieceRadius_A3 η_fill) (torusMap '' swarmFullThickTorus4D)

/-- Auxiliary containment lemma for `swarmLiftParTorus`: the lifted parallel punctured Clifford torus
lies inside `(Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing`. -/
private lemma swarmLiftParTorus_subset_body_union_puncture
    (Qv : P1APreparedStage3Output_v4 η_fill P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ((Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmParTorusMap sgnV1 α ρ) '' swarmFullThickTorus4D ⊆
      (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
  rintro _ ⟨z, hz, rfl⟩
  rcases swarmParTorusMap_mem_stage_union_puncture sgnV1 hα hρ0 hρ hz with hB | hP
  · left; rw [hLift.body_thickening_eq l]; exact ⟨swarmParTorusMap sgnV1 α ρ z, hB, rfl⟩
  · right; rcases hP with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rw [hLift.puncture_framing_eq l p]; exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed hp

/-- Lifts `swarmParTorusMap sgnV1 α ρ` into `M` on `Qv : P1APreparedStage3Output_v4 η_fill P`,
certifying all regularity, embedding, obstacle, collar, Whitney, basis-cap, and smallness fields! -/
def swarmLiftParTorus
    (Qv : P1APreparedStage3Output_v4 η_fill P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    SwarmLiftedParallelTorus Qv l sgnV1 α ρ hα hρ0 hρ where
  torusMap := (Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmParTorusMap sgnV1 α ρ
  torusOpenDom := swarmParTorusOpenDom ∩ swarmParTorusMap sgnV1 α ρ ⁻¹' Metric.ball (0 : Euc4) 4
  torusMap_eq := fun _ => rfl
  htor_open :=
    (contDiffOn_swarmParTorusMap sgnV1 hα hρ0 hρ).continuousOn.isOpen_inter_preimage
      isOpen_swarmParTorusOpenDom Metric.isOpen_ball
  htor_dom_full := fun z hz =>
    ⟨swarmFullThickTorus4D_subset_openDom hz,
      Set.mem_preimage.mpr (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz)⟩
  htor_dom := modelPuncturedTorus4D_subset_swarmFullThickTorus4D.trans fun z hz =>
    ⟨swarmFullThickTorus4D_subset_openDom hz,
      Set.mem_preimage.mpr (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz)⟩
  htor_cd :=
    (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four).smooth_on.comp
      ((contDiffOn_swarmParTorusMap sgnV1 hα hρ0 hρ).mono inter_subset_left).contMDiffOn
      (fun _ hz => hz.2)
  htor_bij := fun z hz =>
    (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four).comp_regular
      ((contDiffOn_swarmParTorusMap sgnV1 hα hρ0 hρ).contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hz.1))
      hz.2 (swarmParTorusMap_bijective_fderiv sgnV1 hα hρ0 hρ hz.1)
  htor_inj_full := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    have hm1 : swarmParTorusMap sgnV1 α ρ z₁ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz₁)
    have hm2 : swarmParTorusMap sgnV1 α ρ z₂ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz₂)
    exact swarmParTorusMap_injOn_full sgnV1 hα hρ0 hρ hz₁ hz₂ (hInj4 hm1 hm2 hEq)
  htor_inj := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    have hz₁' := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₁
    have hz₂' := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₂
    have hm1 : swarmParTorusMap sgnV1 α ρ z₁ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz₁')
    have hm2 : swarmParTorusMap sgnV1 α ρ z₂ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz₂')
    exact swarmParTorusMap_injOn_full sgnV1 hα hρ0 hρ hz₁' hz₂' (hInj4 hm1 hm2 hEq)
  subset_body_union_puncture := swarmLiftParTorus_subset_body_union_puncture Qv hLift l sgnV1 hα hρ0 hρ
  disjoint_obstacle :=
    (Disjoint.union_left (Qv.Q.transverseSurface l).body.disjoint_K
      (Qv.Q.torusPuncture l).disjoint_K).mono_left
      (swarmLiftParTorus_subset_body_union_puncture Qv hLift l sgnV1 hα hρ0 hρ)
  disjoint_collars := fun m =>
    (Disjoint.union_left
      ((Qv.Q.transverse_full_collar_clear l m).mono_left (subset_union_left.trans subset_union_left))
      (Qv.torusPuncture_collar_clear l m)).mono_left
      (swarmLiftParTorus_subset_body_union_puncture Qv hLift l sgnV1 hα hρ0 hρ)
  disjoint_foreign_whitney := fun m hml =>
    (Disjoint.union_left
      (Qv.body_foreign_whitney_clear l m hml.symm)
      ((Qv.Q.puncture_avoids_whitney l).mono_right
        (subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) m))).mono_left
      (swarmLiftParTorus_subset_body_union_puncture Qv hLift l sgnV1 hα hρ0 hρ)
  punctured_disjoint_own_whitney := by
    rw [Set.disjoint_left]
    rintro y ⟨z, hz, rfl⟩ hyW
    have hz' := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
    have hyBP := swarmLiftParTorus_subset_body_union_puncture Qv hLift l sgnV1 hα hρ0 hρ ⟨z, hz', rfl⟩
    rcases Qv.body_own_whitney_model l ⟨hyW, hyBP⟩ with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
    have hz4 : swarmParTorusMap sgnV1 α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgnV1 hα hρ0 hρ hz'))
    have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    have hzw : w = swarmParTorusMap sgnV1 α ρ z := hInj4 hw4 hz4 hEq
    exact Set.disjoint_left.mp (swarmParTorusMap_disjoint_whitneyQuarter sgnV1 hα hρ0 hρ)
      ⟨z, hz, hzw.symm⟩ hwQ
  puncture_center_eq := by
    change (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmParTorusMap sgnV1 α ρ (torusThickMap torusBaseE0 torusBaseE0 0)) = _
    rw [swarmParTorusMap_puncture_center sgnV1 hα hρ0 hρ]
  basisA_eq := fun p => by
    change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ (torusBasisAMap p)) = _
    rw [((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
      sgnV1 (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
      hρ0 hρ).disc.agrees_boundary p]
    rw [swarmParTorusMap_basisA sgnV1 hα hρ0 hρ p]
    exact (hLift.basisA_map_eq l _).symm
  basisB_eq := fun p => by
    change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ (torusBasisBMap p)) = _
    rw [((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
      sgnV1 (show |-(8 * α)| ≤ 1 / 2 by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
      hρ0 hρ).disc.agrees_boundary p]
    rw [swarmParTorusMap_basisB sgnV1 hα hρ0 hρ p]
    exact (hLift.basisB_map_eq l _).symm
  small := by
    have hsub_img :
        ((Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmParTorusMap sgnV1 α ρ) '' swarmFullThickTorus4D ⊆
          (Qv.Q.cornerChart l).chart.imgBall := by
      rintro _ ⟨z, hz, rfl⟩
      have hz4 : swarmParTorusMap sgnV1 α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmParTorusMap_mem_ball2 sgnV1 hα hρ0 hρ hz))
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨swarmParTorusMap sgnV1 α ρ z, hz4, rfl⟩
    exact (Qv.Q.cornerChart l).imgBall_small.mono hsub_img

/-- Pairwise disjointness of two lifted parallel punctured Clifford tori on the SAME label `l`
whenever `α₁ + 2 ρ₁ < α₂ - 2 ρ₂`. -/
theorem swarmLiftParTorus_disjoint_same_label
    (Qv : P1APreparedStage3Output_v4 η_fill P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgn₁ sgn₂ : Bool) {α₁ ρ₁ α₂ ρ₂ : ℝ}
    (hα₁0 : 0 < α₁) (hα₁ : α₁ ≤ 1 / 200) (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ α₁ / 8)
    (hα₂0 : 0 < α₂) (hα₂ : α₂ ≤ 1 / 200) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ α₂ / 8)
    (hsep : α₁ + 2 * ρ₁ < α₂ - 2 * ρ₂) :
    let hα₁16 : |α₁| ≤ 1 / 16 := by rw [abs_of_pos hα₁0]; linarith
    let hα₂16 : |α₂| ≤ 1 / 16 := by rw [abs_of_pos hα₂0]; linarith
    let hρ₁32 : ρ₁ ≤ 1 / 32 := by linarith
    let hρ₂32 : ρ₂ ≤ 1 / 32 := by linarith
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn₁ hα₁16 hρ₁0 hρ₁32).torusMap '' swarmFullThickTorus4D)
      ((swarmLiftParTorus Qv hLift l sgn₂ hα₂16 hρ₂0 hρ₂32).torusMap '' swarmFullThickTorus4D) := by
  intro hα₁16 hα₂16 hρ₁32 hρ₂32
  have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn₂ α₂ ρ₂ z₂) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn₁ α₁ ρ₁ z₁) at hEq
  have hm1 : swarmParTorusMap sgn₁ α₁ ρ₁ z₁ ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmParTorusMap_mem_ball2 sgn₁ hα₁16 hρ₁0 hρ₁32 hz₁))
  have hm2 : swarmParTorusMap sgn₂ α₂ ρ₂ z₂ ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmParTorusMap_mem_ball2 sgn₂ hα₂16 hρ₂0 hρ₂32 hz₂))
  have hpeq := hInj4 hm2 hm1 hEq
  exact Set.disjoint_left.mp
    (swarmParTorusMap_disjoint_bands sgn₁ sgn₂ hα₁0 hα₁ hρ₁0 hρ₁ hα₂0 hα₂ hρ₂0 hρ₂ hsep)
    ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hpeq⟩

/-- Pairwise disjointness of two lifted parallel punctured Clifford tori on DISTINCT labels `l₁ ≠ l₂`. -/
theorem swarmLiftParTorus_disjoint_diff_label
    (Qv : P1APreparedStage3Output_v4 η_fill P) (hLift : SwarmCliffordModelLiftEq Qv)
    {l₁ l₂ : Qv.Q.S.κ} (hne : l₁ ≠ l₂)
    (sgn₁ sgn₂ : Bool) {α₁ ρ₁ α₂ ρ₂ : ℝ}
    (hα₁ : |α₁| ≤ 1 / 16) (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32)
    (hα₂ : |α₂| ≤ 1 / 16) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32) :
    Disjoint
      ((swarmLiftParTorus Qv hLift l₁ sgn₁ hα₁ hρ₁0 hρ₁).torusMap '' swarmFullThickTorus4D)
      ((swarmLiftParTorus Qv hLift l₂ sgn₂ hα₂ hρ₂0 hρ₂).torusMap '' swarmFullThickTorus4D) := by
  have hT1 := (swarmLiftParTorus Qv hLift l₁ sgn₁ hα₁ hρ₁0 hρ₁).subset_body_union_puncture
  have hT2 := (swarmLiftParTorus Qv hLift l₂ sgn₂ hα₂ hρ₂0 hρ₂).subset_body_union_puncture
  have hBP : Disjoint
      ((Qv.Q.transverseSurface l₁).body.thickening ∪ Set.range (Qv.Q.torusPuncture l₁).framing)
      ((Qv.Q.transverseSurface l₂).body.thickening ∪ Set.range (Qv.Q.torusPuncture l₂).framing) :=
    Disjoint.union_left
      (Disjoint.union_right (Qv.Q.body_pw hne)
        ((Qv.torusPuncture_foreign_clear l₂ l₁ hne.symm).mono_right subset_union_left).symm)
      (Qv.torusPuncture_foreign_clear l₁ l₂ hne)
  exact hBP.mono hT1 hT2

/-- Lifted parallel punctured Clifford torus is 100% disjoint from the lifted shifted contraction neck
core `(Qv.Q.cornerChart l).chart.scaledEmbed ∘ (fun x => swarmBlendNeckShifted η (x.1, 0))`! -/
theorem swarmLiftParTorus_disjoint_lifted_contraction_neck
    (Qv : P1APreparedStage3Output_v4 η_fill P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) (η : ℝ) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ ≤ 1 / 32 := by linarith
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgnV1 hα16 hρ0 hρ32).torusMap '' swarmFullThickTorus4D)
      ((fun x : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed (swarmBlendNeckShifted η (x.1, 0))) ''
        swarmContractionNeck) := by
  intro hα16 hρ32
  have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hEq⟩
  change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmBlendNeckShifted η (x.1, 0)) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ z) at hEq
  have hm1 : swarmParTorusMap sgnV1 α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmParTorusMap_mem_ball2 sgnV1 hα16 hρ0 hρ32 hz))
  have hm2 : swarmBlendNeckShifted η (x.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
    have hbp := swarmBlendNeckShifted_core_mem_body_or_puncture η hx
    rcases hbp with hB | hP
    · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hB))
    · rcases hP with ⟨p, hp⟩
      rw [← hp, ← swarmModelPuncture.extMap_eq]
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)))
  have hpeq := hInj4 hm2 hm1 hEq
  exact Set.disjoint_left.mp
    (swarmParTorusMap_disjoint_blendNeckShifted sgnV1 hα0 hα hρ0 hρ η)
    ⟨z, hz, rfl⟩ ⟨x, hx, hpeq⟩

end LiftedParallelTorus

/-! ## Section 4: Unconditional V4 Regular Contraction Spheres (`exists_swarm_contraction_on_v4`) -/

section V4Contraction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Complete shrunk regular contraction sphere for index `k : Qv.Q.S.κ` on `Qv : P1APreparedStage3Output_v4`,
avoiding `stage3WhitneyObstacle P Qv.Q.S.F'`, ALL outer collars, and ALL foreign Whitney cores,
and hitting `(Qv.Q.S.whitney k).core` transversely at the unique point `Qv.Q.q k` (`swarmContractionHitPole`). -/
structure SwarmV4ContractionSphere
    (Qv : P1APreparedStage3Output_v4 η_fill P) (k : Qv.Q.S.κ) where
  sphere : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  regular : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (sphere.framing (x, v)) ∘ sphereLocalFramedMap4D sphere x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  hit_eq : sphere.core swarmContractionHitPole = Qv.Q.q k
  unique_whitney_hit : ∀ (l : Qv.Q.S.κ) (x : ClosedD2) (u : SphereS2),
    (Qv.Q.S.whitney l).core x = sphere.core u →
      l = k ∧ (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧ u = swarmContractionHitPole
  hit_transverse : ∃ x : ClosedD2,
    (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney k))
      (fun v : Euc 2 => sphere.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))
      x.1 0
  avoids_collars : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range sphere.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  core_subset :
    Set.range sphere.core ⊆
      (Qv.Q.transverseSurface k).carrier ∪ Set.range (Qv.Q.torusPuncture k).framing
  framing_small :
    HasControlDiameter r (stage4LoopFillRadius_A3 η_fill)
      (Set.range sphere.framing)

/-- **Unconditional V4 Regular Contraction Sphere Constructor**:
Given `Qv : P1APreparedStage3Output_v4 η_fill P` and `hLift : SwarmCliffordModelLiftEq Qv`, constructs
`SwarmV4ContractionSphere Qv k` for every `k : Qv.Q.S.κ` using `exists_swarmLiftContraction` and
`exists_shrink_sphere_into_open`! -/
theorem exists_swarm_contraction_on_v4
    (Qv : P1APreparedStage3Output_v4 η_fill P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ) :
    Nonempty (SwarmV4ContractionSphere Qv k) := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let hKObs : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F' :=
    Set.subset_union_left.trans Set.subset_union_left
  have hObsBody := hLift.obs_body_disjoint k
  have hObsPunc := hLift.obs_puncture_disjoint k
  let L := swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let capB := Qv.capSmooth k jB
  let M_B : CInfFramedDisc (preparedWeakenBoundary
      (L.model.toThickened.basisB ((0 : Fin 1).cast L.genus_one.symm)) hKObs) :=
    { framing := capB.disc.framing
      agrees_boundary := fun p => by
        rw [capB.disc.agrees_boundary p]
        exact hLift.basisB_map_eq k p
      disjoint_K := capB.disc.disjoint_K.mono_right hKObs
      locally_injective := capB.disc.locally_injective
      extMap := capB.disc.extMap
      contMDiff_extMap := capB.disc.contMDiff_extMap
      extMap_eq := capB.disc.extMap_eq }
  have hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
    change capB.disc.framing p = _
    rw [Qv.capSmooth_eq k jB]
    exact Qv.capB_matches_model_collar k p hp
  obtain ⟨SC⟩ := exists_swarmLiftContraction C hR hKObs hObsBody hObsPunc M_B hMB_collar
  have hSC_reg := SC.regular_of_MB_regular capB.bij_fderiv
  -- Prove core containment in `(transverseSurface k).carrier ∪ range (torusPuncture k).framing`
  -- and hence clearance from `stage3WhitneyObstacle` and ALL outer collars!
  have hL_bp_eq : L.model.toThickened.thickening ∪ Set.range L.punctureCap.disc.framing =
      (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing := by
    congr 1
    · exact (hLift.body_thickening_eq k).symm
    · ext y; simp only [Set.mem_range]
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p, hLift.puncture_framing_eq k p⟩
      · rintro ⟨p, rfl⟩
        exact ⟨p, (hLift.puncture_framing_eq k p).symm⟩
  have hcapB_sub_car : Set.range capB.disc.framing ⊆ (Qv.Q.transverseSurface k).carrier := by
    rw [Qv.capSmooth_eq k jB]
    rintro _ ⟨p, rfl⟩
    right
    exact Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, ⟨p, rfl⟩⟩
  have hCore_sub : Set.range SC.sphere.core ⊆
      (Qv.Q.transverseSurface k).carrier ∪ Set.range (Qv.Q.torusPuncture k).framing := by
    rintro _ ⟨u, rfl⟩
    have hcov : u ∈ swarmContractionNeck ∪
        Set.range (swarmContractionCapParam true) ∪ Set.range (swarmContractionCapParam false) := by
      rw [swarmContraction_param_cover]; trivial
    rcases hcov with (hN | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · have hmem := SC.neck_in_body ⟨u, hN, rfl⟩
      rw [hL_bp_eq] at hmem
      exact hmem.imp (fun hB => Or.inl (Or.inl hB)) id
    · left; rw [SC.cap_agrees true x]; exact hcapB_sub_car ⟨(x, swarmContractionOffset true), rfl⟩
    · left; rw [SC.cap_agrees false x]; exact hcapB_sub_car ⟨(x, swarmContractionOffset false), rfl⟩
  have hColUnion_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    have : CompactSpace outerCollarAnnulus := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hcl : IsClosed outerCollarAnnulus :=
        isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
      exact isCompact_iff_compactSpace.mp hcl.isCompact
    exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  let O : Set M := (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ ∩
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)ᶜ
  have hO_open : IsOpen O := Qv.Q.S.isClosed_obstacleW.isOpen_compl.inter hColUnion_cl.isOpen_compl
  have hCore_O : SC.sphere.core '' Set.univ ⊆ O := by
    rintro y ⟨u, -, rfl⟩
    have hy := hCore_sub ⟨u, rfl⟩
    constructor
    · rcases hy with hCar | hPunc
      · exact Set.disjoint_left.mp (Qv.Q.transverseSurface k).disjoint_K hCar
      · exact Set.disjoint_left.mp (Qv.Q.torusPuncture k).disjoint_K hPunc
    · intro hCol
      rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
      rcases hy with hCar | hPunc
      · exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k l) hCar hl
      · exact Set.disjoint_left.mp (Qv.torusPuncture_collar_clear k l) hPunc hl
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨s, hs, hs1, D', hD'_fr, hD'_reg, hD'_O⟩ :=
    exists_shrink_sphere_into_open SC.sphere hSC_reg isCompact_univ hO_open hCore_O
  have hD'_O_all : Set.range D'.framing ⊆ O := by
    rintro _ ⟨⟨q, v⟩, rfl⟩
    exact hD'_O ⟨(q, v), ⟨trivial, trivial⟩, rfl⟩
  let S_final : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F') :=
    { framing := D'.framing
      disjoint_K := Set.disjoint_left.mpr fun y hy => (hD'_O_all hy).1
      locally_injective := D'.locally_injective
      extMap := D'.extMap
      contMDiff_extMap := D'.contMDiff_extMap
      extMap_eq := D'.extMap_eq }
  have hS_core_eq : ∀ u : SphereS2, S_final.core u = SC.sphere.core u := fun u => by
    change D'.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hD'_fr]; simp [smul_zero]; rfl
  obtain ⟨x_hit, hx_hit, hq_eq, htr_cl⟩ := Qv.Q.body_transverse k
  have hHit : S_final.core swarmContractionHitPole = Qv.Q.q k := by
    rw [hS_core_eq, SC.hit_eq, ← hq_eq]
  have hUnique : ∀ (l : Qv.Q.S.κ) (x : ClosedD2) (u : SphereS2),
      (Qv.Q.S.whitney l).core x = S_final.core u →
        l = k ∧ (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧ u = swarmContractionHitPole := by
    intro l x u hEq
    rw [hS_core_eq] at hEq
    have hcov : u ∈ swarmContractionNeck ∪
        Set.range (swarmContractionCapParam true) ∪ Set.range (swarmContractionCapParam false) := by
      rw [swarmContraction_param_cover]; trivial
    rcases hcov with (hN | ⟨y, rfl⟩) | ⟨y, rfl⟩
    · have hmem := SC.neck_in_body ⟨u, hN, rfl⟩
      rw [hL_bp_eq] at hmem
      have hlk : l = k := by
        by_contra hne
        rcases hmem with hB | hP
        · exact Set.disjoint_left.mp (Qv.body_foreign_whitney_clear k l (Ne.symm hne))
            hB (hEq ▸ ⟨x, rfl⟩)
        · exact Set.disjoint_left.mp (Qv.Q.puncture_avoids_whitney k)
            hP (Set.mem_iUnion.mpr ⟨l, hEq ▸ ⟨x, rfl⟩⟩)
      subst hlk
      have hyQ := Qv.body_own_whitney_model l ⟨hEq ▸ ⟨x, rfl⟩, hmem⟩
      have hu_eq : u = swarmContractionHitPole := (SC.neck_inter_whitney u hN).mp hyQ
      refine ⟨rfl, ?_, hu_eq⟩
      rw [hEq, hu_eq, SC.hit_eq, ← hq_eq]
    · exfalso
      rw [SC.cap_agrees true y] at hEq
      have hmem : (Qv.Q.S.whitney l).core x ∈ Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
        rw [← Qv.capSmooth_eq k jB]; exact ⟨(y, swarmContractionOffset true), hEq.symm⟩
      exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k jB)
        hmem (Set.mem_iUnion.mpr ⟨l, ⟨x, rfl⟩⟩)
    · exfalso
      rw [SC.cap_agrees false y] at hEq
      have hmem : (Qv.Q.S.whitney l).core x ∈ Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
        rw [← Qv.capSmooth_eq k jB]; exact ⟨(y, swarmContractionOffset false), hEq.symm⟩
      exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k jB)
        hmem (Set.mem_iUnion.mpr ⟨l, ⟨x, rfl⟩⟩)
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney k))
      (fun v : Euc 2 => S_final.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))
      x_hit.1 0 := by
    have hfun : (fun v : Euc 2 => S_final.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =
        (fun v : Euc 2 => SC.sphere.extMap
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) := by
      funext v
      let qv : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere v)⟩
      calc S_final.extMap (qv.1, 0) = S_final.core qv := S_final.extMap_eq qv ⟨0, mem_closedBall_self zero_le_one⟩
        _ = SC.sphere.core qv := hS_core_eq qv
        _ = SC.sphere.extMap (qv.1, 0) := (SC.sphere.extMap_eq qv ⟨0, mem_closedBall_self zero_le_one⟩).symm
    rw [hfun]
    exact SC.hit_transverse_of_clifford
      ((Qv.Q.S.whitney k).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff |>.contMDiffAt)
      htr_cl
  have hSmall : HasControlDiameter r (stage4LoopFillRadius_A3 η_fill)
      (Set.range S_final.framing) := by
    have hsub_u : Set.range S_final.framing ⊆ (Qv.Q.transverseSurface k).carrier ∪ C.imgBall := by
      rintro _ ⟨⟨q, v⟩, rfl⟩
      have h1 : D'.framing (q, v) ∈ Set.range SC.sphere.framing := by
        rw [hD'_fr]; exact ⟨_, rfl⟩
      rcases SC.framing_subset h1 with ⟨p, -, hp⟩ | ⟨z, ⟨hz2, -⟩, hz⟩
      · left; rw [← hp]; exact hcapB_sub_car ⟨p, rfl⟩
      · right; rw [← hz]
        exact C.scaledEmbed_subset_imgBall hR.le ⟨z,
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2), rfl⟩
    have hq_car : Qv.Q.q k ∈ (Qv.Q.transverseSurface k).carrier := by
      have hq : Qv.Q.q k ∈ (Qv.Q.transverseSurface k).body.coreSurface ∩ Set.range (Qv.Q.S.whitney k).core := by
        rw [Qv.Q.body_hit k]; exact Set.mem_singleton _
      exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset hq.1))
    have hq_img : Qv.Q.q k ∈ C.imgBall := by
      rw [hq_eq]
      have hcp4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [DiffTop.cliffordParam]; norm_num
        nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      exact C.scaledEmbed_subset_imgBall hR.le ⟨_, hcp4, rfl⟩
    have hU : HasControlDiameter r (stage4LoopFillRadius_A3 η_fill)
        ((Qv.Q.transverseSurface k).carrier ∪ C.imgBall) := by
      refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
      refine ⟨fun i => if i.1 = 0 then x else if i.1 = 1 then Qv.Q.q k else y, rfl, rfl, fun i => ?_⟩
      change dist _ _ < stage4PieceRadius_A3 η_fill _
      fin_cases i
      · rcases hx with hxC | hxI
        · exact Qv.Q.transverse_small k x hxC (Qv.Q.q k) hq_car
        · exact (Qv.Q.cornerChart k).imgBall_small x hxI (Qv.Q.q k) hq_img
      · rcases hy with hyC | hyI
        · exact Qv.Q.transverse_small k (Qv.Q.q k) hq_car y hyC
        · exact (Qv.Q.cornerChart k).imgBall_small (Qv.Q.q k) hq_img y hyI
      · simp [(stage4PieceRadius_A3 η_fill).pos]
      · simp [(stage4PieceRadius_A3 η_fill).pos]
      · simp [(stage4PieceRadius_A3 η_fill).pos]
    exact hU.mono hsub_u
  exact ⟨{
    sphere := S_final
    regular := hD'_reg
    hit_eq := hHit
    unique_whitney_hit := hUnique
    hit_transverse := ⟨x_hit, hx_hit, htr⟩
    avoids_collars := fun l => Set.disjoint_left.mpr fun y hy hyL =>
      (hD'_O_all hy).2 (Set.mem_iUnion.mpr ⟨l, hyL⟩)
    core_subset := by
      rintro _ ⟨u, rfl⟩; rw [hS_core_eq]; exact hCore_sub ⟨u, rfl⟩
    framing_small := hSmall }⟩

end V4Contraction

#print axioms swarmR1_le_swarmR2
#print axioms swarmParTorusMap_mem_ball2
#print axioms swarmBlendNeckShifted_core_norms
#print axioms swarmParTorusMap_disjoint_blendNeckShifted
#print axioms swarmLiftCliffordModel_satisfies_liftEq
#print axioms swarmLiftParTorus
#print axioms swarmLiftParTorus_disjoint_same_label
#print axioms swarmLiftParTorus_disjoint_diff_label
#print axioms swarmLiftParTorus_disjoint_lifted_contraction_neck
#print axioms exists_swarm_contraction_on_v4

end Poincare4DModern.Core

