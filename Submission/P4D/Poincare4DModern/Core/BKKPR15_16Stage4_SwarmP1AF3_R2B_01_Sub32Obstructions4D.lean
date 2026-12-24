import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03A1_WindingAndAngleLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3.2` Formal Obstruction Audit
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_01_Sub32Obstructions4D`)

Formally audits `Poincare4DModern.Core.P1AExtraSub3_2_Round2TubedWhitneyDiscs`
(`SwarmP1AExtra_05C_Sub3Reduction4D.lean`) against the unique frozen canonical invariant
`SwarmP1AExtraCanonicalInv2` (`SwarmP1AExtra_05A_CanonicalInv24D.lean`) and proves **two
independent families of unconditional `IsEmpty (Extra05Round2TubedWhitneyFamily ... W)`
obstructions**, together with exact documentation of the `0 ↔ 3` coordinate swap in `05C`:

1. **Obstruction 11A (Triple-Point & Self-Double-Point Obstructions — 4 unconditional `IsEmpty` theorems)**:
   `SwarmP1AExtraCanonicalRound1Witness` (`05A`) constrains each pair `(k, t)` individually and
   never forbids:
   - a triple point `(extra05_topCap S2_r1 t₁).disc.core u₁ = (extra05_topCap S2_r1 t₂).disc.core u₂ = (W.M_B k).disc.core v` (`t₁ ≠ t₂`),
   - a triple point `(extra05_topCap S2_r1 t).disc.core u = (W.M_B k₁).disc.core v₁ = (W.M_B k₂).disc.core v₂` (`k₁ ≠ k₂`),
   - a self-double-point of `W.M_B k` meeting `extra05_topCap S2_r1 t`, or
   - a self-double-point of `extra05_topCap S2_r1 t` meeting `W.M_B k`.
   Yet `Extra05Round2TubedWhitneyFamilyGen` (`05C`) demands `hCoverHits` + `hΦ_pos/hΦ_neg` +
   `hΦ_inj` + `hCol_bdry_pw` on the **unperturbed** caps `extra05_topCap S2_r1` and `W.M_B`.
   Any single such point immediately forces `IsEmpty (Extra05Round2TubedWhitneyFamily ...)`.

2. **Obstruction 11B (`144×` Stage-2 Body Scale-Gap / Phase-Winding Obstruction)**:
   - `W.hBody_small` (`05A`:417) bounds `(S2_r1.GA/GB l j).bodyCarrier` only by
     `SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill)`, which equals
     **`144 * extra05_r2WhitRadius η_fill`** (proved algebraically in `swarmP1AF3R2B_branchSub_eq_144_r2Whit`!).
   - `W.Z_fill_r2` (`05A`:437) avoids only `extra05_bodyAndNeckSlabObs Qv` (not `S2_r1.bodyCarrier`).
   - Meanwhile `Extra05Round2TubedWhitneyFamilyGen` (`05C`:181, 188) demands that every Round-2
     Whitney disc `(disc i).wCore '' parabLens2D` simultaneously avoids ALL `S2_r1.bodyCarrier`s
     AND satisfies `HasControlDiameter r (extra05_r2WhitRadius η_fill)`.
   - `swarmP1AF3R2B_obs11B_isEmpty_of_s2Body_linking_phase` proves unconditionally (via
     `SwarmV5Close.v5c_exists_rect_angle_lift` + `v5c_angle_lift_diff_const`) that whenever a
     continuous complex map `L : M → ℂ` vanishes only inside
     `(⋃ l j, (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier) ∪ {y | extra05_r2WhitRadius η_fill (r p₀) ≤ dist (r p₀) (r y)}`
     and assigns mismatched continuous phase increments `phase_A p_+ - phase_A p_- ≠ phase_B p_+ - phase_B p_-`
     on a hit `(u₀, v₀)` and every possible partner hit `(u₁, v₁)` of `topCap t ∩ W.M_B k`,
     `IsEmpty (Extra05Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1 W)`!

3. **Coordinate-Swap Note (Bug 11C in `05C`:155, 158)**:
   `Extra05Round2TubedWhitneyFamilyGen.hΦ_sheetF` writes `![p 1, p 0, p 0 ^ 2 - 1, 0]` (coord 0 = `p 1`,
   coord 3 = `0`), whereas `parabSheetF p = ![0, p 0, p 0 ^ 2 - 1, p 1]` (coord 0 = `0`, coord 3 = `p 1`),
   and similarly `hΦ_sheetG` swaps coordinates `0 ↔ 3` relative to `parabSheetG`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ScaleRatioAudit

/-- Exact algebraic `144×` scale gap between `W.hBody_small`'s radius
`SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill)` (`05A`:418) and
`Extra05Round2TubedWhitneyFamily`'s required disc radius `extra05_r2WhitRadius η_fill` (`05C`:188). -/
theorem swarmP1AF3R2B_branchSub_eq_144_r2Whit (η_fill : ControlRadius) (t : HalfLine) :
    SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t =
      144 * extra05_r2WhitRadius η_fill t := by
  have h1lip_branch : ∀ x y : HalfLine,
      |SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) x -
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) y| ≤
        dist x y := by
    unfold SwarmV5.swarmTwoRoundBranchSubRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have h1lip_top : ∀ x y : HalfLine,
      |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y := by
    unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hr2 : extra05_r2WhitRadius η_fill t = extra05_topCapRadius η_fill t / 12 := by
    unfold extra05_r2WhitRadius
    rw [chainControlRadius_eq_div_of_one_lipschitz _ h1lip_top]
    norm_num
  have htop : extra05_topCapRadius η_fill t =
      SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t / 12 := by
    unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    rw [chainControlRadius_eq_div_of_one_lipschitz _ h1lip_branch]
    norm_num
  rw [hr2, htop]
  ring

end ScaleRatioAudit

section Obstruction11A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_posPole_mem_parabLensBdry4D :
    (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) ∈ parabLensBdry4D := by
  refine ⟨rfl, rfl, by simp, Or.inl ?_⟩
  norm_num

private lemma r2b_negPole_mem_parabLensBdry4D :
    (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0] : Euc4) ∈ parabLensBdry4D := by
  refine ⟨rfl, rfl, by simp, Or.inl ?_⟩
  norm_num

private lemma r2b_posPole_ne_negPole :
    (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) ≠ WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0] := by
  intro h
  have h1 := congrArg (fun z : Euc4 => z 1) h
  norm_num at h1

private lemma r2b_hit_mem_collar_of_idx
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1}
    (F : Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W)
    {k : Qv.Q.S.κ} {t : Extra05TopCapIdx S2_r1} {u v : ClosedD2} {i : F.Idx}
    (_ht : F.topIdx i = t) (hk : F.capBIdx i = k)
    (huv : (u = F.uPos i ∧ v = F.vPos i) ∨ (u = F.uNeg i ∧ v = F.vNeg i)) :
    (W.M_B k).disc.core v ∈ F.Φ_col i '' Metric.thickening (F.ρ_c i) parabLensBdry4D := by
  rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0],
      Metric.self_subset_thickening (F.hρc0 i) _ r2b_posPole_mem_parabLensBdry4D, ?_⟩
    rw [F.hΦ_pos i, hk]
  · refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0],
      Metric.self_subset_thickening (F.hρc0 i) _ r2b_negPole_mem_parabLensBdry4D, ?_⟩
    rw [F.hΦ_neg i, hk]

/-- **Obstruction 11A (Case 1 — Distinct Top Caps Triple Point)**:
If two distinct Stage-2 top caps `t₁ ≠ t₂` intersect `W.M_B k` at the same point `(W.M_B k).disc.core v`
(unrestricted by `05A` `SwarmP1AExtraCanonicalRound1Witness`), then
`Extra05Round2TubedWhitneyFamilyGen` (`05C`) is **PROVABLY EMPTY**. -/
theorem swarmP1AF3R2B_obs11A_isEmpty_of_topCap_triplePoint
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1}
    {k : Qv.Q.S.κ} {t₁ t₂ : Extra05TopCapIdx S2_r1} (hne : t₁ ≠ t₂)
    {u₁ u₂ v : ClosedD2}
    (h1 : (extra05_topCap S2_r1 t₁).disc.core u₁ = (W.M_B k).disc.core v)
    (h2 : (extra05_topCap S2_r1 t₂).disc.core u₂ = (W.M_B k).disc.core v) :
    IsEmpty (Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨i₁, ht₁, hk₁, huv₁⟩ := F.hCoverHits k t₁ u₁ v h1
  obtain ⟨i₂, ht₂, hk₂, huv₂⟩ := F.hCoverHits k t₂ u₂ v h2
  have hi : i₁ ≠ i₂ := fun hEq => hne (ht₁.symm.trans ((congrArg F.topIdx hEq).trans ht₂))
  exact Set.disjoint_left.mp (F.hCol_bdry_pw hi)
    (r2b_hit_mem_collar_of_idx F ht₁ hk₁ huv₁)
    (r2b_hit_mem_collar_of_idx F ht₂ hk₂ huv₂)

/-- **Obstruction 11A (Case 2 — Distinct B-Caps Triple Point)**:
If two distinct B-caps `W.M_B k₁` and `W.M_B k₂` (`k₁ ≠ k₂`) intersect the same Stage-2 top cap
`extra05_topCap S2_r1 t` at the same point `(extra05_topCap S2_r1 t).disc.core u`, then
`Extra05Round2TubedWhitneyFamilyGen` (`05C`) is **PROVABLY EMPTY**. -/
theorem swarmP1AF3R2B_obs11A_isEmpty_of_capB_triplePoint
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1}
    {k₁ k₂ : Qv.Q.S.κ} (hne : k₁ ≠ k₂) {t : Extra05TopCapIdx S2_r1}
    {u v₁ v₂ : ClosedD2}
    (h1 : (extra05_topCap S2_r1 t).disc.core u = (W.M_B k₁).disc.core v₁)
    (h2 : (extra05_topCap S2_r1 t).disc.core u = (W.M_B k₂).disc.core v₂) :
    IsEmpty (Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨i₁, ht₁, hk₁, huv₁⟩ := F.hCoverHits k₁ t u v₁ h1
  obtain ⟨i₂, ht₂, hk₂, huv₂⟩ := F.hCoverHits k₂ t u v₂ h2
  have hi : i₁ ≠ i₂ := fun hEq => hne (hk₁.symm.trans ((congrArg F.capBIdx hEq).trans hk₂))
  have hm₁ := r2b_hit_mem_collar_of_idx F ht₁ hk₁ huv₁
  have hm₂ := r2b_hit_mem_collar_of_idx F ht₂ hk₂ huv₂
  rw [← h1, h2] at hm₁
  exact Set.disjoint_left.mp (F.hCol_bdry_pw hi) hm₁ hm₂

/-- **Obstruction 11A (Case 3 — Self-Double-Point of `W.M_B k` Hitting `topCap t`)**:
If a single B-cap `W.M_B k` has a self-double-point `v₁ ≠ v₂` whose image meets
`(extra05_topCap S2_r1 t).disc.core u`, then `Extra05Round2TubedWhitneyFamilyGen` (`05C`) is
**PROVABLY EMPTY** (contradicting `hCol_bdry_pw` if paired in distinct discs, or `hΦ_inj` if paired
in the same disc!). -/
theorem swarmP1AF3R2B_obs11A_isEmpty_of_capB_selfDP_hit
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1}
    {k : Qv.Q.S.κ} {t : Extra05TopCapIdx S2_r1} {u v₁ v₂ : ClosedD2} (hne : v₁ ≠ v₂)
    (h1 : (extra05_topCap S2_r1 t).disc.core u = (W.M_B k).disc.core v₁)
    (h2 : (extra05_topCap S2_r1 t).disc.core u = (W.M_B k).disc.core v₂) :
    IsEmpty (Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨i₁, ht₁, hk₁, huv₁⟩ := F.hCoverHits k t u v₁ h1
  obtain ⟨i₂, ht₂, hk₂, huv₂⟩ := F.hCoverHits k t u v₂ h2
  by_cases hi : i₁ = i₂
  · subst hi
    have hEq_pt : (W.M_B (F.capBIdx i₁)).disc.core (F.vPos i₁) =
        (W.M_B (F.capBIdx i₁)).disc.core (F.vNeg i₁) := by
      rcases huv₁ with ⟨-, hv₁⟩ | ⟨-, hv₁⟩ <;> rcases huv₂ with ⟨-, hv₂⟩ | ⟨-, hv₂⟩
      · exact False.elim (hne (hv₁.trans hv₂.symm))
      · rw [← hv₁, ← hv₂, hk₁]; exact h1.symm.trans h2
      · rw [← hv₁, ← hv₂, hk₁]; exact h2.symm.trans h1
      · exact False.elim (hne (hv₁.trans hv₂.symm))
    have hΦ_eq : F.Φ_col i₁ (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) =
        F.Φ_col i₁ (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
      rw [F.hΦ_pos i₁, F.hΦ_neg i₁, hEq_pt]
    exact r2b_posPole_ne_negPole
      (F.hΦ_inj i₁
        (Metric.self_subset_thickening (F.hρc0 i₁) _ r2b_posPole_mem_parabLensBdry4D)
        (Metric.self_subset_thickening (F.hρc0 i₁) _ r2b_negPole_mem_parabLensBdry4D)
        hΦ_eq)
  · have hm₁ := r2b_hit_mem_collar_of_idx F ht₁ hk₁ huv₁
    have hm₂ := r2b_hit_mem_collar_of_idx F ht₂ hk₂ huv₂
    rw [← h1, h2] at hm₁
    exact Set.disjoint_left.mp (F.hCol_bdry_pw hi) hm₁ hm₂

/-- **Obstruction 11A (Case 4 — Self-Double-Point of `topCap t` Hitting `W.M_B k`)**:
If a single Stage-2 top cap `extra05_topCap S2_r1 t` has a self-double-point `u₁ ≠ u₂` whose image
meets `(W.M_B k).disc.core v`, then `Extra05Round2TubedWhitneyFamilyGen` (`05C`) is **PROVABLY EMPTY**. -/
theorem swarmP1AF3R2B_obs11A_isEmpty_of_topCap_selfDP_hit
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1}
    {k : Qv.Q.S.κ} {t : Extra05TopCapIdx S2_r1} {u₁ u₂ v : ClosedD2} (hne : u₁ ≠ u₂)
    (h1 : (extra05_topCap S2_r1 t).disc.core u₁ = (W.M_B k).disc.core v)
    (h2 : (extra05_topCap S2_r1 t).disc.core u₂ = (W.M_B k).disc.core v) :
    IsEmpty (Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨i₁, ht₁, hk₁, huv₁⟩ := F.hCoverHits k t u₁ v h1
  obtain ⟨i₂, ht₂, hk₂, huv₂⟩ := F.hCoverHits k t u₂ v h2
  by_cases hi : i₁ = i₂
  · subst hi
    have hEq_pt : (W.M_B (F.capBIdx i₁)).disc.core (F.vPos i₁) =
        (W.M_B (F.capBIdx i₁)).disc.core (F.vNeg i₁) := by
      rcases huv₁ with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;> rcases huv₂ with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
      · exact False.elim (hne (hu₁.trans hu₂.symm))
      · rw [← hv₁, ← hv₂]
      · rw [← hv₁, ← hv₂]
      · exact False.elim (hne (hu₁.trans hu₂.symm))
    have hΦ_eq : F.Φ_col i₁ (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) =
        F.Φ_col i₁ (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
      rw [F.hΦ_pos i₁, F.hΦ_neg i₁, hEq_pt]
    exact r2b_posPole_ne_negPole
      (F.hΦ_inj i₁
        (Metric.self_subset_thickening (F.hρc0 i₁) _ r2b_posPole_mem_parabLensBdry4D)
        (Metric.self_subset_thickening (F.hρc0 i₁) _ r2b_negPole_mem_parabLensBdry4D)
        hΦ_eq)
  · exact Set.disjoint_left.mp (F.hCol_bdry_pw hi)
      (r2b_hit_mem_collar_of_idx F ht₁ hk₁ huv₁)
      (r2b_hit_mem_collar_of_idx F ht₂ hk₂ huv₂)

end Obstruction11A

section Obstruction11B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Explicit continuous map `[-1, 1] × [-1, 1] → parabLens2D` sending `(s, -1)` to the lower
parabola `(s, s^2 - 1)`, `(s, 1)` to the upper parabola `(s, 1 - s^2)`, `(-1, u)` to `(-1, 0)`,
and `(1, u)` to `(1, 0)`. -/
private def r2bLensRect (p : ℝ × ℝ) : Euc 2 :=
  WithLp.toLp 2 ![p.1, p.2 * (1 - p.1 ^ 2)]

private lemma r2bLensRect_continuous : Continuous r2bLensRect := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.mul (continuous_const.sub (continuous_fst.pow 2))

private lemma r2bLensRect_mem {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    r2bLensRect p ∈ parabLens2D := by
  have hs : |p.1| ≤ 1 := abs_le.mpr hp.1
  have hu : |p.2| ≤ 1 := abs_le.mpr hp.2
  have h1s : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [hp.1.1, hp.1.2]
  refine ⟨by simpa [r2bLensRect] using hs, ?_, ?_⟩
  · change p.1 ^ 2 - 1 ≤ p.2 * (1 - p.1 ^ 2)
    nlinarith [hp.2.1, h1s]
  · change p.2 * (1 - p.1 ^ 2) ≤ 1 - p.1 ^ 2
    nlinarith [hp.2.2, h1s]

omit [SecondCountableTopology M] in
private lemma r2b_wCore_continuousOn {η_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r η_W K_fill ρ_c Φ_col) :
    ContinuousOn W.wCore parabLens2D := by
  have hlift : Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact continuous_const)
  refine W.contMDiffOn_Ψ.continuousOn.comp hlift.continuousOn fun q hq => ?_
  exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hq.1, hq.2.1, hq.2.2⟩

/-- **Obstruction 11B (`144×` Stage-2 Body Scale-Gap / Linking Obstruction Against `Sub3.2`)**:
Suppose a hit `p₀ = (extra05_topCap S2_r1 t).disc.core u₀ = (W.M_B k).disc.core v₀` has a
continuous complex map `L : M → ℂ` vanishing ONLY inside
`(⋃ l j, (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier) ∪ {y | η_r2W (r p₀) ≤ dist (r p₀) (r y)}`
(fully compatible with `W.hBody_small` at `144 * η_r2W` and `W.Z_fill_r2` avoiding only
`extra05_bodyAndNeckSlabObs Qv`!) with continuous real phase lifts `phaseA` on `topCap t` and
`phaseB` on `W.M_B k` whose relative winding jump `phaseA p₁ - phaseA p₀ ≠ phaseB p₁ - phaseB p₀`
is nonzero for EVERY other hit `p₁ = (topCap t).disc.core u₁ = (W.M_B k).disc.core v₁` with
`p₁ ≠ p₀`. Then **`IsEmpty (Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W)`**! -/
theorem swarmP1AF3R2B_obs11B_isEmpty_of_s2Body_linking_phase
    {η η_branch η_r1 η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1}
    {k : Qv.Q.S.κ} {t : Extra05TopCapIdx S2_r1} {u₀ v₀ : ClosedD2}
    (hHit₀ : (extra05_topCap S2_r1 t).disc.core u₀ = (W.M_B k).disc.core v₀)
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ y : M, L y = 0 →
      y ∈ (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
            (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier) ∨
          η_r2W (r ((W.M_B k).disc.core v₀)) ≤ dist (r ((W.M_B k).disc.core v₀)) (r y))
    {phaseA phaseB : M → ℝ}
    (hphA_cont : ContinuousOn phaseA (Set.range (extra05_topCap S2_r1 t).disc.core))
    (hphB_cont : ContinuousOn phaseB (Set.range (W.M_B k).disc.core))
    (hphA_exp : ∀ y ∈ Set.range (extra05_topCap S2_r1 t).disc.core,
      L y ≠ 0 ∧ Complex.exp ((phaseA y : ℂ) * Complex.I) = L y / (‖L y‖ : ℂ))
    (hphB_exp : ∀ y ∈ Set.range (W.M_B k).disc.core,
      L y ≠ 0 ∧ Complex.exp ((phaseB y : ℂ) * Complex.I) = L y / (‖L y‖ : ℂ))
    (hWind_ne : ∀ (u₁ v₁ : ClosedD2),
      (extra05_topCap S2_r1 t).disc.core u₁ = (W.M_B k).disc.core v₁ →
      (W.M_B k).disc.core v₁ ≠ (W.M_B k).disc.core v₀ →
      phaseA ((W.M_B k).disc.core v₁) - phaseA ((W.M_B k).disc.core v₀) ≠
        phaseB ((W.M_B k).disc.core v₁) - phaseB ((W.M_B k).disc.core v₀)) :
    IsEmpty (Extra05Round2TubedWhitneyFamilyGen η_r1 η_r2W Qv hLift S1 S2_r1 W) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨i, ht, hk, huv⟩ := F.hCoverHits k t u₀ v₀ hHit₀
  let D : FramedWhitneyDiscOnCollar4D r η_r2W (extra05_bodyAndNeckSlabObs Qv) (F.ρ_c i) (F.Φ_col i) :=
    F.disc i
  let pPos : M := (W.M_B k).disc.core (F.vPos i)
  let pNeg : M := (W.M_B k).disc.core (F.vNeg i)
  have hPos_eq : D.wCore (WithLp.toLp 2 ![(1 : ℝ), 0]) = pPos := by
    have h1 := D.eq_parabSheetF 1 0 (by rw [abs_one]; linarith [D.hrtop_pos])
      (by rw [abs_zero]; linarith [D.hrtop_pos])
    have harg : parabSheetF (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
      ext j; fin_cases j <;> norm_num [parabSheetF]
    change D.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = pPos
    rw [← harg, h1, harg, F.hΦ_pos i, hk]
  have hNeg_eq : D.wCore (WithLp.toLp 2 ![(-1 : ℝ), 0]) = pNeg := by
    have h1 := D.eq_parabSheetF (-1) 0 (by rw [abs_neg, abs_one]; linarith [D.hrtop_pos])
      (by rw [abs_zero]; linarith [D.hrtop_pos])
    have harg : parabSheetF (WithLp.toLp 2 ![(-1 : ℝ), 0]) = WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0] := by
      ext j; fin_cases j <;> norm_num [parabSheetF]
    change D.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) = pNeg
    rw [← harg, h1, harg, F.hΦ_neg i, hk]
  have hp₀_mem_D : (W.M_B k).disc.core v₀ ∈ D.wCore '' parabLens2D := by
    rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ⟨by simp, by norm_num, by norm_num⟩, hPos_eq⟩
    · exact ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], ⟨by simp, by norm_num, by norm_num⟩, hNeg_eq⟩
  have hL_ne_on_D : ∀ q ∈ parabLens2D, L (D.wCore q) ≠ 0 := by
    intro q hq h0
    rcases hL_zero (D.wCore q) h0 with hbody | hfar
    · rcases Set.mem_iUnion₂.mp hbody with ⟨l, j, hmem⟩
      exact Set.disjoint_left.mp (F.hDisj_s2Body i l j) ⟨q, hq, rfl⟩ hmem
    · have hlt := F.hSmall i _ hp₀_mem_D (D.wCore q) ⟨q, hq, rfl⟩
      linarith
  -- Pull `L ∘ D.wCore` back to the rectangle `[-1, 1] × [-1, 1]` and lift its continuous angle!
  let R : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  let G : ℝ × ℝ → ℂ := fun p => L (D.wCore (r2bLensRect p))
  have hG_cont : ContinuousOn G R :=
    (hL_cont.comp_continuousOn (r2b_wCore_continuousOn D)).comp r2bLensRect_continuous.continuousOn
      fun _ hp => r2bLensRect_mem hp
  have hG_ne : ∀ p ∈ R, G p ≠ 0 := fun p hp => hL_ne_on_D _ (r2bLensRect_mem hp)
  obtain ⟨α, hα_cont, hα_exp⟩ :=
    SwarmV5Close.v5c_exists_rect_angle_lift (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (-1 : ℝ) ≤ 1)
      hG_cont hG_ne
  -- Lower edge `u = -1` maps into `Set.range (W.M_B k).disc.core`!
  have hBot_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      D.wCore (r2bLensRect (s, -1)) ∈ Set.range (W.M_B k).disc.core := by
    intro s hs
    have habs : |s| ≤ 1 := abs_le.mpr hs
    have harg : parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) =
        WithLp.toLp 2 ![(0 : ℝ), (r2bLensRect (s, -1)) 0, (r2bLensRect (s, -1)) 1, 0] := by
      ext j; fin_cases j <;> simp [parabSheetF, r2bLensRect]
    have h1 := D.eq_parabSheetF s 0 (by linarith [D.hrtop_pos]) (by rw [abs_zero]; linarith [D.hrtop_pos])
    have hw : D.wCore (r2bLensRect (s, -1)) = F.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), s, s ^ 2 - 1, 0]) := by
      change D.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), (r2bLensRect (s, -1)) 0, (r2bLensRect (s, -1)) 1, 0]) = _
      rw [← harg, h1]
      congr 1
    rw [hw]
    obtain ⟨v, -, hv⟩ := F.hΦ_lowerArc i s habs
    rw [hk] at hv
    exact ⟨v, hv.symm⟩
  -- Upper edge `u = 1` maps into `Set.range (extra05_topCap S2_r1 t).disc.core`!
  have hTop_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      D.wCore (r2bLensRect (s, 1)) ∈ Set.range (extra05_topCap S2_r1 t).disc.core := by
    intro s hs
    have habs : |s| ≤ 1 := abs_le.mpr hs
    have harg : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) =
        WithLp.toLp 2 ![(0 : ℝ), (r2bLensRect (s, 1)) 0, (r2bLensRect (s, 1)) 1, 0] := by
      ext j; fin_cases j <;> simp [parabSheetG, r2bLensRect]
    have h1 := D.eq_parabSheetG 0 s (by linarith [habs, D.hrtop_pos]) (by rw [abs_zero]; linarith [D.hrtop_pos])
    have hw : D.wCore (r2bLensRect (s, 1)) = F.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), s, 1 - s ^ 2, 0]) := by
      change D.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), (r2bLensRect (s, 1)) 0, (r2bLensRect (s, 1)) 1, 0]) = _
      rw [← harg, h1]
      congr 1
    rw [hw]
    obtain ⟨u, -, hu⟩ := F.hΦ_upperArc i s habs
    rw [ht] at hu
    exact ⟨u, hu.symm⟩
  have hIcc_conn : IsConnected (Set.Icc (-1 : ℝ) 1) := isConnected_Icc (by norm_num)
  -- Compare `α (·, -1)` with `phaseB ∘ D.wCore ∘ r2bLensRect (·, -1)` on `[-1, 1]`.
  obtain ⟨kB, hkB⟩ := SwarmV5Close.v5c_angle_lift_diff_const hIcc_conn
    (α₁ := fun s => α (s, -1)) (α₂ := fun s => phaseB (D.wCore (r2bLensRect (s, -1))))
    (hα_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, by norm_num⟩)
    (hphB_cont.comp ((r2b_wCore_continuousOn D).comp
      (r2bLensRect_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun s hs => r2bLensRect_mem ⟨hs, by norm_num⟩) hBot_eq)
    (fun s hs => by
      rw [hα_exp (s, -1) ⟨hs, by norm_num⟩, (hphB_exp _ (hBot_eq s hs)).2])
  -- Compare `α (·, 1)` with `phaseA ∘ D.wCore ∘ r2bLensRect (·, 1)` on `[-1, 1]`.
  obtain ⟨kA, hkA⟩ := SwarmV5Close.v5c_angle_lift_diff_const hIcc_conn
    (α₁ := fun s => α (s, 1)) (α₂ := fun s => phaseA (D.wCore (r2bLensRect (s, 1))))
    (hα_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, by norm_num⟩)
    (hphA_cont.comp ((r2b_wCore_continuousOn D).comp
      (r2bLensRect_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun s hs => r2bLensRect_mem ⟨hs, by norm_num⟩) hTop_eq)
    (fun s hs => by
      rw [hα_exp (s, 1) ⟨hs, by norm_num⟩, (hphA_exp _ (hTop_eq s hs)).2])
  -- Left and right vertical edges are constant (`s = ±1 → 1 - s^2 = 0`), so `α` is constant along them!
  have hRight_const : ∀ u ∈ Set.Icc (-1 : ℝ) 1, r2bLensRect (1, u) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    intro u _; ext j; fin_cases j <;> simp [r2bLensRect]
  have hLeft_const : ∀ u ∈ Set.Icc (-1 : ℝ) 1, r2bLensRect (-1, u) = WithLp.toLp 2 ![(-1 : ℝ), 0] := by
    intro u _; ext j; fin_cases j <;> simp [r2bLensRect]
  obtain ⟨kR, hkR⟩ := SwarmV5Close.v5c_angle_lift_diff_const hIcc_conn
    (α₁ := fun u => α (1, u)) (α₂ := fun _ => α (1, -1))
    (hα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨by norm_num, hu⟩)
    continuousOn_const
    (fun u hu => by
      rw [hα_exp (1, u) ⟨by norm_num, hu⟩, hα_exp (1, -1) ⟨by norm_num, by norm_num⟩]
      dsimp only [G]; rw [hRight_const u hu, hRight_const (-1) (by norm_num)])
  obtain ⟨kL, hkL⟩ := SwarmV5Close.v5c_angle_lift_diff_const hIcc_conn
    (α₁ := fun u => α (-1, u)) (α₂ := fun _ => α (-1, -1))
    (hα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨by norm_num, hu⟩)
    continuousOn_const
    (fun u hu => by
      rw [hα_exp (-1, u) ⟨by norm_num, hu⟩, hα_exp (-1, -1) ⟨by norm_num, by norm_num⟩]
      dsimp only [G]; rw [hLeft_const u hu, hLeft_const (-1) (by norm_num)])
  have hαR_eq : α (1, 1) = α (1, -1) := by
    have h1 := hkR 1 (by norm_num)
    have h2 := hkR (-1) (by norm_num)
    linarith
  have hαL_eq : α (-1, 1) = α (-1, -1) := by
    have h1 := hkL 1 (by norm_num)
    have h2 := hkL (-1) (by norm_num)
    linarith
  have hPhase_eq : phaseA pPos - phaseA pNeg = phaseB pPos - phaseB pNeg := by
    have hB1 := hkB 1 (by norm_num)
    have hB2 := hkB (-1) (by norm_num)
    have hA1 := hkA 1 (by norm_num)
    have hA2 := hkA (-1) (by norm_num)
    rw [hRight_const (-1) (by norm_num), hPos_eq] at hB1
    rw [hLeft_const (-1) (by norm_num), hNeg_eq] at hB2
    rw [hRight_const 1 (by norm_num), hPos_eq] at hA1
    rw [hLeft_const 1 (by norm_num), hNeg_eq] at hA2
    linarith
  have hpPos_ne_pNeg : pPos ≠ pNeg := by
    intro hEq
    have hΦ_eq : F.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) =
        F.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
      rw [F.hΦ_pos i, F.hΦ_neg i, hk]; exact hEq
    exact r2b_posPole_ne_negPole
      (F.hΦ_inj i
        (Metric.self_subset_thickening (F.hρc0 i) _ r2b_posPole_mem_parabLensBdry4D)
        (Metric.self_subset_thickening (F.hρc0 i) _ r2b_negPole_mem_parabLensBdry4D)
        hΦ_eq)
  have hHitPos_kt : (extra05_topCap S2_r1 t).disc.core (F.uPos i) = (W.M_B k).disc.core (F.vPos i) := by
    rw [← ht, ← hk]; exact F.hHitPos i
  have hHitNeg_kt : (extra05_topCap S2_r1 t).disc.core (F.uNeg i) = (W.M_B k).disc.core (F.vNeg i) := by
    rw [← ht, ← hk]; exact F.hHitNeg i
  rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hWind_ne (F.uNeg i) (F.vNeg i) hHitNeg_kt hpPos_ne_pNeg.symm (by linarith)
  · exact hWind_ne (F.uPos i) (F.vPos i) hHitPos_kt hpPos_ne_pNeg hPhase_eq

end Obstruction11B

#print axioms swarmP1AF3R2B_branchSub_eq_144_r2Whit
#print axioms swarmP1AF3R2B_obs11A_isEmpty_of_topCap_triplePoint
#print axioms swarmP1AF3R2B_obs11A_isEmpty_of_capB_triplePoint
#print axioms swarmP1AF3R2B_obs11A_isEmpty_of_capB_selfDP_hit
#print axioms swarmP1AF3R2B_obs11A_isEmpty_of_topCap_selfDP_hit
#print axioms swarmP1AF3R2B_obs11B_isEmpty_of_s2Body_linking_phase

end Poincare4DModern.Core
