import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Residual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 01A: Obstruction-8-Free V5 Wide-Shell Route & Branch Push-Forward
(`BKKPR15_16Stage4_SwarmTorusV5Close_01A_WideShellEngineV5`)

Ports AGY #57's post-`y_min` wide-shell route primitives directly onto
`P1APreparedStage3Output_v5` + `SwarmCliffordModelLiftEq_v5` + `SwarmV5.SwarmOblig2BPushedCapBranchData`
while simultaneously resolving **Obstruction 8**:
1. **`swarmV5Close_parTorus_punctured_disjoint_whitney`**:
   Uses the exact punctured-torus complement `swarmFullThickTorus4D \ close3ChordBall r_p` from
   `SwarmV5.Close3GluedNeckTorus.himage_subset` (excluding the puncture axis `close3Q = 0` which
   hits `ModelWhitneyQuarter ⊂ (Qv.Q.S.whitney l).core`), proving 100% disjointness from EVERY
   `(Qv.Q.S.whitney m).core`!
2. **`SwarmV5CloseTransversePunctureRoute` & `swarmV5Close_wideShellRoute_of_guideChart_4d`**:
   V5 IFT transverse guide-strip route builder directly wrapping `geom2B_exists_local_pullback_germ`.
3. **`swarmV5Close_pushedBranch_mapDiffeoRel`**:
   Functorial global `SmoothDiffeo4D M` push-forward of ANY `SwarmV5.SwarmOblig2BPushedCapBranchData`
   fixing `Set.range b.map` and top-cap boundaries — enabling outer-normal radial stretching
   (`SwarmV5.exists_swarmTwoRound_tubeRadialStretch4D`) off 4D Stage-1 thickenings!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PuncturedTorusClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Punctured full-thick-torus shell excluding the central chord axis `{z ∈ close3ChordDom | close3Q z = 0}`
(where `θ = torusBaseE0 ∧ φ = torusBaseE0`, i.e., `ModelWhitneyQuarter`). -/
def swarmV5ClosePuncturedFullTorus : Set Euc4 :=
  swarmFullThickTorus4D \ {z : Euc4 | z ∈ SwarmV5.close3ChordDom ∧ SwarmV5.close3Q z = 0}

lemma swarmV5Close_diff_chordBall_subset_punctured {r_p : ℝ} (hrp : 0 < r_p) :
    swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p ⊆ swarmV5ClosePuncturedFullTorus := by
  rintro z ⟨hz, hnot⟩
  refine ⟨hz, fun ⟨hdom, hq0⟩ => hnot ⟨hdom, ?_⟩⟩
  rw [hq0, norm_zero]; exact hrp

lemma swarmV5Close_isCompact_diff_chordBall (r_p : ℝ) :
    IsCompact (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p) :=
  SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.diff
    (SwarmV5.isOpen_close3ChordBall r_p)

/-- Every point `z ∈ swarmV5ClosePuncturedFullTorus` avoids `ModelWhitneyQuarter` under
`swarmParTorusMap sgn α ρ` (resolving Obstruction 8 at the model level!). -/
lemma swarmV5Close_parTorusMap_punctured_disj_whitneyQuarter
    (sgnV1 : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Disjoint (swarmParTorusMap sgnV1 α ρ '' swarmV5ClosePuncturedFullTorus)
      DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, ⟨hzFull, hzNot0⟩, rfl⟩ hW
  rcases hzFull with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  obtain ⟨h1, h2⟩ := (swarmParTorusMap_mem_whitneyQuarter_iff sgnV1 hα hρ0 hρ hθ hφ hv).mp hW
  subst h1 h2
  apply hzNot0
  have hv0 : |v 0| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv).trans_lt (by norm_num)
  have hv1 : |v 1| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans_lt (by norm_num)
  obtain ⟨k1, k2, _, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  have hcd : torusThickMap torusBaseE0 torusBaseE0 v ∈ SwarmV5.close3ChordDom := by
    refine ⟨hdom, ?_, ?_⟩
    · rw [k1]; norm_num [torusBaseE0]
    · rw [k2]; norm_num [torusBaseE0]
  refine ⟨hcd, ?_⟩
  have hsq := SwarmV5.close3Q_norm_sq hcd
  rw [k1, k2] at hsq
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Manifold-level Obstruction-8 clearance: for EVERY label `l`, `sgn`, `α`, `ρ`, the punctured
lifted parallel torus `(swarmLiftParTorus ...).torusMap '' swarmV5ClosePuncturedFullTorus` is
100% disjoint from EVERY Whitney core `(Qv.Q.S.whitney m).core` (`m = l` AND `m ≠ l`)! -/
theorem swarmV5Close_parTorus_punctured_disjoint_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Disjoint
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmV5ClosePuncturedFullTorus)
      (Set.range (Qv.Q.S.whitney m).core) := by
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  by_cases hml : m = l
  · subst hml
    rw [Set.disjoint_left]
    rintro y ⟨z, hzP, rfl⟩ hyW
    have hyBP := T.subset_body_union_puncture ⟨z, hzP.1, rfl⟩
    rcases Qv.body_own_whitney_model m ⟨hyW, hyBP⟩ with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
    have hz4 : swarmParTorusMap sgn α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgn hα hρ0 hρ hzP.1))
    have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
    have hzw : w = swarmParTorusMap sgn α ρ z := hInj4 hw4 hz4 hEq
    exact Set.disjoint_left.mp (swarmV5Close_parTorusMap_punctured_disj_whitneyQuarter sgn hα hρ0 hρ)
      ⟨z, hzP, hzw.symm⟩ hwQ
  · exact (T.disjoint_foreign_whitney m hml).mono_left (Set.image_mono (by exact fun _ h => h.1))

end PuncturedTorusClearance

section WideShellV5Route

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-6 & Obstruction-8-Free V5 Transverse Wide-Shell Puncture Route**:
V5 counterpart of `SwarmGeom2BTransversePunctureRoute` whose `hollowEnv` and `wideShellEnv`
exclude the puncture axis `close3Q = 0` / `close3ChordBall r_p` (matching
`SwarmV5.Close3GluedNeckTorus.himage_subset` verbatim!). -/
structure SwarmV5CloseTransversePunctureRoute
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) where
  l_t : Qv.Q.S.κ
  α : ℝ
  ρ_par : ℝ
  hα0 : 0 < α
  hα : α ≤ 1 / 200
  hρ0 : 0 < ρ_par
  hρ : ρ_par ≤ α / 8
  E : Euc4 → M
  U_E : Set Euc4
  hUE_open : IsOpen U_E
  hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E
  hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)
  hE_inj : Set.InjOn E U_E
  L : ℝ
  R_cap : ℝ
  ε_cap : ℝ
  r_H : ℝ
  r_start_max : ℝ
  ρ_max_in : ℝ
  hL : 0 < L
  hRcap : 0 < R_cap
  hεcap : 0 < ε_cap
  hrH0 : 0 < r_H
  hrH_lt : r_H < 1 / 4
  hrs_max : 0 < r_start_max
  hρ_max_in : 0 < ρ_max_in
  hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E
  u_s : Euc 2
  hu_s_rH : ‖u_s‖ + r_H / 2 < 1
  H_start : Euc4 → Euc4
  H_end : Euc4 → Euc4
  hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)
  hHs0 : H_start 0 = 0
  hHs_bij : Function.Bijective (fderiv ℝ H_start 0)
  hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHs_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H, H_start z ∈ U_E
  hHs_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (H_start (euc2ProdToEuc4 (u, v))) = C.disc.extMap (euc2ProdToEuc4 (u_s + u, v))
  hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)
  hHe0 : H_end 0 = 0
  hHe_bij : Function.Bijective (fderiv ℝ H_end 0)
  hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHe_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H,
    euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end z ∈ U_E
  hHe_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end (euc2ProdToEuc4 (u, v))) =
      (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
        (torusChordMap (euc2ProdToEuc4 (u, tgReflX2D false v)))
  hBox_disj_far : Disjoint (E '' close3GuideBox L R_cap ε_cap)
    ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        (swarmFullThickTorus4D \ SwarmV5.close3ChordBall (r_H / 2)))
  hHollowBox_disj_core_far : Disjoint
    (C.disc.core '' {u : ClosedD2 | r_H / 2 ≤ ‖(u : Euc 2) - u_s‖})
    (E '' SwarmV5.close3HollowGuideBox L R_cap ε_cap)
  hTorus_disj_core : Disjoint
    (Set.range C.disc.core)
    ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmV5ClosePuncturedFullTorus)

namespace SwarmV5CloseTransversePunctureRoute

def hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmV5CloseTransversePunctureRoute Qv hLift C) : Set M :=
  R.E '' SwarmV5.close3HollowGuideBox R.L R.R_cap R.ε_cap ∪
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmV5ClosePuncturedFullTorus

def wideShellEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmV5CloseTransversePunctureRoute Qv hLift C) (y_min r_p : ℝ) : Set M :=
  R.E '' close3WideShellGuideBox R.L R.R_cap R.ε_cap y_min ∪
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p)

lemma wideShellEnv_subset_hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmV5CloseTransversePunctureRoute Qv hLift C)
    {y_min r_p : ℝ} (hy : 0 < y_min) (hrp : 0 < r_p) :
    R.wideShellEnv y_min r_p ⊆ R.hollowEnv := by
  refine union_subset_union (Set.image_mono ?_)
    (Set.image_mono (swarmV5Close_diff_chordBall_subset_punctured hrp))
  intro p hp
  refine ⟨hp.1, ?_⟩
  intro h0; have hle := hp.2; rw [h0, norm_zero] at hle; linarith

lemma isCompact_wideShellEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmV5CloseTransversePunctureRoute Qv hLift C) (y_min r_p : ℝ) :
    IsCompact (R.wideShellEnv y_min r_p) := by
  refine ((isCompact_close3WideShellGuideBox R.L R.R_cap R.ε_cap y_min).image_of_continuousOn
    (R.hE_cd.continuousOn.mono (by exact fun _ hp => R.hBox_sub hp.1))).union ?_
  let T := SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
    (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
    (by linarith [R.hα, R.hρ])
  exact (swarmV5Close_isCompact_diff_chordBall r_p).image_of_continuousOn
    (T.htor_cd.continuousOn.mono (by exact fun z hz => T.htor_dom_full hz.1))

lemma parTorus_diff_image_eq_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmV5CloseTransversePunctureRoute Qv hLift C)
    (sgn : Bool) (r_p : ℝ) :
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t sgn
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p) =
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p) := by
  have hα16 : |R.α| ≤ 1 / 16 := by rw [abs_of_pos R.hα0]; linarith [R.hα]
  have hρ32 : R.ρ_par ≤ 1 / 32 := by linarith [R.hα, R.hρ]
  have hflip (s₁ s₂ : Bool) :
      (SwarmV5.swarmLiftParTorus Qv hLift R.l_t s₁ hα16 R.hρ0 hρ32).torusMap ''
        (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p) ⊆
      (SwarmV5.swarmLiftParTorus Qv hLift R.l_t s₂ hα16 R.hρ0 hρ32).torusMap ''
        (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p) := by
    let T₁ := SwarmV5.swarmLiftParTorus Qv hLift R.l_t s₁ hα16 R.hρ0 hρ32
    let T₂ := SwarmV5.swarmLiftParTorus Qv hLift R.l_t s₂ hα16 R.hρ0 hρ32
    change T₁.torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p) ⊆
      T₂.torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_p)
    rintro _ ⟨z, ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hzNot⟩, rfl⟩
    let v' : Euc 2 := swarmParFlipV1 (s₁ != s₂) v
    have hv' : ‖v'‖ ≤ 1 := by rw [norm_swarmParFlipV1]; exact hv
    refine ⟨torusThickMap θ φ v', ⟨⟨θ, φ, v', hθ, hφ, hv', rfl⟩, ?_⟩, ?_⟩
    · intro hBall
      apply hzNot
      obtain ⟨k1, k2, _, hdom⟩ := torusThickInv_leftInverse_open hθ hφ
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans_lt (by norm_num))
      obtain ⟨m1, m2, _, _⟩ := torusThickInv_leftInverse_open hθ hφ
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv').trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv').trans_lt (by norm_num))
      have hcd : torusThickMap θ φ v ∈ SwarmV5.close3ChordDom := by
        refine ⟨hdom, ?_, ?_⟩
        · rw [k1]; exact m1 ▸ hBall.1.2.1
        · rw [k2]; exact m2 ▸ hBall.1.2.2
      refine ⟨hcd, ?_⟩
      have hqeq : SwarmV5.close3Q (torusThickMap θ φ v) =
          SwarmV5.close3Q (torusThickMap θ φ v') := by
        simp [SwarmV5.close3Q, k1, k2, m1, m2]
      rw [hqeq]; exact hBall.2
    · rw [T₂.torusMap_eq, T₁.torusMap_eq]
      apply congrArg (Qv.Q.cornerChart R.l_t).chart.scaledEmbed
      unfold swarmParTorusMap
      rw [swarmParStrip4D_on_thick _ _ _ hθ hφ hv', swarmParStrip4D_on_thick _ _ _ hθ hφ hv]
      have hf : swarmParFlipV1 s₂ v' = swarmParFlipV1 s₁ v := by
        cases s₁ <;> cases s₂ <;> (ext i; fin_cases i <;> simp [v', swarmParFlipV1])
      rw [hf]
  exact subset_antisymm (hflip sgn false) (hflip false sgn)

end SwarmV5CloseTransversePunctureRoute

/-- **V5 Transverse Guide-Strip Route Constructor (`swarmV5Close_wideShellRoute_of_guideChart_4d`)**:
Directly lifts any smooth regular injective 4D guide-strip chart `E` meeting `C` and a fresh
V5 parallel torus transversely into `SwarmV5CloseTransversePunctureRoute Qv hLift C` via
`geom2B_exists_local_pullback_germ`. -/
theorem swarmV5Close_wideShellRoute_of_guideChart_4d
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C : SmoothCap4D b)
    (l_t : Qv.Q.S.κ) (α ρ_par : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ α / 8)
    (U_E : Set Euc4) (E : Euc4 → M)
    (hUE_open : IsOpen U_E) (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    (hE_inj : Set.InjOn E U_E)
    (L R_cap ε_cap r_start_max ρ_max_in : ℝ)
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap) (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    (hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E)
    (u_s : Euc 2) (hu_s_open : ‖u_s‖ < 1)
    (hHit_start : E 0 = discCoreMap4D C.disc u_s)
    (hTr_start : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => discCoreMap4D C.disc (u_s + u)) 0 0)
    (hHit_end : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
      (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap (torusChordMap 0))
    (hTr_end : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
          (torusChordMap (euc2ProdToEuc4 (u, 0))))
      (WithLp.toLp 2 ![L, 0]) 0)
    (hBox_disj_far : ∀ r_far > 0, Disjoint (E '' close3GuideBox L R_cap ε_cap)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_far)))
    (hHollowBox_disj_core_far : ∀ r_far > 0,
      Disjoint (C.disc.core '' {u : ClosedD2 | r_far ≤ ‖(u : Euc 2) - u_s‖})
        (E '' SwarmV5.close3HollowGuideBox L R_cap ε_cap))
    (hTorus_disj_core : Disjoint (Set.range C.disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmV5ClosePuncturedFullTorus)) :
    ∃ R : SwarmV5CloseTransversePunctureRoute Qv hLift C,
      R.l_t = l_t ∧ R.α = α ∧ R.ρ_par = ρ_par ∧ R.E = E ∧ R.L = L ∧
      R.R_cap = R_cap ∧ R.ε_cap = ε_cap ∧ R.u_s = u_s ∧ R.r_start_max = r_start_max := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ_par ≤ 1 / 32 := by linarith
  let T_par := SwarmV5.swarmLiftParTorus Qv hLift l_t false hα16 hρ0 hρ32
  have h0_mem : euc2ProdToEuc4 (0, (0 : Euc 2)) ∈ U_E := hBox_sub <| by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hRcap.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hεcap.le]
  have hL_mem : euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) ∈ U_E := hBox_sub <| by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hRcap.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hεcap.le]
  let shiftS : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (u_s + (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  let G_start : Euc4 → M := fun w => C.disc.extMap (shiftS w)
  have hshiftS_eq : shiftS = fun w => euc2ProdToEuc4 (u_s, 0) + w := funext fun w => by
    ext i; fin_cases i <;> simp [shiftS, euc2ProdToEuc4, euc4ToEuc2Prod]
  have hshiftS_cd : ContDiff ℝ ∞ shiftS := by rw [hshiftS_eq]; exact contDiff_const.add contDiff_id
  have hGs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_start Set.univ :=
    (C.disc.contMDiff_extMap.comp hshiftS_cd.contMDiff).contMDiffOn
  have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_start 0) ∘ G_start) 0) := by
    let p₀ : StandardHandle := (⟨u_s, mem_closedBall_zero_iff.mpr hu_s_open.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h0 : shiftS 0 = handleToEuc4 p₀ := by rw [hshiftS_eq]; simp [p₀, handleToEuc4]
    have hfd_shift : HasFDerivAt shiftS (ContinuousLinearMap.id ℝ Euc4) 0 := by
      rw [hshiftS_eq]
      exact (hasFDerivAt_const (euc2ProdToEuc4 (u_s, 0)) (0 : Euc4)).add (hasFDerivAt_id (0 : Euc4)) |>.congr_fderiv (zero_add _)
    have hC_diff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (shiftS 0)) ∘ C.disc.extMap) (shiftS 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (shiftS 0) C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hc := fderiv_comp (g := chartAt Euc4 (G_start 0) ∘ C.disc.extMap) (f := shiftS) 0 hC_diff hfd_shift.differentiableAt
    rw [hfd_shift.fderiv, ContinuousLinearMap.comp_id] at hc
    have hGs0 : G_start 0 = C.disc.extMap (handleToEuc4 p₀) := by dsimp only [G_start]; rw [h0]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_start 0) ∘ C.disc.extMap) ∘ shiftS) 0)
    rw [hc, h0, hGs0]; exact C.bij_fderiv p₀
  have hHit_s' : E (euc2ProdToEuc4 (0, (0 : Euc 2))) = G_start 0 := by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
    rw [h00, hHit_start]; dsimp only [G_start, discCoreMap4D]; rw [hshiftS_eq]; simp
  obtain ⟨r_Hs, H_start, hrHs0, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, hHs_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open h0_mem hE_cd (hE_bij _ h0_mem) isOpen_univ trivial hGs_cd hGs_bij hHit_s'
      (by convert hTr_start using 2; dsimp only [G_start, shiftS, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
  let refl4 : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, tgReflX2D false (euc4ToEuc2Prod w).2)
  have hrefl4_inv : ∀ w : Euc4, refl4 (refl4 w) = w := fun w => by
    ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_0 : refl4 0 = 0 := by ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_cd : ContDiff ℝ ∞ refl4 := by
    have htg : ContDiff ℝ ∞ (tgReflX2D false) := by
      have hpi : ContDiff ℝ ∞ (fun v : Euc 2 => fun i : Fin 2 => ![-v 0, v 1] i) := contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).neg
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (htg.comp euc4SndCLM.contDiff))
  have hrefl4_bij : Function.Bijective (fderiv ℝ refl4 0) := by
    have hcomp := fderiv_comp (g := refl4) (f := refl4) 0
      (hrefl4_cd.differentiable (by simp) _) (hrefl4_cd.differentiable (by simp) _)
    rw [show refl4 ∘ refl4 = id from funext hrefl4_inv, fderiv_id, hrefl4_0] at hcomp
    have hinj : Function.Injective (fderiv ℝ refl4 0) := fun v₁ v₂ hv => by
      have h1 : fderiv ℝ refl4 0 (fderiv ℝ refl4 0 v₁) = v₁ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 : fderiv ℝ refl4 0 (fderiv ℝ refl4 0 v₂) = v₂ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let G_end : Euc4 → M := fun w => T_par.torusMap (torusChordMap (refl4 w))
  let U_Ge : Set Euc4 := refl4 ⁻¹' ({z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} ∩ torusChordMap ⁻¹' T_par.torusOpenDom)
  have hchord0_dom : torusChordMap 0 ∈ T_par.torusOpenDom :=
    T_par.htor_dom_full (by
      have h00 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> rfl
      rw [h00]; exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp))
  have hB2_open : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} :=
    isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have h0_B2 : (0 : Euc4) ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} := by
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2
    rw [show (euc4ToEuc2Prod (0 : Euc4)).1 = 0 from by ext i; fin_cases i <;> rfl, norm_zero]; norm_num
  have hUGe_open : IsOpen U_Ge :=
    (contDiffOn_torusChordMap_ball.continuousOn.isOpen_inter_preimage hB2_open T_par.htor_open).preimage
      hrefl4_cd.continuous
  have h0_UGe : (0 : Euc4) ∈ U_Ge :=
    show refl4 0 ∈ ({z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} ∩ torusChordMap ⁻¹' T_par.torusOpenDom) by
      rw [hrefl4_0]; exact ⟨h0_B2, hchord0_dom⟩
  have hGe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_end U_Ge :=
    (T_par.htor_cd.comp (contDiffOn_torusChordMap_ball.mono inter_subset_left).contMDiffOn inter_subset_right).comp
      hrefl4_cd.contMDiff.contMDiffOn (fun _ hw => hw)
  have hGe_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_end 0) ∘ G_end) 0) := by
    have hchord_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 := contDiffOn_torusChordMap_ball.contDiffAt (hB2_open.mem_nhds h0_B2)
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) (torusChordMap 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (torusChordMap 0)
            (T_par.htor_cd.contMDiffAt (T_par.htor_open.mem_nhds hchord0_dom)))).differentiableAt (by simp)
    have hc1 := fderiv_comp (g := chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap)
      (f := torusChordMap) 0 hT_diff (hchord_cd0.differentiableAt (by simp))
    have hc2 := fderiv_comp (g := (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) ∘ torusChordMap)
      (f := refl4) 0 (by rw [hrefl4_0]; exact hT_diff.comp 0 (hchord_cd0.differentiableAt (by simp)))
      (hrefl4_cd.differentiable (by simp) 0)
    rw [hrefl4_0, hc1] at hc2
    have hcb : Function.Bijective (fderiv ℝ torusChordMap 0) := by
      have h00 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> rfl
      rw [h00]; exact torusChordMap_bijective_fderiv (by simp) (by simp) (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (G_end 0) ∘ T_par.torusMap) ∘ torusChordMap) ∘ refl4) 0)
    have hG0 : G_end 0 = T_par.torusMap (torusChordMap 0) := by dsimp only [G_end]; rw [hrefl4_0]
    rw [hG0, hc2, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ((T_par.htor_bij _ hchord0_dom).comp hcb).comp hrefl4_bij
  have hHit_e' : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) = G_end 0 := by
    dsimp only [G_end]; rw [hrefl4_0]; exact hHit_end
  have hTr_e' : IsManifoldTransverseAt 4 (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G_end (euc2ProdToEuc4 (u, 0))) (WithLp.toLp 2 ![L, 0]) 0 := by
    convert hTr_end using 2
    dsimp only [G_end, refl4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htg0 : tgReflX2D false 0 = 0 := by ext i; fin_cases i <;> simp [tgReflX2D]
    rw [htg0]
  obtain ⟨r_He, H_end, hrHe0, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open hL_mem hE_cd (hE_bij _ hL_mem) hUGe_open h0_UGe hGe_cd hGe_bij hHit_e' hTr_e'
  let r_H : ℝ := min (min r_Hs r_He) (min (1 / 8) (1 - ‖u_s‖))
  have hrH0 : 0 < r_H := lt_min (lt_min hrHs0 hrHe0) (lt_min (by norm_num) (by linarith))
  have hrH_lt : r_H < 1 / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hrH_s : r_H ≤ r_Hs := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_e : r_H ≤ r_He := (min_le_left _ _).trans (min_le_right _ _)
  have hus_rH : ‖u_s‖ + r_H / 2 < 1 := by
    have hle : r_H ≤ 1 - ‖u_s‖ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨{
    l_t := l_t, α := α, ρ_par := ρ_par, hα0 := hα0, hα := hα, hρ0 := hρ0, hρ := hρ
    U_E := U_E, E := E, hUE_open := hUE_open, hE_cd := hE_cd, hE_bij := hE_bij, hE_inj := hE_inj
    L := L, R_cap := R_cap, ε_cap := ε_cap, r_H := r_H, r_start_max := r_start_max, ρ_max_in := ρ_max_in
    hL := hL, hRcap := hRcap, hεcap := hεcap, hrH0 := hrH0, hrH_lt := hrH_lt, hrs_max := hrs_max, hρ_max_in := hρ_max_in
    hBox_sub := hBox_sub, u_s := u_s, hu_s_rH := hus_rH
    H_start := H_start, H_end := H_end
    hHs_cd := hHs_cd.mono (Metric.ball_subset_ball hrH_s)
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij
    hHs_axis := fun u hu0 hult => hHs_ax u hu0 (lt_of_lt_of_le hult hrH_s)
    hHs_sub := fun z hz => by
      have h := (hHs_lift z (Metric.ball_subset_ball hrH_s hz)).1
      rwa [show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 from by ext i; fin_cases i <;> rfl, zero_add] at h
    hHs_eq := fun u v huv => by
      have h := (hHs_lift _ (Metric.ball_subset_ball hrH_s huv)).2
      rw [show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 from by ext i; fin_cases i <;> rfl, zero_add] at h
      simpa [G_start, shiftS, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hHe_cd := hHe_cd.mono (Metric.ball_subset_ball hrH_e)
    hHe0 := hHe0, hHe_bij := hHe_bij, hAe_bij := hAe_bij
    hHe_axis := fun u hu0 hult => hHe_ax u hu0 (lt_of_lt_of_le hult hrH_e)
    hHe_sub := fun z hz => (hHe_lift z (Metric.ball_subset_ball hrH_e hz)).1
    hHe_eq := fun u v huv => by
      have h := (hHe_lift _ (Metric.ball_subset_ball hrH_e huv)).2
      simpa [G_end, refl4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hBox_disj_far := hBox_disj_far (r_H / 2) (by linarith)
    hHollowBox_disj_core_far := hHollowBox_disj_core_far (r_H / 2) (by linarith)
    hTorus_disj_core := hTorus_disj_core },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end WideShellV5Route

section FunctorialBranchPushForward

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma v5c_mapDiffeoRel_framing_image
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (Ψ : SmoothDiffeo4D M)
    (hK : Disjoint (Ψ '' Set.range C.disc.framing) K_obs)
    (hfix : ∀ p : attachingRegion, Ψ (b.map p) = b.map p) (S : Set StandardHandle) :
    (C.mapDiffeoRel Ψ hK hfix).disc.framing '' S = Ψ '' (C.disc.framing '' S) := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨C.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩

lemma v5c_mapDiffeoRel_extMap_image
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (Ψ : SmoothDiffeo4D M)
    (hK : Disjoint (Ψ '' Set.range C.disc.framing) K_obs)
    (hfix : ∀ p : attachingRegion, Ψ (b.map p) = b.map p) (S : Set Euc4) :
    (C.mapDiffeoRel Ψ hK hfix).disc.extMap '' S = Ψ '' (C.disc.extMap '' S) := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨C.disc.extMap z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩

/-- **Functorial Global Diffeomorphism Push-Forward of `SwarmV5.SwarmOblig2BPushedCapBranchData`
(`swarmV5Close_pushedBranch_mapDiffeoRel`)**:
Pushes ANY `B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower` forward by `Ψ : SmoothDiffeo4D M`
fixing `Set.range b.map` and top-cap boundaries pointwise, upgrading a 2D-core-avoiding
`Close3GluedNeckTorus` branch via `SwarmV5.exists_swarmTwoRound_tubeRadialStretch4D` into a
4D-thickening-avoiding branch! -/
def swarmV5Close_pushedBranch_mapDiffeoRel
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower S_lower' : Set M}
    (B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower)
    (Ψ : SmoothDiffeo4D M)
    (hΨ_bdy : ∀ p : attachingRegion, Ψ (b.map p) = b.map p)
    (hΨ_K_body : Disjoint (Ψ '' B.bodyEnv) K_obs)
    (hΨ_K_capFull : match B with
      | .embedded C _ _ => Disjoint (Ψ '' Set.range C.disc.framing) K_obs
      | .punctured C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
          Disjoint (Ψ '' Set.range C.disc.framing) K_obs ∧
          (∀ j, Disjoint (Ψ '' Set.range (CA j).disc.framing) K_obs) ∧
          (∀ j, Disjoint (Ψ '' Set.range (CB j).disc.framing) K_obs))
    (hΨ_fix_topBdy : match B with
      | .embedded .. => True
      | .punctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bA bB .. =>
          (∀ j (p : attachingRegion), Ψ ((bA j).map p) = (bA j).map p) ∧
          (∀ j (p : attachingRegion), Ψ ((bB j).map p) = (bB j).map p))
    (hΨ_lower : match B with
      | .embedded C _ _ =>
          Disjoint (Ψ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) S_lower'
      | .punctured C _ _ u δ _ _ _ _ torusMap .. =>
          Disjoint (Ψ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖})) S_lower' ∧
          (∀ j, Disjoint (Ψ '' (torusMap j '' modelPuncturedTorus4D)) S_lower')) :
    SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower' :=
  match B with
  | .embedded C hInj _ =>
      .embedded (C.mapDiffeoRel Ψ hΨ_K_capFull hΨ_bdy)
        (fun p q hpq => hInj (Ψ.injective hpq))
        (by rw [v5c_mapDiffeoRel_framing_image]; exact hΨ_lower)
  | .punctured C g hg u δ hδ0 hu_in hu_disj hC_inj torusMap torusOpenDom
      htor_open htor_cd htor_bij htor_dom htor_inj htor_pw _ seamParam
      hseam_glue hbase_inter hseam_open bA bB hbA_eq hbB_eq CA CB hCA_disj hCB_disj
      hCA_fin hCB_fin _ _ =>
      let C_new := C.mapDiffeoRel Ψ hΨ_K_capFull.1 hΨ_bdy
      .punctured C_new g hg u δ hδ0 hu_in hu_disj
        (fun z₁ hz₁ z₂ hz₂ hEq => hC_inj hz₁ hz₂ (Ψ.injective hEq))
        (fun j => Ψ ∘ torusMap j) torusOpenDom htor_open
        (fun j => Ψ.contMDiff_fwd.comp_contMDiffOn (htor_cd j))
        (fun j x hx => Ψ.bijective_fderiv_comp
          ((htor_cd j).contMDiffAt ((htor_open j).mem_nhds hx)) (htor_bij j x hx))
        htor_dom
        (fun j x₁ hx₁ x₂ hx₂ hEq => htor_inj j hx₁ hx₂ (Ψ.injective hEq))
        (fun j₁ j₂ hne => by
          simpa only [Set.image_comp] using Set.disjoint_image_of_injective Ψ.injective (htor_pw hne))
        (fun j => by
          rw [Set.image_comp]
          exact hΨ_K_body.mono_left (Set.image_mono
            ((Set.subset_iUnion (fun l => torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right)))
        seamParam
        (fun j p => congrArg Ψ (hseam_glue j p))
        (fun j => by
          rw [v5c_mapDiffeoRel_extMap_image, Set.image_comp, v5c_mapDiffeoRel_extMap_image,
            ← Set.image_inter Ψ.injective, hbase_inter j])
        (fun j p hp hpv => by
          obtain ⟨W, hW_open, hWp, hW_sub⟩ := hseam_open j p hp hpv
          refine ⟨Ψ '' W, Ψ.isOpenMap W hW_open, ⟨_, hWp, rfl⟩, ?_⟩
          rintro _ ⟨y, hyW, rfl⟩
          rcases hW_sub hyW with (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          · exact Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, rfl⟩)
          · exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
          · exact Or.inr ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, rfl⟩)
        bA bB
        (fun j p => (hΨ_fix_topBdy.1 j p).symm.trans (congrArg Ψ (hbA_eq j p)))
        (fun j p => (hΨ_fix_topBdy.2 j p).symm.trans (congrArg Ψ (hbB_eq j p)))
        (fun j => (CA j).mapDiffeoRel Ψ (hΨ_K_capFull.2.1 j) (hΨ_fix_topBdy.1 j))
        (fun j => (CB j).mapDiffeoRel Ψ (hΨ_K_capFull.2.2 j) (hΨ_fix_topBdy.2 j))
        (fun j => by
          rw [v5c_mapDiffeoRel_framing_image, v5c_mapDiffeoRel_extMap_image]
          have h2 : Ψ '' (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∪
              (⋃ l : Fin g, (Ψ ∘ torusMap l) '' modelPuncturedTorus4D) =
              Ψ '' (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
                (⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D)) := by
            rw [Set.image_union, Set.image_iUnion]
            congr 1; exact Set.iUnion_congr fun l => Set.image_comp Ψ (torusMap l) _
          rw [h2]; exact Set.disjoint_image_of_injective Ψ.injective (hCA_disj j))
        (fun j => by
          rw [v5c_mapDiffeoRel_framing_image, v5c_mapDiffeoRel_extMap_image]
          have h2 : Ψ '' (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∪
              (⋃ l : Fin g, (Ψ ∘ torusMap l) '' modelPuncturedTorus4D) =
              Ψ '' (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
                (⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D)) := by
            rw [Set.image_union, Set.image_iUnion]
            congr 1; exact Set.iUnion_congr fun l => Set.image_comp Ψ (torusMap l) _
          rw [h2]; exact Set.disjoint_image_of_injective Ψ.injective (hCB_disj j))
        (fun j => by rw [SmoothCap4D.mapDiffeoRel_doublePoints_eq_v5]; exact hCA_fin j)
        (fun j => by rw [SmoothCap4D.mapDiffeoRel_doublePoints_eq_v5]; exact hCB_fin j)
        (by rw [v5c_mapDiffeoRel_framing_image]; exact hΨ_lower.1)
        (fun j => by rw [Set.image_comp]; exact hΨ_lower.2 j)

lemma swarmV5Close_pushedBranch_mapDiffeoRel_bodyEnv
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower S_lower' : Set M}
    (B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower) (Ψ : SmoothDiffeo4D M)
    (h1 h2 h3 h4 h5) :
    (swarmV5Close_pushedBranch_mapDiffeoRel (S_lower' := S_lower') B Ψ h1 h2 h3 h4 h5).bodyEnv =
      Ψ '' B.bodyEnv :=
  match B with
  | .embedded C _ _ => SmoothCap4D.mapDiffeoRel_range_eq_v5 Ψ C h3 h1
  | .punctured C _ _ _ _ _ _ _ _ torusMap .. => by
      simp only [swarmV5Close_pushedBranch_mapDiffeoRel, SwarmV5.SwarmOblig2BPushedCapBranchData.bodyEnv]
      rw [v5c_mapDiffeoRel_framing_image, Set.image_union, Set.image_iUnion]
      congr 1; exact Set.iUnion_congr fun j => Set.image_comp Ψ (torusMap j) _

lemma swarmV5Close_pushedBranch_mapDiffeoRel_openCapsEnv
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower S_lower' : Set M}
    (B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower) (Ψ : SmoothDiffeo4D M)
    (h1 h2 h3 h4 h5) :
    (swarmV5Close_pushedBranch_mapDiffeoRel (S_lower' := S_lower') B Ψ h1 h2 h3 h4 h5).openCapsEnv =
      Ψ '' B.openCapsEnv :=
  match B with
  | .embedded C _ _ => v5c_mapDiffeoRel_framing_image C Ψ h3 h1 handleInterior
  | .punctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. => by
      simp only [swarmV5Close_pushedBranch_mapDiffeoRel, SwarmV5.SwarmOblig2BPushedCapBranchData.openCapsEnv,
        v5c_mapDiffeoRel_framing_image]
      rw [Set.image_union, Set.image_iUnion, Set.image_iUnion]

end FunctorialBranchPushForward

#print axioms swarmV5Close_parTorus_punctured_disjoint_whitney
#print axioms swarmV5Close_wideShellRoute_of_guideChart_4d
#print axioms swarmV5Close_pushedBranch_mapDiffeoRel

end SwarmV5Close

end Poincare4DModern.Core
