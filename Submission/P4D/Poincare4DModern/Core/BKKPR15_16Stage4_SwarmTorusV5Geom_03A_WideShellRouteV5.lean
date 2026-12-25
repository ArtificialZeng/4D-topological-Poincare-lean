import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02D_OutwardCapB4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Geometric Closer — Module 03A: V5 Obstruction-6-Free Wide-Shell Puncture Route Engine
(`BKKPR15_16Stage4_SwarmTorusV5Geom_03A_WideShellRouteV5`)

Native `SwarmV5` port of the Obstruction-6A/6B/6C-free post-`y_min` wide-shell multi-puncture
tubing engine and 4D IFT guide-chart route constructor:
1. **`V5GeomWideShellRoute`**: Obstruction-6-free transverse puncture route targeting
   `SwarmV5.swarmLiftParTorus Qv hLift l_t false α ρ_par` with 2D-core far/torus clearances.
2. **`v5geom_wideShell_prepare_and_build`**: Builds width-parameterized `.punctured`
   `SwarmV5.SwarmOblig2BPushedCapBranchData` branches whose bodies lie inside
   `C' '' punctured ∪ ⋃ j, (R j).wideShellEnv (y_min j)`.
3. **`v5geom_wideShellRoute_of_guideChart_4d`**: 4D IFT constructor converting any smooth regular
   injective 4D guide-strip chart `E` meeting `C` and a fresh `SwarmV5.swarmLiftParTorus`
   transversely into a literal `V5GeomWideShellRoute`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section WideShellV5Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Post-`y_min` compact wide-shell subset of `SwarmV5.close3GuideBox`. -/
def v5geomWideShellBox (L R_cap ε_cap y_min : ℝ) : Set Euc4 :=
  {p ∈ SwarmV5.close3GuideBox L R_cap ε_cap | y_min ≤ ‖(euc4ToEuc2Prod p).1‖}

lemma isCompact_v5geomWideShellBox (L R_cap ε_cap y_min : ℝ) :
    IsCompact (v5geomWideShellBox L R_cap ε_cap y_min) := by
  have hcl : IsClosed (v5geomWideShellBox L R_cap ε_cap y_min) := by
    refine ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
      ((isClosed_Icc.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        euc4SndCLM.continuous)).inter
       (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        euc4SndCLM.continuous).abs continuous_const))).inter
      (isClosed_le continuous_const euc4FstCLM.continuous.norm)
  refine (isCompact_closedBall (0 : Euc4) (|R_cap| + |L| + 2 * |ε_cap| + 2)).of_isClosed_subset hcl fun p hp => ?_
  rw [mem_closedBall_zero_iff]
  have h1 : ‖euc4FstCLM p‖ ≤ R_cap := hp.1.1
  have h2a : -ε_cap ≤ (euc4SndCLM p) 0 := hp.1.2.1.1
  have h2b : (euc4SndCLM p) 0 ≤ L + ε_cap := hp.1.2.1.2
  have h2c : |(euc4SndCLM p) 1| ≤ ε_cap := hp.1.2.2
  have hs0 : |(euc4SndCLM p) 0| ≤ |L| + |ε_cap| := by
    rw [abs_le]; constructor <;> linarith [le_abs_self L, neg_le_abs L, le_abs_self ε_cap, neg_le_abs ε_cap]
  have hsnd : ‖euc4SndCLM p‖ ≤ |L| + 2 * |ε_cap| := by
    have hsq : ‖euc4SndCLM p‖ ^ 2 = |(euc4SndCLM p) 0| ^ 2 + |(euc4SndCLM p) 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h1' : |(euc4SndCLM p) 1| ≤ |ε_cap| := h2c.trans (le_abs_self ε_cap)
    nlinarith [norm_nonneg (euc4SndCLM p), abs_nonneg ((euc4SndCLM p) 0), abs_nonneg ((euc4SndCLM p) 1),
      abs_nonneg L, abs_nonneg ε_cap]
  have hsq4 : ‖p‖ ^ 2 = ‖euc4FstCLM p‖ ^ 2 + ‖euc4SndCLM p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  have h1abs : ‖euc4FstCLM p‖ ≤ |R_cap| := h1.trans (le_abs_self R_cap)
  nlinarith [norm_nonneg p, norm_nonneg (euc4FstCLM p), norm_nonneg (euc4SndCLM p),
    abs_nonneg R_cap, abs_nonneg L, abs_nonneg ε_cap]

lemma v5geomWideShellBox_subset_hollow {L R_cap ε_cap y_min : ℝ} (hy : 0 < y_min) :
    v5geomWideShellBox L R_cap ε_cap y_min ⊆ SwarmV5.close3HollowGuideBox L R_cap ε_cap := fun _ hp =>
  ⟨hp.1, fun h0 => by have h := hp.2; rw [h0, norm_zero] at h; linarith⟩

omit [SecondCountableTopology M] in
lemma v5geom_thinNormal_mem_collar {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ r_c : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) {p : StandardHandle} (hge : r_c ≤ ‖(p.1 : Euc 2)‖) :
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p ∈
      C.disc.framing '' {q : StandardHandle | r_c ≤ ‖(q.1 : Euc 2)‖} := by
  let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
  exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), hge, rfl⟩

omit [SecondCountableTopology M] in
lemma v5geom_thinNormal_mem_collar_open {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ r_c : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) {p : StandardHandle} (hge : r_c ≤ ‖(p.1 : Euc 2)‖)
    (hop : (p.1 : Euc 2) ∈ OpenD2) :
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p ∈
      C.disc.framing '' {q : StandardHandle | r_c ≤ ‖(q.1 : Euc 2)‖ ∧ (q.1 : Euc 2) ∈ OpenD2} := by
  let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
  exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ⟨hge, hop⟩, rfl⟩

omit [SecondCountableTopology M] in
lemma v5geom_thinNormal_framing_eq_of_le {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) {p : StandardHandle} (hle : ‖(p.1 : Euc 2)‖ ≤ r₀) :
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p =
      C.disc.framing (p.1, ⟨ρ' • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
        exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'1⟩) := by
  let q : StandardHandle := (p.1, ⟨ρ' • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
    exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'1⟩)
  rw [← (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p]
  change (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
  rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0 hr1 hle]
  exact C.disc.extMap_eq q

end WideShellV5Helpers

section WideShellRouteV5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **V5 Obstruction-6-Free Transverse Wide-Shell Puncture Route (`V5GeomWideShellRoute`)**. -/
structure V5GeomWideShellRoute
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
  hBox_sub : SwarmV5.close3GuideBox L R_cap ε_cap ⊆ U_E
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
  hBox_disj_far : Disjoint (E '' SwarmV5.close3GuideBox L R_cap ε_cap)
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
        swarmFullThickTorus4D)

namespace V5GeomWideShellRoute

def hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : V5GeomWideShellRoute Qv hLift C) : Set M :=
  R.E '' SwarmV5.close3HollowGuideBox R.L R.R_cap R.ε_cap ∪
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D

def wideShellEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : V5GeomWideShellRoute Qv hLift C) (y_min : ℝ) : Set M :=
  R.E '' v5geomWideShellBox R.L R.R_cap R.ε_cap y_min ∪
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D

lemma wideShellEnv_subset_hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : V5GeomWideShellRoute Qv hLift C) {y_min : ℝ} (hy : 0 < y_min) :
    R.wideShellEnv y_min ⊆ R.hollowEnv :=
  union_subset_union_left _ (Set.image_mono (v5geomWideShellBox_subset_hollow hy))

lemma isCompact_wideShellEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : V5GeomWideShellRoute Qv hLift C) (y_min : ℝ) :
    IsCompact (R.wideShellEnv y_min) := by
  have h1 : IsCompact (R.E '' v5geomWideShellBox R.L R.R_cap R.ε_cap y_min) :=
    (isCompact_v5geomWideShellBox R.L R.R_cap R.ε_cap y_min).image_of_continuousOn
      (R.hE_cd.continuousOn.mono (by exact fun _ hp => R.hBox_sub hp.1))
  let T := SwarmV5.swarmLiftParTorus Qv hLift R.l_t false
    (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
    (by linarith [R.hα, R.hρ])
  have h2 : IsCompact (T.torusMap '' swarmFullThickTorus4D) :=
    SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (T.htor_cd.continuousOn.mono T.htor_dom_full)
  exact h1.union h2

lemma parTorus_image_eq_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : V5GeomWideShellRoute Qv hLift C) (sgn : Bool) :
    let hα16 : |R.α| ≤ 1 / 16 := by rw [abs_of_pos R.hα0]; linarith [R.hα]
    let hρ32 : R.ρ_par ≤ 1 / 32 := by linarith [R.hα, R.hρ]
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t sgn hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D =
    (SwarmV5.swarmLiftParTorus Qv hLift R.l_t false hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D := by
  intro hα16 hρ32
  have hEq : swarmParTorusMap sgn R.α R.ρ_par '' swarmFullThickTorus4D =
      swarmParTorusMap false R.α R.ρ_par '' swarmFullThickTorus4D := by
    have h0 := SwarmV5.swarmParTorusMap_far_image_eq sgn R.α R.ρ_par 0
    have hempty : SwarmV5.close3ChordBall (0 : ℝ) = ∅ := by
      ext z; simp only [SwarmV5.close3ChordBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_lt]
      intro _; exact norm_nonneg _
    simpa [hempty] using h0
  change ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap sgn R.α R.ρ_par) '' swarmFullThickTorus4D =
    ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap false R.α R.ρ_par) '' swarmFullThickTorus4D
  rw [Set.image_comp, Set.image_comp, hEq]

end V5GeomWideShellRoute

set_option maxHeartbeats 800000 in
/-- **V5 Core Wide-Shell Single-Cap Builder (`v5geom_wideShell_prepare_and_build`)**. -/
theorem v5geom_wideShell_prepare_and_build
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hS_cl : IsClosed S_lower) (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (R : Fin g → V5GeomWideShellRoute Qv hLift C)
    (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
    (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
    (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
    {r_col : ℝ} (hrcol0 : 0 < r_col) (hrcol1 : r_col < 1)
    (hC_collar_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    (hC_core_punc_lower : Disjoint
      (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) S_lower)
    (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
    (CA : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (CB : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
    (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
    (hCA_disj_env : ∀ j sgn, Disjoint (SwarmV5.swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCB_disj_env : ∀ j sgn, Disjoint (SwarmV5.swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCA_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
    (hCB_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
    (hC_small : HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
    (hEnv_small : ∀ j, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv) :
    ∃ (sgn : Fin g → Bool) (r_punc y_min : Fin g → ℝ) (ρ_self_max r_self_min : ℝ),
      (∀ j, 0 < r_punc j ∧ r_punc j ≤ (R j).r_start_max ∧ r_punc j < (R j).r_H / 4 ∧ 0 < y_min j) ∧
      0 < ρ_self_max ∧ ρ_self_max ≤ 1 ∧ 0 < r_self_min ∧ r_self_min < 1 ∧
      r_col ≤ r_self_min ∧
      (∀ (ρ' r₀ : ℝ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (_hρ'_le : ρ' ≤ ρ_self_max)
        (hr0_pos : 0 < r₀) (_hr0_ge : r_self_min ≤ r₀) (hr0_lt1 : r₀ < 1),
        let C' := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
        ∃ B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower,
          B.bodyEnv ⊆
            C'.disc.framing '' {p : StandardHandle | ∀ j, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖} ∪
            ⋃ j, (R j).wideShellEnv (y_min j) ∧
          B.openCapsEnv = (⋃ j, SwarmV5.swarmTwoRoundOpenCap (CA j (sgn j))) ∪
            (⋃ j, SwarmV5.swarmTwoRoundOpenCap (CB j (sgn j))) ∧
          HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv)) := by
  classical
  have hFam (j : Fin g) :=
    SwarmV5.exists_close3_glued_parTorus_family Qv hLift (R j).l_t (R j).hα0 (R j).hα (R j).hρ0 (R j).hρ
      (R j).hUE_open (R j).hE_cd (R j).hE_bij (R j).hE_inj
      (R j).hL (R j).hRcap (R j).hεcap (R j).hrH0 (R j).hrH_lt (R j).hrs_max (R j).hρ_max_in
      (R j).hBox_sub (R j).hHs_cd (R j).hHs0 (R j).hHs_bij (R j).hAs_bij (R j).hHs_axis
      (R j).hHs_sub (R j).hHs_eq (R j).hHe_cd (R j).hHe0 (R j).hHe_bij (R j).hAe_bij
      (R j).hHe_axis (R j).hHe_sub (R j).hHe_eq (R j).hBox_disj_far
  choose sgn r_punc ρ_nmax y_min hrp0 hrp_max hrp_rH hρn0 hρn_in hρn_le1 hρn_rH hymin hGlue using hFam
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  have hKbase_inj : Set.InjOn C.disc.core K_base :=
    hCore_inj_off.mono (by
      intro u hu j heq
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu j
      rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j])
  obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hThinInj⟩ :=
    C.exists_thinNormal_injOn_punctured_v5 hKbase_cl hKbase_inj
  have hColEach (j : Fin g) : ∃ r_b : ℝ, 0 < r_b ∧ r_b < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_b ≤ ‖(p.1 : Euc 2)‖})
        ((R j).wideShellEnv (y_min j)) :=
    geom2B_exists_collar_disj_closed C ((R j).isCompact_wideShellEnv (y_min j)).isClosed
      ((hEnv_lower j).symm.mono hb_sub ((R j).wideShellEnv_subset_hollowEnv (hymin j)))
  choose r_bdy hrb0 hrb1 hrb_disj using hColEach
  have hShellEach (j : Fin g) : ∃ ρ_sh : ℝ, 0 < ρ_sh ∧ ρ_sh ≤ 1 ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | (R j).r_H / 2 ≤ ‖(p.1 : Euc 2) - (R j).u_s‖ ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_sh})
        ((R j).E '' v5geomWideShellBox (R j).L (R j).R_cap (R j).ε_cap (y_min j)) := by
    have hKu : IsClosed {u : ClosedD2 | (R j).r_H / 2 ≤ ‖(u : Euc 2) - (R j).u_s‖} :=
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    have hF : IsClosed ((R j).E '' v5geomWideShellBox (R j).L (R j).R_cap (R j).ε_cap (y_min j)) :=
      ((isCompact_v5geomWideShellBox _ _ _ _).image_of_continuousOn
        ((R j).hE_cd.continuousOn.mono fun _ hp => (R j).hBox_sub hp.1)).isClosed
    exact geom2B_exists_thinNormal_disj_closed C hKu hF
      ((R j).hHollowBox_disj_core_far.mono_right (Set.image_mono (v5geomWideShellBox_subset_hollow (hymin j))))
  choose ρ_sh hρsh0 hρsh1 hρsh_disj using hShellEach
  have hTorEach (j : Fin g) : ∃ ρ_t : ℝ, 0 < ρ_t ∧ ρ_t ≤ 1 ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_t})
        ((SwarmV5.swarmLiftParTorus Qv hLift (R j).l_t false
          (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
          (by linarith [(R j).hα, (R j).hρ])).torusMap '' swarmFullThickTorus4D) := by
    let T := SwarmV5.swarmLiftParTorus Qv hLift (R j).l_t false
      (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
      (by linarith [(R j).hα, (R j).hρ])
    have hT_cl : IsClosed (T.torusMap '' swarmFullThickTorus4D) :=
      (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
        (T.htor_cd.continuousOn.mono T.htor_dom_full)).isClosed
    obtain ⟨ρ_t, hρt0, hρt1, hdisj⟩ := geom2B_exists_thinNormal_disj_closed C isClosed_univ hT_cl
      (by simpa [Set.image_univ] using (R j).hTorus_disj_core)
    exact ⟨ρ_t, hρt0, hρt1, hdisj.mono_left (Set.image_mono (by intro p hp; exact ⟨trivial, hp⟩))⟩
  choose ρ_tor hρtor0 hρtor1 hρtor_disj using hTorEach
  let K_inLow : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_col ∧ u ∈ K_base}
  have hKinLow_cl : IsClosed K_inLow :=
    (isClosed_le continuous_subtype_val.norm continuous_const).inter hKbase_cl
  have hKinLow_core : Disjoint (C.disc.core '' K_inLow) S_lower :=
    hC_core_punc_lower.mono_left (Set.image_mono (by
      intro u hu
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hu.1 hrcol1), fun j heq => ?_⟩
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu.2 j
      rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j]))
  obtain ⟨ρ_low, hρlow0, hρlow1, hρlow_disj⟩ :=
    geom2B_exists_thinNormal_disj_closed C hKinLow_cl hS_cl hKinLow_core
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let m_rad : ℝ := Finset.univ.sup' hFin_ne fun j => ‖(R j).u_s‖ + (R j).r_H / 2
  have hm_lt1 : m_rad < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => (R j).hu_s_rH
  let m_bdy : ℝ := Finset.univ.sup' hFin_ne r_bdy
  have hmb_lt1 : m_bdy < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrb1 j
  let r_self_min : ℝ := max (max r_col r_inj) (max m_bdy ((m_rad + 1) / 2))
  have hrmin0 : 0 < r_self_min := lt_of_lt_of_le hrcol0 ((le_max_left _ _).trans (le_max_left _ _))
  have hrmin1 : r_self_min < 1 := max_lt (max_lt hrcol1 hrinj1) (max_lt hmb_lt1 (by linarith))
  have hrcol_le : r_col ≤ r_self_min := (le_max_left _ _).trans (le_max_left _ _)
  let ρ_n_inf : ℝ := Finset.univ.inf' hFin_ne ρ_nmax
  let ρ_sh_inf : ℝ := Finset.univ.inf' hFin_ne ρ_sh
  let ρ_tor_inf : ℝ := Finset.univ.inf' hFin_ne ρ_tor
  let ρ_self_max : ℝ := min (min ρ_inj ρ_low) (min ρ_n_inf (min ρ_sh_inf ρ_tor_inf))
  have hρmax0 : 0 < ρ_self_max := lt_min (lt_min hρinj0 hρlow0)
    (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρn0 j)
      (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρsh0 j)
        ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρtor0 j)))
  have hρmax1 : ρ_self_max ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρinj1
  refine ⟨sgn, r_punc, y_min, ρ_self_max, r_self_min,
    fun j => ⟨hrp0 j, hrp_max j, hrp_rH j, hymin j⟩, hρmax0, hρmax1, hrmin0, hrmin1, hrcol_le, ?_⟩
  intro ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
  have hr_inj_le : r_inj ≤ r₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hr0_ge
  have hr_col_le_r0 : r_col ≤ r₀ := hrcol_le.trans hr0_ge
  have hr_bdy_le : ∀ j, r_bdy j ≤ r₀ := fun j =>
    ((Finset.le_sup' (f := r_bdy) (Finset.mem_univ j)).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans hr0_ge)
  have hu_rH_lt_r0 : ∀ j, ‖(R j).u_s‖ + (R j).r_H / 2 < r₀ := fun j => by
    have hle : ‖(R j).u_s‖ + (R j).r_H / 2 ≤ m_rad :=
      Finset.le_sup' (f := fun j => ‖(R j).u_s‖ + (R j).r_H / 2) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hr0_ge)
  have hu_65_lt_r0 : ∀ j, ‖(R j).u_s‖ + (65 / 64 : ℝ) * r_punc j < r₀ := fun j => by
    linarith [hrp0 j, hrp_rH j, hu_rH_lt_r0 j, (R j).hrH0]
  have hu_in : ∀ j, ‖(R j).u_s‖ + r_punc j < 1 := fun j => by linarith [hu_65_lt_r0 j, hrp0 j]
  have hu_gap : Pairwise fun j₁ j₂ => r_punc j₁ + r_punc j₂ < ‖(R j₁).u_s - (R j₂).u_s‖ :=
    fun j₁ j₂ hne => by linarith [hu_gap_max hne, hrp_max j₁, hrp_max j₂]
  have hρ'_le_inj : ρ' ≤ ρ_inj := hρ'_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ'_le_low : ρ' ≤ ρ_low := hρ'_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ'_le_nmax : ∀ j, ρ' ≤ ρ_nmax j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ j)))
  have hρ'_le_sh : ∀ j, ρ' ≤ ρ_sh j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))
  have hρ'_le_tor : ∀ j, ρ' ≤ ρ_tor j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))
  let C' : SmoothCap4D b := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  let G (j : Fin g) := Classical.choice (hGlue j ρ' hρ'0 (hρ'_le_nmax j))
  have hG_sub_ws (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).wideShellEnv (y_min j) := by
    refine (G j).himage_subset.trans (union_subset subset_union_left ?_)
    refine ((Set.image_mono sdiff_subset).trans ?_).trans subset_union_right
    rw [(R j).parTorus_image_eq_false (sgn j)]
  have hG_sub_hol (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).hollowEnv :=
    (hG_sub_ws j).trans ((R j).wideShellEnv_subset_hollowEnv (hymin j))
  have hC'_sub : Set.range C'.disc.framing ⊆ Set.range C.disc.framing :=
    C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨(R j).u_s + r_punc j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      (G j).torusMap (torusThickMap
        ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.1.1 ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    have hnorm_le : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ r₀ := by
      have h1 : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ ‖(R j).u_s‖ + r_punc j := by
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      linarith [hu_65_lt_r0 j, hrp0 j]
    change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • (p.1.1 : Euc 2), p.1.2.1)) = _
    rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hnorm_le]
    exact (G j).hseam_glue p
  have hbase_inter : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖})) ∩
        ((G j).torusMap '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j}) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp_all, rfl⟩, rfl⟩, ⟨z, hz_dom, hz_eq⟩⟩
      rcases (G j).himage_cases z hz_dom with ⟨hz_cd, hq_lo, hq_hi, pE, hpE_box, hpE_ymin, hz_E⟩ | ⟨w, hw_diff, _, hz_par⟩
      · rcases eq_or_lt_of_le hq_lo with hq_eq | hq_gt
        · obtain ⟨u, v, hu1, hv1, hz_st⟩ := (G j).hbdry_eq_start z hz_dom hz_cd hq_eq.symm
          have hu_le_r0 : ‖(R j).u_s + r_punc j • u‖ ≤ r₀ := by
            have h1 : ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + r_punc j := by
              calc ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + ‖r_punc j • u‖ := norm_add_le _ _
                _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
            linarith [hu_65_lt_r0 j, hrp0 j]
          let qH : StandardHandle :=
            (⟨(R j).u_s + r_punc j • u, mem_closedBall_zero_iff.mpr (hu_le_r0.trans hr0_lt1.le)⟩,
             ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
          refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
          · change ‖(R j).u_s + r_punc j • u - (R j).u_s‖ = r_punc j
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
          · change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • u, v)) = _
            rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hu_le_r0, ← hz_st, hz_eq]
        · exfalso
          by_cases hnear : ‖(p.1 : Euc 2) - (R j).u_s‖ ≤ (R j).r_H / 2
          · have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
              have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
              rw [add_sub_cancel] at htri; linarith [hu_rH_lt_r0 j]
            have hp_ext : C'.disc.extMap (handleToEuc4 p) =
                C.disc.extMap (euc2ProdToEuc4 ((R j).u_s + ((p.1 : Euc 2) - (R j).u_s), ρ' • (p.2 : Euc 2))) := by
              rw [add_sub_cancel]; exact SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0
            have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ' := by
              rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
              exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
            exact (G j).hneck_disj_start_near z hz_dom hz_cd hq_gt hq_hi
              ((p.1 : Euc 2) - (R j).u_s) (ρ' • (p.2 : Euc 2)) (hp_all j) hnear hws (hz_eq.trans hp_ext)
          · push Not at hnear
            by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
            · exact Set.disjoint_left.mp (hrb_disj j)
                (C'.disc.extMap_eq p ▸ v5geom_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 ((hr_bdy_le j).trans hcol))
                (Or.inl ⟨pE, ⟨hpE_box, hpE_ymin⟩, hz_E.symm.trans hz_eq⟩)
            · push Not at hcol
              have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_sh j := by
                rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
                exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le_sh j)
              have hp_eq := (C'.disc.extMap_eq p).trans
                (v5geom_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le)
              exact Set.disjoint_left.mp (hρsh_disj j)
                ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans (hρsh1 j)⟩),
                  ⟨hnear.le, hws_le⟩, hp_eq.symm⟩
                ⟨pE, ⟨hpE_box, hpE_ymin⟩, hz_E.symm.trans hz_eq⟩
      · exfalso
        have hz_in_T : (G j).torusMap z ∈
            (SwarmV5.swarmLiftParTorus Qv hLift (R j).l_t false
              (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
              (by linarith [(R j).hα, (R j).hρ])).torusMap '' swarmFullThickTorus4D := by
          rw [← (R j).parTorus_image_eq_false (sgn j), hz_par]; exact ⟨w, hw_diff.1, rfl⟩
        by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
        · exact Set.disjoint_left.mp (hrb_disj j)
            (C'.disc.extMap_eq p ▸ v5geom_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 ((hr_bdy_le j).trans hcol))
            (Or.inr (hz_eq ▸ hz_in_T))
        · push Not at hcol
          have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_tor j := by
            rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
            exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le_tor j)
          have hp_eq := (C'.disc.extMap_eq p).trans
            (v5geom_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le)
          exact Set.disjoint_left.mp (hρtor_disj j)
            ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans (hρtor1 j)⟩),
              hws_le, hp_eq.symm⟩ (hz_eq ▸ hz_in_T)
    · rintro ⟨_, ⟨p, hp_eq, rfl⟩, rfl⟩
      have hp_eq' : ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j := hp_eq
      refine ⟨?_, ?_⟩
      · refine ⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩
        by_cases hlj : l = j
        · subst hlj; exact hp_eq'.ge
        · have hgap := hu_gap hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - (R l).u_s) ((p.1 : Euc 2) - (R j).u_s)
          rw [show ((p.1 : Euc 2) - (R l).u_s) - ((p.1 : Euc 2) - (R j).u_s) = (R j).u_s - (R l).u_s by abel,
            norm_sub_rev (R j).u_s (R l).u_s] at htri; linarith [hp_eq']
      · let u' : Euc 2 := (r_punc j)⁻¹ • ((p.1 : Euc 2) - (R j).u_s)
        have hu'_norm : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrp0 j).le), hp_eq',
            inv_mul_cancel₀ (hrp0 j).ne']
        obtain ⟨z, hz_dom, -, hz_eq⟩ := (G j).hseam_collar_eq u' (p.2 : Euc 2)
          (by rw [hu'_norm]; norm_num) hu'_norm.le (mem_closedBall_zero_iff.mp p.2.2)
        have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
          have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
          rw [add_sub_cancel] at htri; linarith [hp_eq', hu_65_lt_r0 j, hrp0 j]
        refine ⟨z, hz_dom, ?_⟩
        rw [hz_eq]
        have hu_rec : (R j).u_s + r_punc j • u' = (p.1 : Euc 2) := by
          dsimp only [u']; rw [smul_smul, mul_inv_cancel₀ (hrp0 j).ne', one_smul, add_sub_cancel]
        rw [hu_rec]
        exact (SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0).symm
  have hC'_punc_lower : Disjoint
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖})
      S_lower := by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_open, hp_punc⟩, rfl⟩ hyS
    by_cases hcol : r_col ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hC_collar_lower
        (v5geom_thinNormal_mem_collar_open C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol hp_open) hyS
    · push Not at hcol
      have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_low := by
        rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
        exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'_le_low
      have hp_eq := v5geom_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 (hcol.le.trans hr_col_le_r0)
      exact Set.disjoint_left.mp hρlow_disj
        ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans hρlow1⟩),
          ⟨⟨hcol.le, hp_punc⟩, hws_le⟩, hp_eq.symm⟩ hyS
  have hBodySub_hol :
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖}) ∪
        (⋃ l : Fin g, (G l).torusMap '' modelPuncturedTorus4D) ⊆
      Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv := by
    refine union_subset ?_ ((iUnion_mono hG_sub_hol).trans subset_union_right)
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [C'.disc.extMap_eq p]; exact Or.inl (hC'_sub ⟨p, rfl⟩)
  let bA (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := 8 * (R j).α)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let bB (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := -(8 * (R j).α))
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower :=
    .punctured C' g hg (fun j => (R j).u_s) r_punc hrp0 hu_in hu_gap
      (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 hr_inj_le hρ'_le_inj)
      (fun j => (G j).torusMap) (fun j => (G j).torusOpenDom)
      (fun j => (G j).htor_open) (fun j => (G j).htor_cd) (fun j => (G j).htor_bij)
      (fun j => (G j).htor_dom) (fun j => (G j).htor_inj)
      (fun j₁ j₂ hne => (hEnv_pw hne).mono (hG_sub_hol j₁) (hG_sub_hol j₂))
      (fun j => (hEnv_K j).mono_left (hG_sub_hol j))
      (fun j => (G j).seamParam) hseam_glue' hbase_inter
      (fun j p hp hpv => SwarmV5.r2p_seam_open_of_close3 C hρ'0 hρ'1 hr0_pos hr0_lt1
        (fun l => (R l).u_s) r_punc hrp0 hu_65_lt_r0 hu_gap j (G j).hseam_collar_eq p hp hpv)
      bA bB
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisA p).symm)
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisB p).symm)
      (fun j => CA j (sgn j)) (fun j => CB j (sgn j))
      (fun j => (hCA_disj_env j (sgn j)).mono_right hBodySub_hol)
      (fun j => (hCB_disj_env j (sgn j)).mono_right hBodySub_hol)
      (fun j => hCA_fin j (sgn j)) (fun j => hCB_fin j (sgn j))
      hC'_punc_lower
      (fun j => (hEnv_lower j).mono_left (hG_sub_hol j))
  refine ⟨B, union_subset subset_union_left ((iUnion_mono hG_sub_ws).trans subset_union_right), rfl, ?_⟩
  exact B.small_of_pieces
    ⟨hC_small.mono ((Set.image_subset_range _ _).trans hC'_sub),
     fun j => (hEnv_small j).mono (hG_sub_hol j),
     fun j => hCA_sm j (sgn j), fun j => hCB_sm j (sgn j)⟩

/-- **V5 4D IFT Guide-Chart Route Constructor (`v5geom_wideShellRoute_of_guideChart_4d`)**. -/
theorem v5geom_wideShellRoute_of_guideChart_4d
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
    (hBox_sub : SwarmV5.close3GuideBox L R_cap ε_cap ⊆ U_E)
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
    (hBox_disj_far : ∀ r_far > 0, Disjoint (E '' SwarmV5.close3GuideBox L R_cap ε_cap)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_far)))
    (hHollowBox_disj_core_far : ∀ r_far > 0,
      Disjoint (C.disc.core '' {u : ClosedD2 | r_far ≤ ‖(u : Euc 2) - u_s‖})
        (E '' SwarmV5.close3HollowGuideBox L R_cap ε_cap))
    (hTorus_disj_core : Disjoint (Set.range C.disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmFullThickTorus4D)) :
    ∃ R : V5GeomWideShellRoute Qv hLift C,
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

end WideShellRouteV5

end SwarmV5Geom

end Poincare4DModern.Core


