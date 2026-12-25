import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Small parallel copies of the transverse surface hit the strict
retained Whitney sheet, for the actual sizes in the Stage-1 handoff. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter SwarmV5
open scoped Manifold ContDiff Classical
open Poincare4DModern.DiffTop

open private s1_torusChordMap_zero from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A cutoff independent of the donor thickness, the sign of its framing,
and the separator. Every preimage of the chord origin on the indicated
Whitney sheet lies strictly outside each closed excision disk. -/
theorem cdxAstra25_donor_hits_avoid_closed_excision
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    ∃ d > (0 : ℝ), ∀ {α ρ : ℝ} (sgn : Bool) (ha : |α| ≤ 1/16)
      (hr : 0 < ρ) (hr' : ρ ≤ 1/32) (T : SwarmV5.SwarmLiftedParallelTorus Qv k sgn α ρ ha hr hr'),
      |α| ≤ d → ∀ z : ClosedD2, (Qv.Q.S.whitney k).core z = T.torusMap (torusChordMap 0) →
        ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖z.1 - (S1.C k).u j‖ := by
  let W := (Qv.Q.S.whitney k).core
  let A (j : Fin (S1.C k).g) := {z : ClosedD2 | ‖z.1 - (S1.C k).u j‖ ≤ (S1.δ k).1 j}
  let bad := ⋃ j, W '' A j
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed bad := isClosed_iUnion_of_finite fun j =>
    ((isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
      W.continuous).isClosed
  have hq : Qv.Q.q k ∉ bad := by
    intro h
    obtain ⟨j,z,hz,hqz⟩ := mem_iUnion.mp h
    exact (not_lt_of_ge hz) (((S1.δ k).2 j).2.trans_lt ((S1.C k).private_hit_clear z hqz j))
  let f (a : ℝ) : Euc4 := WithLp.toLp 2 ![1+Real.sin a / 64,0,1-Real.sin a / 64,0]
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  have hf0 : f 0 = DiffTop.cliffordParam 1 (0,0) := by
    ext i; fin_cases i <;> simp [f,DiffTop.cliffordParam]
  have hball : f 0 ∈ ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hn : ‖f 0‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]; norm_num [f]
    nlinarith [norm_nonneg (f 0)]
  let C := (Qv.Q.cornerChart k).chart
  have hc : ContinuousAt (C.scaledEmbed ∘ f) 0 :=
    ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hball) Metric.ball_subset_closedBall)).comp hf.continuousAt
  have hp : (C.scaledEmbed ∘ f) 0 ∉ bad := by
    obtain ⟨_,_,hp,_⟩ := Qv.Q.body_transverse k
    change (Qv.Q.cornerChart k).chart.scaledEmbed (f 0) ∉ bad
    rw [hf0,← hp]; exact hq
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp (hc (hcl.isOpen_compl.mem_nhds hp))
  refine ⟨e/2, half_pos he, ?_⟩
  intro α ρ sgn ha hr hr' T hα z hz j
  have hmem : α ∈ ball (0 : ℝ) e := mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith)
  have havoid := hsub hmem
  have ht : T.torusMap (torusChordMap 0) = (C.scaledEmbed ∘ f) α := by
    rw [s1_torusChordMap_zero,T.puncture_center_eq]; rfl
  by_contra! hbad
  exact havoid (mem_iUnion.mpr ⟨j,z,hbad,hz.trans ht⟩)

/-- The transverse point survives on the very sheet used by the thinned
Stage-1 base. The same disk parameter works for every allowed normal width. -/
theorem cdxAstra25_retained_transverse_donor_cutoff
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    ∃ d > (0 : ℝ), ∀ α ∈ Set.Ioc (0 : ℝ) d, ∃ z : ClosedD2,
      (∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖z.1 - (S1.C k).u j‖) ∧
      ∀ (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ ≤ 1/32) (ha : |α| ≤ 1/16),
        let T := SwarmV5.swarmLiftParTorus Qv hLift k false ha hr hr'
        (Qv.Q.S.whitney k).core z = T.torusMap (torusChordMap 0) ∧
        T.torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ k ∧
        IsManifoldTransverseAt 4
          (fun q : Euc 2 => T.torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
          (discCoreMap4D (Qv.Q.S.whitney k)) 0 z.1 := by
  obtain ⟨_,a,z,ha,ha',_,_,_,_,_,h⟩ := swarmS1_whitney_hits_parTorus_transverse Qv hLift k
  obtain ⟨b,hb,hcut⟩ := cdxAstra25_donor_hits_avoid_closed_excision S1 k
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro α hα
  have hz := (h α ⟨hα.1,hα.2.trans (min_le_left ..)⟩).2.2.2
  have hab : |α| ≤ b := (abs_of_pos hα.1).trans_le (hα.2.trans (min_le_right ..))
  have ha16 : |α| ≤ 1/16 := by rw [abs_of_pos hα.1]; linarith [hα.2.trans (min_le_left a b)]
  let T := SwarmV5.swarmLiftParTorus Qv hLift k false ha16 (by norm_num : (0:ℝ) < 1/32) le_rfl
  have hg := hcut false ha16 _ _ T hab (z α) (hz _ _ _ ha16).1
  refine ⟨z α,hg,?_⟩
  intro ρ hr hr' haα T'
  obtain ⟨he,htr⟩ := hz ρ hr hr' haα
  let p : StandardHandle := (z α,⟨0,mem_closedBall_self zero_le_one⟩)
  exact ⟨he,⟨handleToEuc4 p,⟨p,fun j => (hg j).le,rfl⟩,(S1.B.swarmF_core_eq S1.ρ k (z α)).trans he⟩,htr⟩

#print axioms cdxAstra25_donor_hits_avoid_closed_excision
#print axioms cdxAstra25_retained_transverse_donor_cutoff
end Poincare4DModern.Core
