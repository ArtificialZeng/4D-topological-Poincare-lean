import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67B_Stage1CentralKinkRoom4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D

/-! Isolated Whitney charts below a newly chosen prepared band threshold. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Increase the protected-band thresholds while keeping the Whitney disks,
transverse capped surfaces and every attaching map. -/
def cdxAstra25_raiseWhitneyBand (Qv : P1APreparedStage3Output_v5 η P)
    (b : Qv.Q.S.κ → ℝ) (hb : ∀ k, Qv.Q.bandStart k ≤ b k ∧ b k < 1/2) :
    P1APreparedStage3Output_v5 η P :=
  { Qv with Q := { Qv.Q with
      bandStart := b
      bandStart_pos := fun k => (Qv.Q.bandStart_pos k).trans_le (hb k).1
      bandStart_lt_half := fun k => (hb k).2
      band_regular_injective := fun k p q hp hq =>
        Qv.Q.band_regular_injective k p q (hp.imp id (hb k).1.trans) (hq.imp id (hb k).1.trans)
      band_own_clear := fun k p hp => Qv.Q.band_own_clear k p ((hb k).1.trans hp)
      band_foreign_clear := fun k l hkl p hp => Qv.Q.band_foreign_clear k l hkl p ((hb k).1.trans hp)
      private_hit_room := fun k => by
        obtain ⟨v,hv,hpos,hlt,hu⟩ := Qv.Q.private_hit_room k
        exact ⟨v,hv,hpos,hlt.trans_le (hb k).1,hu⟩ } }

/-- Closed protected set for a change to the Whitney disk at one label.
The last two sets protect whole fibers of the retained band and the old
zero section outside the chosen parameter ball. -/
def cdxAstra25_whitneyInsertObs (Qv : P1APreparedStage3Output_v5 η P)
    (k : Qv.Q.S.κ) (u : ClosedD2) (b d : ℝ) : Set M :=
  (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core) ∪
  (⋃ l, (Qv.Q.transverseSurface l).carrier) ∪
  (⋃ l, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
  (⋃ l, Set.range (Qv.Q.torusPuncture l).framing) ∪
  ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | b ≤ ‖p.1.1‖}) ∪
  ((Qv.Q.S.whitney k).core '' {v : ClosedD2 | d ≤ ‖v.1 - u.1‖})

theorem cdxAstra25_whitneyInsertObs_closed (Qv : P1APreparedStage3Output_v5 η P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k : Qv.Q.S.κ) (u : ClosedD2) (b d : ℝ) :
    IsClosed (cdxAstra25_whitneyInsertObs Qv k u b d) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hp : LocallyFinite fun l => Set.range (Qv.Q.torusPuncture l).framing :=
    hFull.cornerChart_lf.subset fun l => (Qv.Q.puncture_chart l).trans
      ((Qv.Q.clifford l).tubNhd_subset.trans
        ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le))
  apply IsClosed.union
  · apply IsClosed.union
    · apply IsClosed.union
      · apply IsClosed.union
        · apply IsClosed.union
          · exact ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).comp_injective
              Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
          · exact Qv.Q.transverse_lf.isClosed_iUnion fun l => (Qv.Q.transverseSurface l).isCompact_carrier.isClosed
        · exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l => (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
      · exact hp.isClosed_iUnion fun l => (isCompact_range (Qv.Q.torusPuncture l).framing.continuous).isClosed
    · exact ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (Qv.Q.S.whitney k).framing.continuous).isClosed
  · exact ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      (Qv.Q.S.whitney k).core.continuous).isClosed

/-- At a genuine Whitney parameter a positive ambient ball misses all the
protected sets at once. Its center has a unique preimage across all Whitney
cores. The entire parameter ball of radius four times the excision radius
lies strictly between the old and new band thresholds. -/
theorem cdxAstra25_isolated_whitney_room (Qv : P1APreparedStage3Output_v5 η P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k : Qv.Q.S.κ) :
    ∃ (u : ClosedD2) (b d R : ℝ),
      0 < d ∧ 0 < R ∧ Qv.Q.bandStart k < ‖u.1‖ - 4*d ∧ ‖u.1‖ + 4*d < b ∧ b < 1/2 ∧
      u ∉ Qv.Q.whitneyBad k ∧
      Disjoint (closedBall ((Qv.Q.S.whitney k).core u) R)
        (cdxAstra25_whitneyInsertObs Qv k u b d) := by
  obtain ⟨u,hu,hhalf,huGood,hCar,hCol,hPunc⟩ := cdxUltra25_exists_central_kink_room Qv k
  obtain ⟨b,hb,hb'⟩ := exists_between hhalf
  let d := min (‖u.1‖ - Qv.Q.bandStart k) (b - ‖u.1‖) / 8
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hu) (sub_pos.mpr hb)) (by norm_num)
  have hd₁ : 8*d ≤ ‖u.1‖ - Qv.Q.bandStart k := by dsimp [d]; linarith [min_le_left (‖u.1‖ - Qv.Q.bandStart k) (b-‖u.1‖)]
  have hd₂ : 8*d ≤ b - ‖u.1‖ := by dsimp [d]; linarith [min_le_right (‖u.1‖ - Qv.Q.bandStart k) (b-‖u.1‖)]
  let W := Qv.Q.S.whitney k
  have huObs : W.core u ∉ cdxAstra25_whitneyInsertObs Qv k u b d := by
    rintro (((((h|h)|h)|h)|h)|h)
    · obtain ⟨l,v,he⟩ := mem_iUnion.mp h
      exact huGood ⟨l.1,v,fun eq => l.2 (congrArg Prod.fst eq).symm,he.symm⟩
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact hCar l hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact hCol l hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact hPunc l hl
    · obtain ⟨⟨v,w⟩,hv,he⟩ := h
      change b ≤ ‖v.1‖ at hv
      by_cases hw : w.1 = 0
      · have hzero : w = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hw
        subst w
        exact huGood ⟨k,v,fun eq => by
          have hvu : u = v := congrArg Prod.snd eq
          rw [← hvu] at hv
          exact hb.not_ge hv,he.symm⟩
      · have eq := Qv.Q.band_regular_injective k (v,w) (u,⟨0,mem_closedBall_self zero_le_one⟩)
            (Or.inr ((hu.trans hb).le.trans hv)) (Or.inl rfl) (Or.inl hw) he
        exact hw (congrArg (fun p : StandardHandle => p.2.1) eq)
    · obtain ⟨v,hv,he⟩ := h
      exact huGood ⟨k,v,fun eq => by
        have hvu : u = v := congrArg Prod.snd eq
        change d ≤ ‖v.1 - u.1‖ at hv
        simp [hvu,hd.not_ge] at hv,he.symm⟩
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp
    (cdxAstra25_whitneyInsertObs_closed Qv hFull k u b d).isOpen_compl _ huObs
  exact ⟨u,b,d,s/2,hd,half_pos hs,by linarith,by linarith,hb',huGood,
    disjoint_left.mpr fun _ hm => hsub (closedBall_subset_ball (half_lt_self hs) hm)⟩

/-- On the explicit Euclidean DET input the room is strictly below the
actual threshold of a full prepared output. Every label and all geometric
carriers refer to that output. -/
theorem cdxAstra25_euclidean_rebanded_whitney_room :
    let η := stage4TwoRoundEta_v4 (constControlRadius 1 one_pos)
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull η P Qv hLift ∧
      ∃ (k : Qv.Q.S.κ) (u : ClosedD2) (d R : ℝ), 0 < d ∧ 0 < R ∧
        4*d < ‖u.1‖ ∧ ‖u.1‖ + 4*d < Qv.Q.bandStart k ∧
        u ∉ Qv.Q.whitneyBad k ∧
        Disjoint (closedBall ((Qv.Q.S.whitney k).core u) R)
          (cdxAstra25_whitneyInsertObs Qv k u (Qv.Q.bandStart k) d) := by
  intro η P
  obtain ⟨Qv,hLift,_,_,_,_,⟨k⟩,_,hFull,_⟩ := cdxUltra25_positiveJoint_actual_nonempty_stage1
  obtain ⟨u,b,d,R,hd,hR,hlo,hhi,hb,hu,hObs⟩ := cdxAstra25_isolated_whitney_room Qv hFull k
  let band (l : Qv.Q.S.κ) := max (Qv.Q.bandStart l) b
  have hband (l : Qv.Q.S.κ) : Qv.Q.bandStart l ≤ band l ∧ band l < 1/2 :=
    ⟨le_max_left _ _,max_lt (Qv.Q.bandStart_lt_half l) hb⟩
  let Q' := cdxAstra25_raiseWhitneyBand Qv band hband
  have he : Q'.Q.bandStart k = b := max_eq_right (show Qv.Q.bandStart k ≤ b by linarith)
  let hL' : SwarmCliffordModelLiftEq_v5 Q' := ⟨hLift.body_thickening_eq,hLift.puncture_framing_eq,
    hLift.basisA_map_eq,hLift.basisB_map_eq⟩
  have hF' : SwarmP1AStage3ExtraFull η P Q' hL' := ⟨hFull.capA_matches_model_collar,
    hFull.cap_inner_disj_own_body,hFull.cornerChart_imgBall_pairwise_disjoint,hFull.cornerChart_lf,
    hFull.cap_outer_meridian_disj⟩
  refine ⟨Q',hL',hF',k,u,d,R,hd,hR,by linarith [Qv.Q.bandStart_pos k],?_,hu,?_⟩
  · rwa [he]
  · rwa [he]

#print axioms cdxAstra25_euclidean_rebanded_whitney_room
#print axioms cdxAstra25_raiseWhitneyBand
#print axioms cdxAstra25_whitneyInsertObs_closed
#print axioms cdxAstra25_isolated_whitney_room
end Poincare4DModern.Core
