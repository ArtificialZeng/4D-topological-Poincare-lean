import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCleanPrepared4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D

/-! Simultaneous normal offsets of the prepared cap pair on the actual
Stage-1 handoff. Both the base caps and parallel caps participate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private compact_width from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanContractionHits4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P} {L : SwarmCliffordModelLiftEq_v5 Q}

private abbrev frame (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P)
    (i : Sub24BaseCapIdx Q) := (Q.capSmooth i.1 (sub24_capIdx Q i.1 i.2)).disc.framing

/-- A uniform tube for all canonical prepared caps, allowing distinct normal
parameters on the two sides of a coincidence. -/
theorem cdxAstra25_prepared_joint_tube [Finite Q.Q.S.κ] (clean : CdxAstra25PreparedCapCores Q) :
    ∃ t > (0:ℝ), ∀ i j (x y : StandardHandle), ‖x.2.1‖ < t → ‖y.2.1‖ < t →
      frame Q i x = frame Q j y → i = j ∧ x = y := by
  apply compact_width (frame Q) (fun i => (Q.capSmooth i.1 (sub24_capIdx Q i.1 i.2)).disc.locally_injective)
  rintro ⟨k,b⟩ ⟨l,c⟩ x y he
  have eqn (m : Q.Q.S.κ) (s : Bool) (u : ClosedD2) :
      frame Q (m,s) (u,⟨0,mem_closedBall_self zero_le_one⟩) =
      (if s then (Q.capSmooth m (extra05_capBIdx Q m)).disc.core else
        (Q.capSmooth m (extra05_capAIdx Q m)).disc.core) u := by cases s <;> rfl
  have hit : (k,b,x) = (l,c,y) := clean ((eqn k b x).symm.trans (he.trans (eqn l c y)))
  obtain ⟨hk,hb⟩ := Prod.mk.inj hit
  obtain ⟨hs,hu⟩ := Prod.mk.inj hb
  exact ⟨Prod.ext hk hs,hu⟩

private abbrev which (S : SwarmV5.SwarmTorusStage1NeckHandoff Q L)
    (d : SwarmV5.SwarmCombinedCapIdx S) : Sub24BaseCapIdx Q :=
  Sum.elim (fun c => (S.parTorusLabel c.1.1 c.1.2.1 c.1.2.2,c.2)) id d

private abbrev off (S : SwarmV5.SwarmTorusStage1NeckHandoff Q L)
    (d : SwarmV5.SwarmCombinedCapIdx S) : ℝ :=
  Sum.elim (fun c => if c.2 then -(8 * S.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)
    else -(6 * S.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)) (fun _ => 0) d

private lemma identify (S : SwarmV5.SwarmTorusStage1NeckHandoff Q L)
    (pos : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S, 0 < S.parTorusAlpha x.1 x.2.1 x.2.2)
    {a b : SwarmV5.SwarmCombinedCapIdx S} (label : which S a = which S b)
    (offset : off S a = off S b) : a = b := by
  rcases a with ⟨x,c⟩ | s <;> rcases b with ⟨y,d⟩ | t
  · obtain ⟨hl,hc⟩ := Prod.mk.inj label
    change c = d at hc
    subst d
    have ha : S.parTorusAlpha x.1 x.2.1 x.2.2 = S.parTorusAlpha y.1 y.2.1 y.2.2 := by
      cases c <;> dsimp [off] at offset <;> linarith
    have hxy : x = y := by by_contra ne; exact sub24_stage1_parTorus_alpha_ne S ne hl ha
    rw [hxy]
  · exfalso
    cases c <;> dsimp [off] at offset <;> linarith [pos x]
  · exfalso
    cases d <;> dsimp [off] at offset <;> linarith [pos y]
  · exact congrArg Sum.inr label

/-- Choosing the Stage-1 offset allowance inside the uniform tube makes the
literal outward caps and their parallel subcaps jointly embedded. -/
theorem cdxAstra25_raw_combined_injection [Finite Q.Q.S.κ]
    (full : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q L)
    (clean : CdxAstra25PreparedCapCores Q) (oc : Sub24OutwardCaps Q L) :
    ∃ t > (0:ℝ), ∀ {ε : SwarmV5.SwarmV4CapLabel Q → ℝ},
    (∀ i, 0 < ε i ∧ ε i ≤ 1/4) → (∀ i, ε i ≤ t) →
    (∀ k, ε ⟨k,extra05_capAIdx Q k⟩ ≤ oc.toF3S2.deltaInjA k / 2) →
    ∀ (S : SwarmV5.SwarmTorusStage1NeckHandoff Q L),
    P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S →
    ∀ (hg : ∀ k, (S.T k).stage.toThickened.genus = (S.C k).g)
      (ha : ∀ k (j : Fin (S.C k).g) p,
        ((S.T k).stage.toThickened.basisA (j.cast (hg k).symm)).map p = (S.t k).torusMap j (torusBasisAMap p))
      (hb : ∀ k (j : Fin (S.C k).g) p,
        ((S.T k).stage.toThickened.basisB (j.cast (hg k).symm)).map p = (S.t k).torusMap j (torusBasisBMap p)),
    Injective (fun z : SwarmV5.SwarmCombinedCapIdx S × ClosedD2 =>
      Sum.elim (fun c => (sub24_parCap0 oc S hg ha hb c).disc.core)
        (fun s => (sub24_baseCap0 oc s).disc.core) z.1 z.2) := by
  obtain ⟨t,ht,regular⟩ := cdxAstra25_prepared_joint_tube clean
  refine ⟨t,ht,?_⟩
  intro ε hε narrow delta S clear hg ha hb
  let hOff := fun x : SwarmV5.SwarmStage1ParPunctureIdx S =>
    And.intro (clear.1 x).2.2.2.1 (clear.1 x).2.2.2.2
  let F := extra05E_combinedCapFamily hε S hOff
  let core := Sum.elim (fun c => (sub24_parCap0 oc S hg ha hb c).disc.core)
    (fun s => (sub24_baseCap0 oc s).disc.core)
  have ofEq (d : SwarmV5.SwarmCombinedCapIdx S) : F.offset d = off S d := rfl
  have hpoint (d : SwarmV5.SwarmCombinedCapIdx S) (w : ClosedD2) (hw : ‖w.1‖ < 1/2) :
      ∃ p : StandardHandle, p.1 = w ∧ (p.2.1 1) = off S d ∧ ‖p.2.1‖ < t ∧
        core d w = frame Q (which S d) p := by
    let C := Q.capSmooth (F.label d).1 (F.label d).2
    have hh : |F.offset d| ≤ 1/2 := F.offset_le d
    let p : StandardHandle := (w, ⟨SwarmV5.swarmCapOffset (F.offset d),by
      rw [mem_closedBall_zero_iff,SwarmV5.swarmCapOffset_norm]; linarith⟩)
    refine ⟨p,rfl,?_,?_,?_⟩
    · simpa only [p,SwarmV5.swarmCapOffset,Matrix.cons_val_one, Matrix.cons_val_zero] using ofEq d
    · change ‖SwarmV5.swarmCapOffset (F.offset d)‖ < t
      rw [SwarmV5.swarmCapOffset_norm]
      exact (F.offset_lt d).trans_le (narrow _)
    · have e : core d w = (F.cap d).disc.core w := by
        cases d with
        | inl c => exact sub24_parCap0_inner_core_eq_combined oc hε S hOff hg ha hb c w hw.le
        | inr s => exact sub24_baseCap0_inner_core_eq_combined oc hε S hOff s w hw.le
      have v : (F.cap d).disc.core w = C.disc.framing p := by
        change (C.swarmParSubCap (F.sgn d) hh (F.width_pos d) (F.width_le d)).disc.framing
          (w, ⟨0,mem_closedBall_self zero_le_one⟩) = _
        rw [← (C.swarmParSubCap (F.sgn d) hh (F.width_pos d) (F.width_le d)).disc.extMap_eq]
        have eqn := C.swarm_parallel_coreMap_eq_v5 (F.sgn d) hh (F.width_pos d) (F.width_le d) w.1
        rw [swarmPuncDiskDiffeo2D_eq_id_of_norm_le hw.le] at eqn
        exact eqn.trans (C.disc.extMap_eq p)
      exact (e.trans v).trans (by cases d <;> rfl)
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  by_contra ne
  obtain ⟨hu,hv⟩ := sub24_combined_hit_lt_half full oc hε delta S clear hg ha hb a b u v ne e
  obtain ⟨p,pu,po,pt,pe⟩ := hpoint a u hu
  obtain ⟨q,qv,qo,qt,qe⟩ := hpoint b v hv
  obtain ⟨same,eqn⟩ := regular _ _ _ _ pt qt (pe.symm.trans (e.trans qe))
  exact ne (Prod.ext (identify S (fun x => (clear.1 x).1) same
    (po.symm.trans ((congrArg (fun h : StandardHandle => h.2.1 1) eqn).trans qo)))
    (pu.symm.trans ((congrArg Prod.fst eqn).trans qv)))

#print axioms cdxAstra25_prepared_joint_tube
#print axioms cdxAstra25_raw_combined_injection
end Poincare4DModern.Core
