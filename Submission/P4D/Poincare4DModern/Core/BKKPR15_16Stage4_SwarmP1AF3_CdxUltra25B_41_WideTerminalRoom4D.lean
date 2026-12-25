import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A common terminal normal tube on the actual carrier-only wide
body. The former closed local-fill puncture-ball clearance and the
literal Body package are not used. The Case-A longitude can terminate
in this uniformly controlled shifted B-disk region. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- A common closed obstacle for all possible child source branches. -/
def cdxUltra25B_wideTerminalObs (B : CdxUltra25WideBodyData GN) : Set M :=
  (⋃ y, (B.branch y).bodyEnv) ∪
  (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
  s2bLocalFillGropeUnion S1 ∪
  ⋃ l, Set.range (Qv.Q.S.outerCollar l).collarMap

theorem cdxUltra25B_wideTerminalObs_closed (B : CdxUltra25WideBodyData GN) :
    IsClosed (cdxUltra25B_wideTerminalObs B) := by
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact ((B.hBody_union_cl.union ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
    (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union
    (s2bLocalFillGropeUnion_isClosed S1)).union
    (Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed)

theorem cdxUltra25B_childCarrier_sub_terminalObs (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    cdxUltra25_directChildCarrierObs B x ⊆ cdxUltra25B_wideTerminalObs B := by
  unfold cdxUltra25_directChildCarrierObs cdxUltra25B_wideTerminalObs
  rintro z ((h | hOwn) | hFor)
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.mpr ⟨x.1,Set.image_subset_range _ _ hOwn⟩)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hFor
    exact Or.inr (mem_iUnion.mpr ⟨l.1,hl⟩)

theorem cdxUltra25B_MBcore_clear_wideTerminalObs
    (B : CdxUltra25WideBodyData GN) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sep.M_B1 l).disc.core) (cdxUltra25B_wideTerminalObs B) := by
  have hSub : Set.range (sep.M_B1 l).disc.core ⊆
      Set.range (sep.M_A1 l).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv l (sep.M_B1 l) :=
    subset_union_right.trans subset_union_right
  have hBody : Disjoint (Set.range (sep.M_B1 l).disc.core) (⋃ y, (B.branch y).bodyEnv) :=
    disjoint_iUnion_right.mpr fun y => ((B.branch y).hBody_clear_MA1_exact l).symm.mono_left hSub
  have hStage : Disjoint (Set.range (sep.M_B1 l).disc.core) (⋃ k, (S1.T k).stage.toThickened.thickening) :=
    disjoint_iUnion_right.mpr fun k => by
      rw [S1.stage1_thickening_eq k]
      exact Disjoint.union_right
        ((sep.hM1_clear_retBase l k).symm.mono_left subset_union_right)
        (disjoint_iUnion_right.mpr fun j => (sep.hM1_clear_stage1Tor l k j).symm.mono_left hSub)
  have hLoc : Disjoint (Set.range (sep.M_B1 l).disc.core) (s2bLocalFillGropeUnion S1) := by
    unfold s2bLocalFillGropeUnion
    refine disjoint_iUnion_right.mpr fun ⟨k,j⟩ => ?_
    cases hk : S1.kind k j with
    | parallelTorus => exact Set.disjoint_empty _
    | localFill _ fill _ _ _ _ _ _ =>
        have hn : ¬ S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]
        exact ((sep.hM1_clear_localFill_closed l k j hn).symm.mono_left hSub).mono_right <|
          (union_subset fill.hGA_sub fill.hGB_sub).trans
            (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)))
  exact ((hBody.union_right hStage).union_right hLoc).union_right
    (disjoint_iUnion_right.mpr fun k => sep.validMB1.hOuterCollarCore l k)

/-- Before prescribing the continuation from the shell, choose one
positive terminal width at each target label. The entire thick disk
avoids the common carrier obstacle; the inner cap boundary and exact
neck/slab requirements hold on the indicated radial and normal sets.
No arbitrary closed-ball guard is needed. -/
theorem cdxUltra25B_exists_wide_terminal_room
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (B : CdxUltra25WideBodyData GN) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l ∧ d l ≤ 1/25) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ d l})
        (cdxUltra25B_wideTerminalObs B)) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle |
        ‖(p.1 : Euc 2)‖ ≤ 5/8 ∧ ‖(p.2 : Euc 2)‖ ≤ d l}) (v0AllCapBdy Qv)) ∧
      (∀ l (u w : ClosedD2), ‖(u : Euc 2)‖ < 1 → ‖(w : Euc 2)‖ ≤ d l →
        (w : Euc 2) 1 ≠ 0 → ∀ m, (sep.M_B1 l).disc.framing (u,w) ∉
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hPer (l : Qv.Q.S.κ) := r2b_smoothCap_tube_disj_closed (sep.M_B1 l) isCompact_univ
    (cdxUltra25B_wideTerminalObs_closed B)
    (by simpa [Set.image_univ] using cdxUltra25B_MBcore_clear_wideTerminalObs B l)
  choose d₀ hd₀ hd₀le h₀ using hPer
  have hBdy (l : Qv.Q.S.κ) := r2b_smoothCap_tube_disj_closed (sep.M_B1 l)
    ((isClosed_le continuous_subtype_val.norm continuous_const :
      IsClosed {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5/8}).isCompact)
    (v0AllCapBdy_isClosed Qv) (r2b_MB1_inner58_clear_capBdy sep l)
  choose d₁ hd₁ hd₁le h₁ using hBdy
  have hNS (l : Qv.Q.S.κ) := r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull.cornerChart_lf sep l
  choose d₂ hd₂ hd₂le h₂ using hNS
  let d := fun l => min (1/25) (min (d₀ l) (min (d₁ l) (d₂ l)))
  have hD0 (l : Qv.Q.S.κ) : d l ≤ d₀ l := (min_le_right _ _).trans (min_le_left _ _)
  have hD1 (l : Qv.Q.S.κ) : d l ≤ d₁ l := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hD2 (l : Qv.Q.S.κ) : d l ≤ d₂ l := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨d,fun l => ⟨lt_min (by norm_num) (lt_min (hd₀ l) (lt_min (hd₁ l) (hd₂ l))),min_le_left _ _⟩,
    fun l => (h₀ l).mono_left (Set.image_mono fun (p : StandardHandle) (hp : ‖(p.2 : Euc 2)‖ ≤ d l) =>
      show p.1 ∈ (Set.univ : Set ClosedD2) ∧ ‖(p.2 : Euc 2)‖ ≤ d₀ l from
        ⟨trivial,hp.trans (hD0 l)⟩),
    fun l => (h₁ l).mono_left (Set.image_mono fun (p : StandardHandle)
      (hp : ‖(p.1 : Euc 2)‖ ≤ 5/8 ∧ ‖(p.2 : Euc 2)‖ ≤ d l) =>
        show p.1 ∈ {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5/8} ∧ ‖(p.2 : Euc 2)‖ ≤ d₁ l from
          ⟨hp.1,hp.2.trans (hD1 l)⟩),?_⟩
  intro l u w hu hw hn m
  by_cases hu2 : ‖(u : Euc 2)‖ ≤ 1/2
  · exact fun hm => (h₂ l u w hu2 (hw.trans (hD2 l)) hn) (mem_iUnion.mpr ⟨m,hm⟩)
  · exact r2b_10a_Mopp_outerOpen_clear_neckSlab Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
      sep l m false (u,w) (le_of_lt (lt_of_not_ge hu2)) (mem_ball_zero_iff.mpr hu) (fun _ => hn)

#print axioms cdxUltra25B_wideTerminalObs
#print axioms cdxUltra25B_wideTerminalObs_closed
#print axioms cdxUltra25B_childCarrier_sub_terminalObs
#print axioms cdxUltra25B_MBcore_clear_wideTerminalObs
#print axioms cdxUltra25B_exists_wide_terminal_room

end Poincare4DModern.Core
