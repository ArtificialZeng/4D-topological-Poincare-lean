import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60B_LowSweepOuterFrames4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A free punctured low sweep in the actual manifold, disjoint from
both families of cap cores in the proof of BKKPR 16.2: the original
round-one separated cores and all current parallel stage-one cores,
even when the latter have B–B hits. Full actual outer frames and the
original torus puncture framings are clear. The shell is not asserted
to meet an attaching seam or to avoid arbitrary actual Stage-1 bodies. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- A single new regular thickened punctured torus avoids every
actual separated cap core and every actual parallel cap core, without
altering or requiring injectivity of the old cap family. It also
avoids full actual outer frames and fixed lifted model obstacles,
with the tighter round-one body budget. -/
theorem cdxUltra25_exists_regular_freeSweep_clear_parallelAndRound1Cores
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (m : Qv.Q.S.κ) (α : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R t : ℝ,
      0 < R ∧ 0 < t ∧ t < 1/8 ∧
      let C := (Qv.Q.cornerChart m).chart
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      let T := cdxUltra25_freeThickModel A
      let F := cdxUltra25_freeSweepBody C α v t
      let E := F '' T
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      InjOn F T ∧
      (∀ z ∈ T, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z)) ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E (cdxUltra25_round1OuterFrameObs sep) ∧
      (∀ n, Disjoint E (Set.range (sep.M_A1 n).disc.core)) ∧
      (∀ n, Disjoint E (Set.range (sep.M_B1 n).disc.core)) ∧
      (∀ x, Disjoint E (Set.range (G.C x).disc.core)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  let _ : Countable Qv.Q.S.κ := countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf
    (fun k => ⟨(Qv.Q.S.whitney k).core ⟨0,mem_closedBall_self zero_le_one⟩,
      (Qv.Q.S.whitney k).range_core_subset ⟨⟨0,mem_closedBall_self zero_le_one⟩,rfl⟩⟩)
  let D (k : Qv.Q.S.κ × Bool) := r2bChildAMOppCap sep k.1 k.2
  let F (k : Qv.Q.S.κ × Bool) := discCoreMap4D (D k).disc
  let B := closedBall (0:Euc2) 1
  have hEq (k : Qv.Q.S.κ × Bool) : F k '' B = Set.range (D k).disc.core := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(discCoreMap4D_eq_core (D k).disc ⟨u,hu⟩).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.1,u.2,discCoreMap4D_eq_core (D k).disc u⟩
  have hL : LocallyFinite (fun n : Qv.Q.S.κ =>
      Set.range (sep.M_A1 n).disc.framing ∪ Set.range (sep.M_B1 n).disc.framing) := by
    intro x
    obtain ⟨U,hU,hUF⟩ := extra05E_sep_MA1_lf sep x
    obtain ⟨V,hV,hVF⟩ := extra05E_sep_MB1_lf sep x
    refine ⟨U ∩ V,inter_mem hU hV,(hUF.union hVF).subset ?_⟩
    rintro n ⟨y,hy,hyUV⟩
    rcases hy with h|h
    · exact Or.inl ⟨y,h,hyUV.1⟩
    · exact Or.inr ⟨y,h,hyUV.2⟩
  have hLF : LocallyFinite (fun k : Qv.Q.S.κ × Bool => F k '' B) := by
    intro x
    obtain ⟨U,hU,hfin⟩ := hL x
    refine ⟨U,hU,(hfin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_⟩
    rintro ⟨k,b⟩ ⟨y,hy,hU'⟩
    have hF : y ∈ Set.range (D (k,b)).disc.core := by
      rw [← hEq (k,b)]; exact hy
    have hFrame := (D (k,b)).disc.range_core_subset hF
    refine ⟨⟨y,?_,hU'⟩,mem_univ b⟩
    cases b
    · exact Or.inr hFrame
    · exact Or.inl hFrame
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let _ : Countable I := G.enum_inj.countable
  let Fp (x : I) := discCoreMap4D (G.C x).disc
  have hEqP (x : I) : Fp x '' B = Set.range (G.C x).disc.core := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(discCoreMap4D_eq_core (G.C x).disc ⟨u,hu⟩).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.1,u.2,discCoreMap4D_eq_core (G.C x).disc u⟩
  have hLFp : LocallyFinite fun x : I => Fp x '' B := G.lf.subset fun x => by
    rw [hEqP]
    exact (G.C x).disc.range_core_subset
  let Fall : (Qv.Q.S.κ × Bool) ⊕ I → Euc2 → M := Sum.elim F Fp
  have hAllSmooth (i : (Qv.Q.S.κ × Bool) ⊕ I) :
      ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (Fall i) := by
    cases i with
    | inl k => exact swarmW03_contMDiff_discCoreMap4D (D k).disc
    | inr x => exact swarmW03_contMDiff_discCoreMap4D (G.C x).disc
  have hAllLF : LocallyFinite fun i => Fall i '' B := by
    intro z
    obtain ⟨U,hU,hUF⟩ := hLF z
    obtain ⟨V,hV,hVF⟩ := hLFp z
    refine ⟨U ∩ V,inter_mem hU hV,((hUF.image Sum.inl).union (hVF.image Sum.inr)).subset ?_⟩
    rintro (k|x) ⟨w,hw,hwUV⟩
    · exact Or.inl ⟨k,⟨w,hw,hwUV.1⟩,rfl⟩
    · exact Or.inr ⟨x,⟨w,hw,hwUV.2⟩,rfl⟩
  let C := (Qv.Q.cornerChart m).chart
  let E := C.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope
  let Z := cdxUltra25_round1OuterFrameObs sep
  have hZ : IsClosed Z := cdxUltra25_round1OuterFrameObs_closed sep hFull
  have hClear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) Z :=
    cdxUltra25_lowSweep_clear_round1OuterFrames sep hFull m α
  have hE : IsClosed E := (cdxUltra25_lowSweepFixedEnvelope_compact.image_of_continuousOn
    ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
      cdxUltra25_lowSweepFixedEnvelope_sub_ball4)).isClosed
  have hEclear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) E :=
    cdxUltra25_corner_lift4_disjoint Qv hFull.cornerChart_imgBall_pairwise_disjoint m m
      ((cdxUltra25_lowSweepSet_sub_ball4 α).trans ball_subset_closedBall)
      cdxUltra25_lowSweepFixedEnvelope_sub_ball4 (cdxUltra25_lowSweep_clear_envelope α)
  obtain ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hIn,hDisj⟩ :=
    cdxUltra25_exists_regular_freeSweep_clear_smoothFamily C (Qv.Q.cornerChart m).scale_four.le α
      Fall hAllSmooth B (isCompact_closedBall _ _) hAllLF
      (Z ∪ E) (hZ.union hE) (hClear.union_right hEclear) ε hε
  have hBud := cdx25p1_corner_chart_budget_v4 Qv m
    (hIn.trans C.imgOpenBall_subset_imgBall)
  have hBudTight : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (cdxUltra25_freeSweepBody C α v t '' cdxUltra25_freeThickModel
        (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R)) := by
    apply hasControlDiameter_mono_radius _ hBud.1
    intro s
    have h0 := (chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos s
    exact (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill s).trans
      ((show (1/1000:ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) s ≤
          chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) s by linarith).trans
        (chainControlRadius_le_self _ (by omega) s))
  refine ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hIn,
    hDisj.mono_right (subset_union_left.trans subset_union_left),?_,?_,?_,hBud.1,hBudTight,hBud.2,?_⟩
  · intro n
    apply hDisj.mono_right
    intro y hy
    apply Or.inr
    refine mem_iUnion.mpr ⟨Sum.inl (n,true),?_⟩
    change y ∈ F (n,true) '' B
    rw [hEq]; exact hy
  · intro n
    apply hDisj.mono_right
    intro y hy
    apply Or.inr
    refine mem_iUnion.mpr ⟨Sum.inl (n,false),?_⟩
    change y ∈ F (n,false) '' B
    rw [hEq]; exact hy
  · intro x
    apply hDisj.mono_right
    intro y hy
    apply Or.inr
    refine mem_iUnion.mpr ⟨Sum.inr x,?_⟩
    change y ∈ Fp x '' B
    rw [hEqP]; exact hy
  · intro n
    by_cases h : m = n
    · subst n
      exact hDisj.mono_right (subset_union_right.trans subset_union_left)
    · exact (hFull.cornerChart_imgBall_pairwise_disjoint h).mono
        (hIn.trans C.imgOpenBall_subset_imgBall)
        ((image_mono cdxUltra25_lowSweepFixedEnvelope_sub_ball4).trans
          ((Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart n).scale_four.le))

#print axioms cdxUltra25_exists_regular_freeSweep_clear_parallelAndRound1Cores

end Poincare4DModern.Core
