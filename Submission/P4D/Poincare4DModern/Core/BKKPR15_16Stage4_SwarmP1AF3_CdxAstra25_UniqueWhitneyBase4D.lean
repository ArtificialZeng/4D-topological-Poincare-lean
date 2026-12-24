import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69C_WhitneyKinkStage3Repack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_StageOneLanding4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Count the Whitney labels of the Euclidean two-disc input using its
actual core maps and the pairwise disjoint outer collars. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem hitParameters (i j : Fin 2) (u v : ClosedD2)
    (hne : (i,u) ≠ (j,v)) (hit : (witnessDisc i).core u = (witnessDisc j).core v) :
    (u = xPosEuc4 ∧ v = xPosEuc4) ∨ (u = xNegEuc4 ∧ v = xNegEuc4) := by
  fin_cases i <;> fin_cases j
  · exact (hne (Prod.ext rfl (witnessDisc0_core_injective hit))).elim
  · exact (witnessDisc0_inter_witnessDisc1_exact u v).mp hit
  · obtain ⟨h,k⟩ | ⟨h,k⟩ := (witnessDisc0_inter_witnessDisc1_exact v u).mp hit.symm
    · exact Or.inl ⟨k,h⟩
    · exact Or.inr ⟨k,h⟩
  · exact (hne (Prod.ext rfl (witnessDisc1_core_injective hit))).elim

/-- Every Whitney pair on the two prescribed sheets uses both crossing
sites. Its collar contains the common positive-coordinate site. -/
theorem cdxAstra25_two_disc_unique_Whitney_base
    {η : ControlRadius} (Qv : P1APreparedStage3Output_v5 η (a4WitnessDETInput (p1aPieceInputRadius η)))
    (hF : ∀ i, (Qv.Q.S.F' i).core = (witnessDisc i).core) :
    Nonempty Qv.Q.S.κ ∧ Subsingleton Qv.Q.S.κ ∧
    ∀ k, witnessDisc0.core xPosEuc4 ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
  have he := (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl,rfl⟩)
  have hAt (i : Fin 2) : (Qv.Q.S.F' i).core xPosEuc4 = witnessDisc0.core xPosEuc4 := by
    rw [hF]
    fin_cases i
    · rfl
    · exact he.symm
  have hneq : ((0 : Fin 2), xPosEuc4) ≠ ((1 : Fin 2), xPosEuc4) :=
    fun h => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
  obtain ⟨k₀,_,_⟩ := Qv.Q.S.whitneyPair_covers 0 1 _ _ hneq ((hAt 0).trans (hAt 1).symm)
  have every (k : Qv.Q.S.κ) : witnessDisc0.core xPosEuc4 ∈
      Set.range (Qv.Q.S.outerCollar k).collarMap := by
    let W := Qv.Q.S.whitneyPair k
    have both (s : Bool) := hitParameters W.firstDisc W.secondDisc
      (W.firstPoint s) (W.secondPoint s) (W.distinct s)
      (by simpa only [hF] using W.same_image s)
    have usePos (s : Bool) (h : W.firstPoint s = xPosEuc4) :
        witnessDisc0.core xPosEuc4 ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
      obtain ⟨p,_,hp⟩ := Qv.Q.S.whitneyPair_in_collar k s
      refine ⟨p,hp.trans ?_⟩
      change (Qv.Q.S.F' W.firstDisc).core (W.firstPoint s) = _
      rw [h,hAt]
    rcases both true with hp | ht
    · exact usePos true hp.1
    rcases both false with hp | hf
    · exact usePos false hp.1
    have st := W.signed true
    have sf := W.signed false
    rw [ht.1, ht.2] at st
    rw [hf.1, hf.2] at sf
    have h := st.symm.trans sf
    norm_num [signToInt] at h
  exact ⟨⟨k₀⟩,⟨fun k l => by
    by_contra hn
    exact disjoint_left.mp (Qv.Q.S.outerCollar_pw hn) (every k) (every l)⟩,every⟩

/-- A prepared upstream instance with all the Stage-3 extra data and
exactly one Whitney label, at any requested input scale. -/
theorem cdxAstra25_exists_unique_Whitney_base (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull η P Qv hLift ∧ Nonempty Qv.Q.S.κ ∧ Subsingleton Qv.Q.S.κ ∧
      ∀ k, witnessDisc0.core xPosEuc4 ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
  intro P
  let A := a4WitnessCassonData (p1aPieceInputRadius η) (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨Qv,hF,_,hLift,hFull⟩ := swarmP1AExtra_exists_v5_and_extraFull η P A
  exact ⟨Qv,hLift,hFull,cdxAstra25_two_disc_unique_Whitney_base Qv hF⟩

/-- On these concrete two-disc inputs all landings along a partner ray
are into the source's own Stage-1 thickening, even for different branch
indices. The second segment is wholly in the prescribed open obstacle. -/
theorem cdxAstra25_unique_base_pushdown_lands_on_own_stage
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {Qv : P1APreparedStage3Output_v5 η (a4WitnessDETInput (p1aPieceInputRadius η))}
    (hF : ∀ i, (Qv.Q.S.F' i).core = (witnessDisc i).core)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) (a4WitnessDETInput (p1aPieceInputRadius η)).orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1} {ρ : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ) (p : S2BPuncIdx Sel) :
    let y := (Sel.partner p.1 p.2).1
    y.1 = p.1.1 ∧
      ∃ a b : C(unitInterval,Euc4), a 0 = (G.C p.1).disc.core p.2.1 ∧ a 1 = b 0 ∧
        Set.range a ⊆ Set.range (G.C y).disc.core ∧
        (∀ s : unitInterval, s.val < 1 → a s ∉ s2bZopen Qv S1) ∧
        Set.range b ⊆ (S1.T p.1.1).stage.toThickened.thickening ∧
        Set.range b ⊆ s2bZopen Qv S1 := by
  intro y
  have same := (cdxAstra25_two_disc_unique_Whitney_base Qv hF).2.1.allEq y.1 p.1.1
  obtain ⟨a,b,hs,hj,ha,hc,_,hb,_,_⟩ := cdxAstra25_pushdown_path_to_stage1_core Plan p
  change Set.range b ⊆ (S1.T y.1).stage.toThickened.thickening at hb
  rw [same] at hb
  exact ⟨same,a,b,hs,hj,ha,hc,hb,fun m hm => Or.inl (Or.inl (mem_iUnion.mpr ⟨p.1.1,hb hm⟩))⟩

section ProtectedBand

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- If the annular replacement keeps the protected threshold, the inner
germ and the unchanged outer framing cover every core parameter. -/
theorem cdxAstra25_protected_replacement_core_fixed (R : CdxUltra25WhitneyReplacement Qv)
    (old : Sub24ProtStage3Extra η P Qv hLift)
    (newData : Sub24ProtStage3Extra η P R.prepared (R.lift hLift))
    (k : Qv.Q.S.κ) : (R.W k).core = (Qv.Q.S.whitney k).core := by
  ext u : 1
  by_cases hu : ‖u.1‖ < Qv.Q.bandStart k
  · have h := (R.inner_germ k u hu).self_of_nhds
    rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core] at h
    exact h.symm
  · have hr : R.band k = 7/16 := newData.bandStart_eq k
    have hh : R.band k ≤ ‖u.1‖ := by
      rw [hr,← old.bandStart_eq k]
      exact le_of_not_gt hu
    exact R.band_eq k (u,⟨0,mem_closedBall_self zero_le_one⟩) hh

/-- A new core collision between formerly distinct images excludes the
protected-extra package for this particular annular replacement. -/
theorem cdxAstra25_new_hit_excludes_protected_replacement
    (R : CdxUltra25WhitneyReplacement Qv) (old : Sub24ProtStage3Extra η P Qv hLift)
    {k l : Qv.Q.S.κ} {u v : ClosedD2}
    (before : (Qv.Q.S.whitney k).core u ≠ (Qv.Q.S.whitney l).core v)
    (after : (R.W k).core u = (R.W l).core v) :
    ¬ Sub24ProtStage3Extra η P R.prepared (R.lift hLift) := by
  intro h
  rw [cdxAstra25_protected_replacement_core_fixed R old h k,
      cdxAstra25_protected_replacement_core_fixed R old h l] at after
  exact before after

end ProtectedBand

#print axioms cdxAstra25_protected_replacement_core_fixed
#print axioms cdxAstra25_new_hit_excludes_protected_replacement
#print axioms cdxAstra25_unique_base_pushdown_lands_on_own_stage
#print axioms cdxAstra25_two_disc_unique_Whitney_base
#print axioms cdxAstra25_exists_unique_Whitney_base
end Poincare4DModern.Core
