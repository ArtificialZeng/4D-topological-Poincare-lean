import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_WideBoundaryLimitGuard4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual literal wide Case-A bodies under a local contact guard only on
the compact unit-normal limit loci of the selected target tori. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

def cdxUltra25_selectedLimitClear (Sel : Extra05EPunctureSelection G) : Prop :=
  ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint ((S1.t t.1).torusMap t.2.1 '' cdxUltra25_wideBoundaryLimit)
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {q : StandardHandle |
          ‖(q.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))

theorem cdxUltra25_selectedLimitClear_of_closedLoc
    (hClosed : V0Stage1ClosedLocalFillClear S1) :
    cdxUltra25_selectedLimitClear Sel := by
  intro p
  dsimp only
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  intro l j hj
  have hS : ((S1.t t.1).torusMap t.2.1 '' cdxUltra25_wideBoundaryLimit) ⊆
      ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) :=
    Set.image_mono (cdxUltra25_wideBoundaryLimit_subset_exposed.trans inter_subset_left)
  by_cases he : l = t.1
  · subst l
    exact (hClosed.hLoc_disj_own_parTor t.1 j t.2.1 hj t.2.2).symm.mono_left hS
  · have hT : ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) ⊆
        (S1.T t.1).stage.toThickened.thickening :=
      fun _ h => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1,h⟩)
    exact (hClosed.hLoc_disj_foreign_stage1 l j t.1 hj (Ne.symm he)).symm.mono_left (hS.trans hT)

theorem cdxUltra25_selectedLimit_clear_ext
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (p : S2BPuncIdx Sel) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdxUltra25_wideBoundaryLimit)
      (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) := by
  dsimp only
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have hS : ((S1.t t.1).torusMap t.2.1 '' cdxUltra25_wideBoundaryLimit) ⊆
      ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) :=
    Set.image_mono (cdxUltra25_wideBoundaryLimit_subset_exposed.trans inter_subset_left)
  have hT : ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) ⊆
      (S1.T t.1).stage.toThickened.thickening :=
    fun _ h => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1,h⟩)
  rw [SwarmV5Close.v5cStage1ExtObstacle]
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_)
    (Disjoint.union_right ((S1.torus_own_collar t.1 t.2.1).mono_left hS) ?_)
  · exact disjoint_iUnion_right.mpr fun l => (S1.stage1_pw l.2.symm).mono_left (hS.trans hT)
  · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => ?_
    cases hk : S1.kind l j with
    | parallelTorus => simp
    | localFill =>
      exact hGuard p l j (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])
  · exact disjoint_iUnion_right.mpr fun l =>
      (S1.torus_foreign_collar t.1 l.1 l.2.symm t.2.1).mono_left hS

theorem cdxUltra25_exists_wideGlobalPlan_limitClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hMargins (t : T) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p,hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h
      rw [hp] at h
      obtain ⟨a,ha,hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a,ha,fun _ _ => hS⟩
    · exact ⟨1,one_pos,fun p hp => (he ⟨p,hp⟩).elim⟩
  choose a ha hSpec using hMargins
  obtain ⟨W,hsmall⟩ := cdxUltra25_exists_wideGlobalPlan_with_margin hFull hCr hClear hExt hCaseA
    hρB_cl hρB_disj a ha
  refine ⟨W,fun p s => ?_⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
  have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
    hSpec t p rfl (W.old.hp_params p) s (W.tilt p) (hsmall p)
  have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
    (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l,h⟩)))
  have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
    by_cases hl : l = t.1
    · rw [hl]
      exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
    · exact hTarget.mono_right ((Set.image_subset_range _ _).trans (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
  exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1

#print axioms cdxUltra25_selectedLimitClear_of_closedLoc
#print axioms cdxUltra25_selectedLimit_clear_ext
#print axioms cdxUltra25_exists_wideGlobalPlan_limitClear
end Poincare4DModern.Core
