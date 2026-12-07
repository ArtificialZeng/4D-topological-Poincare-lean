import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_37_LiteralBodySelectedLimit4D

/-! The remaining closed-local-fill guard is a boundary-contact question,
not clearance from arbitrary closed local-fill material: the literal
Stage-1 handoff excludes both the local open ball and the whole puncture
rim from the exposed parallel torus. Only the normal boundary face
over the strict puncture interior can contribute to a missing guard. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25_puncture_rim_mem_retained
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (q : StandardHandle)
    (hRim : ‖(q.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 q) ∈
      S1.B.swarmRetainedBase S1.ρ l := by
  refine ⟨_,⟨q,?_,rfl⟩,rfl⟩
  intro i
  by_cases hi : i = j
  · subst i
    exact hRim.ge
  · have hgap := (S1.C l).size_gap (S1.δ l) hi
    have hTri : ‖(S1.C l).u i - (S1.C l).u j‖ ≤
        ‖(q.1 : Euc 2) - (S1.C l).u i‖ + ‖(q.1 : Euc 2) - (S1.C l).u j‖ := by
      rw [show (S1.C l).u i - (S1.C l).u j =
        ((S1.C l).u i - (q.1 : Euc 2)) + ((q.1 : Euc 2) - (S1.C l).u j) by abel]
      exact (norm_add_le _ _).trans (by rw [norm_sub_rev ((S1.C l).u i)])
    linarith

theorem cdxUltra25_exposed_localFill_contact_vertical
    (k : Qv.Q.S.κ) (i : Fin (S1.C k).g) (hi : S1.isParTorus k i)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hj : ¬ S1.isParTorus l j)
    (q : StandardHandle)
    (hq : ‖(q.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j)
    (hHit : (S1.B.base l).F (S1.ρ l) (handleToEuc4 q) ∈
      (S1.t k).torusMap i '' cdxUltra25_exposedTorus) :
    ‖(q.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ ‖(q.2 : Euc 2)‖ = 1 := by
  let a := (S1.B.base l).F (S1.ρ l) (handleToEuc4 q)
  have hTor : a ∈ (S1.t k).torusMap i '' modelPuncturedTorus4D :=
    Set.image_mono inter_subset_left hHit
  have hStage : a ∈ (S1.T k).stage.toThickened.thickening :=
    S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨i,hTor⟩)
  have hStrict : ‖(q.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j := by
    by_contra! hGe
    have hRim := cdxUltra25_puncture_rim_mem_retained l j q (le_antisymm hq hGe)
    by_cases he : l = k
    · subst l
      exact Set.disjoint_left.mp (cdxUltra25_exposedTorus_clear_retainedBase k i) hHit hRim
    · exact Set.disjoint_left.mp (S1.torus_disj_foreign_base k l (Ne.symm he))
        (mem_iUnion.mpr ⟨i,hTor⟩) hRim
  refine ⟨hStrict,le_antisymm (mem_closedBall_zero_iff.mp q.2.2) ?_⟩
  by_contra! hNorm
  have hBall : a ∈ (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {q : StandardHandle |
      ‖(q.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (q.2 : Euc 2) ∈ OpenD2}) :=
    ⟨_,⟨q,⟨hStrict,mem_ball_zero_iff.mpr hNorm⟩,rfl⟩,rfl⟩
  by_cases he : l = k
  · subst l
    have hji : i ≠ j := fun h => hj (h ▸ hi)
    cases hk : S1.kind k j with
    | localFill V fill htor hret hother hown hforeign hsmall =>
      exact Set.disjoint_left.mp (hother i hji) hBall hTor
    | parallelTorus =>
      exact hj (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])
  · have h := S1.localFill_disj_foreign_stage1 l k he j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at h
      exact Set.disjoint_left.mp h hBall (S1.stage1_thickening_eq k ▸ hStage)
    | parallelTorus =>
      exact hj (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])

variable {η_fill : ControlRadius}
  {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv' : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P'}
  {hLift' : SwarmCliffordModelLiftEq_v5 Qv'}
  {S1' : SwarmV5.SwarmTorusStage1NeckHandoff Qv' hLift'}
  {outCaps : Sub24OutwardCaps Qv' hLift'}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv' hLift' outCaps S1'}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1') (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P'.orient (s2bZopen Qv' S1') (s2bZcore sep)}

theorem cdxUltra25_selectedLimitClear_iff_vertical
    (Sel : Extra05EPunctureSelection G) :
    cdxUltra25_selectedLimitClear Sel ↔
      ∀ p : S2BPuncIdx Sel,
        let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        ∀ l (j : Fin (S1'.C l).g), ¬ S1'.isParTorus l j →
        Disjoint ((S1'.t t.1).torusMap t.2.1 '' cdxUltra25_wideBoundaryLimit)
          ((S1'.B.base l).F (S1'.ρ l) '' (handleToEuc4 '' {q : StandardHandle |
          ‖(q.1 : Euc 2) - (S1'.C l).u j‖ < (S1'.δ l).1 j ∧ ‖(q.2 : Euc 2)‖ = 1})) := by
  constructor
  · intro h p
    dsimp only
    intro l j hj
    exact (h p l j hj).mono_right (Set.image_mono (Set.image_mono fun _ hq => hq.1.le))
  · intro h p
    dsimp only
    intro l j hj
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    rw [Set.disjoint_left]
    rintro _ hMem ⟨_,⟨q,hq,rfl⟩,rfl⟩
    have hQ := cdxUltra25_exposed_localFill_contact_vertical t.1 t.2.1 t.2.2 l j hj q hq
      (Set.image_mono cdxUltra25_wideBoundaryLimit_subset_exposed hMem)
    exact Set.disjoint_left.mp (h p l j hj) hMem ⟨_,⟨q,hQ,rfl⟩,rfl⟩

#print axioms cdxUltra25_puncture_rim_mem_retained
#print axioms cdxUltra25_exposed_localFill_contact_vertical
#print axioms cdxUltra25_selectedLimitClear_iff_vertical
end Poincare4DModern.Core
