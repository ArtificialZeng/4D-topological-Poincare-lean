import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_57_PostGuardExistenceAudit4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

theorem cdx24_emptyObs_eq_base_residual_exterior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s24cStage1Obs Qv hLift S1 ∅ =
      s24cBaseObs Qv ∅ ∪ cdx24BodyClearResidual S1 ∪ cdx24ParallelExteriorUnion S1 := by
  ext y
  constructor
  · rintro ((hb | ht) | hl)
    · exact Or.inl (Or.inl hb)
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp ht
      rw [S1.stage1_thickening_eq l] at hl
      rcases hl with hr | ht
      · exact Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,hr⟩))))
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
        by_cases hp : S1.isParTorus l j
        · obtain ⟨z,hz,rfl⟩ := hj
          by_cases hn : z ∈ cdx24Neck516Domain
          · exact Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨l,j,hp⟩,z,hn,rfl⟩)))
          · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨l,j,hp⟩,z,⟨hz,hn⟩,rfl⟩)
        · have hLoc := cdx24_localFill_torus_sub_closedBall S1 l j hp hj
          refine Or.inl (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨j,?_⟩⟩))))
          cases hk : S1.kind l j with
          | parallelTorus => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hp
          | localFill => exact hLoc
    · exact Or.inl (Or.inr (Or.inl (Or.inl hl)))
  · rintro ((hb | hr) | he)
    · exact Or.inl (Or.inl hb)
    · exact cdx24_bodyClearResidual_sub_stage1Obs S1 ∅ hr
    · obtain ⟨⟨l,j,hp⟩,z,hz,rfl⟩ := Set.mem_iUnion.mp he
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,?_⟩))
      rw [S1.stage1_thickening_eq l]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,z,hz.1,rfl⟩)

theorem cdx24_staticPostGuard_disj_residual
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {K_par : Set M}
    (hG : Cdx24P2PostGuard S1 K_par) :
    Disjoint (cdx24BodyClearResidual S1) K_par := by
  refine Disjoint.union_left (Disjoint.union_left ?_ (disjoint_iUnion_left.mpr hG.retained))
    (disjoint_iUnion_left.mpr fun c => hG.neck c.1 c.2.1 c.2.2)
  refine disjoint_iUnion_left.mpr fun l => disjoint_iUnion_left.mpr fun j => ?_
  cases hk : S1.kind l j with
  | parallelTorus => simp
  | localFill =>
    exact hG.localBall l j (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])

/-- Connectedness obstruction to static, disjoint postselection. A connected
piece of the actual minimal closed family which avoids static obstacles and
actual exterior cannot contain both a covered and an uncovered point.
The proof uses the literal full-torus coverage, not the large shell. -/
theorem cdx24_no_staticPostGuard_of_connected_crossing
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {X : Set M}
    (hX : IsPreconnected X) (hXsub : X ⊆ cdx24ExactClosedParGuardUnion Qv)
    (hAvoid : Disjoint X (s24cBaseObs Qv ∅ ∪ cdx24ParallelExteriorUnion S1))
    (hHit : (X ∩ s24cStage1Obs Qv hLift S1 ∅).Nonempty)
    (hMiss : (X \ s24cStage1Obs Qv hLift S1 ∅).Nonempty) :
    ¬ ∃ K_par : Set M, Cdx24P2PostGuard S1 K_par ∧ Cdx24FullTorProtected S1 K_par := by
  rintro ⟨Kg,hG,hCover⟩
  let A := s24cStage1Obs Qv hLift S1 ∅
  have hAcl : IsClosed A := s24cStage1Obs_isClosed Qv hLift hFull S1 isClosed_empty
  have hcov : X ⊆ A ∪ Kg := by
    have h := (cdx24_fullTorProtected_iff_exactClosedGuard hFull S1 hG.closed).1 hCover
    rw [cdx24_stage1Obs_eq_empty_union] at h
    exact hXsub.trans h
  have hDisj : ∀ y ∈ X, y ∈ A → y ∉ Kg := by
    intro y hy hA
    have h := hA
    change y ∈ s24cStage1Obs Qv hLift S1 ∅ at h
    rw [cdx24_emptyObs_eq_base_residual_exterior] at h
    rcases h with (hb | hr) | he
    · exact False.elim (Set.disjoint_left.mp hAvoid hy (Or.inl hb))
    · exact Set.disjoint_left.mp (cdx24_staticPostGuard_disj_residual S1 hG) hr
    · exact False.elim (Set.disjoint_left.mp hAvoid hy (Or.inr he))
  obtain ⟨a,ha,haA⟩ := hHit
  obtain ⟨b,hb,hbA⟩ := hMiss
  obtain ⟨y,hy,hyA,hyG⟩ := hX Aᶜ Kgᶜ hAcl.isOpen_compl hG.closed.isOpen_compl
    (fun y hy => by
      by_cases h : y ∈ A
      · exact Or.inr (hDisj y hy h)
      · exact Or.inl h)
    ⟨b,hb,hbA⟩ ⟨a,ha,hDisj a ha haA⟩
  exact (hcov hy).elim hyA hyG

end
#print axioms cdx24_emptyObs_eq_base_residual_exterior
#print axioms cdx24_staticPostGuard_disj_residual
#print axioms cdx24_no_staticPostGuard_of_connected_crossing
end Poincare4DModern.Core
