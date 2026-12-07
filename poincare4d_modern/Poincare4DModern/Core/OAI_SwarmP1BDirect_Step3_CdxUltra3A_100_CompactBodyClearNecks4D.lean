import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Canonical compact neck carriers; local-fills are handled separately. -/
def cdxUltra3A_compactNeckAt
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  if S1.isParTorus k j then closure ((S1.t k).torusMap j '' cdx24Neck516Domain) else ∅

lemma cdxUltra3A_compactNeckAt_sub_torus
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    cdxUltra3A_compactNeckAt S1 k j ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  have hT_cpt : IsCompact ((S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))
  by_cases hp : S1.isParTorus k j
  · simpa only [cdxUltra3A_compactNeckAt, ite_eq_left hp] using
      closure_minimal
        (Set.image_mono (f := (S1.t k).torusMap j) (show cdx24Neck516Domain ⊆ modelPuncturedTorus4D from fun _ h => h.1))
        hT_cpt.isClosed
  · simp [cdxUltra3A_compactNeckAt, hp]

lemma cdxUltra3A_compactNeckAt_isCompact
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    IsCompact (cdxUltra3A_compactNeckAt S1 k j) := by
  have hT_cpt : IsCompact ((S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))
  apply hT_cpt.of_isClosed_subset _ (cdxUltra3A_compactNeckAt_sub_torus S1 k j)
  by_cases hp : S1.isParTorus k j <;> simp [cdxUltra3A_compactNeckAt, hp, isClosed_closure]

/-- Unlike an arbitrary enlargement of the strict neck, its closure still
avoids all three protected carriers of the native V3 neck split. -/
lemma cdxUltra3A_compactNeckAt_disj_protected
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    Disjoint (cdxUltra3A_compactNeckAt S1 k j)
      (Z_extra ∪ (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
          Set.range (Qv.capSmooth m c).disc.framing) := by
  have h := hSplit k j
  cases hk : S1.kind k j with
  | localFill =>
      have hn : ¬ S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      simp [cdxUltra3A_compactNeckAt, hn]
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      have hp : S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      rw [hk] at h
      obtain ⟨Kn, hc, hd, hsplit⟩ := h
      rw [cdxUltra3A_compactNeckAt, ite_eq_left hp]
      apply hd.mono_left (closure_minimal ?_ hc.isClosed)
      rintro _ ⟨z, hz, rfl⟩
      exact (hsplit z hz.1).1 hz.2

def cdxUltra3A_compactNeckUnion
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), cdxUltra3A_compactNeckAt S1 k j

lemma cdxUltra3A_compactNeckAt_sub_stage
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    cdxUltra3A_compactNeckAt S1 k j ⊆ (S1.T k).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq k]
  exact (cdxUltra3A_compactNeckAt_sub_torus S1 k j).trans
    ((Set.subset_iUnion (fun j' : Fin (S1.C k).g => (S1.t k).torusMap j' '' modelPuncturedTorus4D) j).trans Set.subset_union_right)

lemma cdxUltra3A_compactNeckUnion_isClosed
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (cdxUltra3A_compactNeckUnion S1) := by
  have hlf : LocallyFinite (fun k : Qv.Q.S.κ =>
      ⋃ j : Fin (S1.C k).g, cdxUltra3A_compactNeckAt S1 k j) :=
    (s24c_stage1_lf S1).subset fun k => Set.iUnion_subset (cdxUltra3A_compactNeckAt_sub_stage S1 k)
  exact hlf.isClosed_iUnion fun k => (isCompact_iUnion (cdxUltra3A_compactNeckAt_isCompact S1 k)).isClosed

lemma cdxUltra3A_strictNeck_sub_compactNeck
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    cdx24Neck516Union S1 ⊆ cdxUltra3A_compactNeckUnion S1 := by
  intro x hx
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨c.1, Set.mem_iUnion.mpr ⟨c.2.1, ?_⟩⟩
  rw [cdxUltra3A_compactNeckAt, ite_eq_left c.2.2]
  exact subset_closure hc

lemma cdxUltra3A_compactNeckUnion_eq_closure
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    cdxUltra3A_compactNeckUnion S1 = closure (cdx24Neck516Union S1) := by
  apply Set.Subset.antisymm _ (closure_minimal (cdxUltra3A_strictNeck_sub_compactNeck S1)
    (cdxUltra3A_compactNeckUnion_isClosed S1))
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hk
  by_cases hp : S1.isParTorus k j
  · rw [cdxUltra3A_compactNeckAt, ite_eq_left hp] at hj
    exact closure_mono (Set.subset_iUnion (fun c : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
      (S1.t c.1).torusMap c.2.1 '' cdx24Neck516Domain) ⟨k,j,hp⟩) hj
  · simp [cdxUltra3A_compactNeckAt, hp] at hj

lemma cdxUltra3A_compactNeckUnion_disj_protected
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1) :
    Disjoint (cdxUltra3A_compactNeckUnion S1)
      (Z_extra ∪ (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
          Set.range (Qv.capSmooth m c).disc.framing) := by
  rw [Set.disjoint_left]
  intro x hx hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hk
  exact Set.disjoint_left.mp (cdxUltra3A_compactNeckAt_disj_protected S1 hSplit k j) hj hz

/-- Closed replacement for the body-clear residual. -/
def cdxUltra3A_closedBodyClearResidual
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  s24cLocalFillUnion S1 ∪ (⋃ l, S1.B.swarmRetainedBase S1.ρ l) ∪
    cdxUltra3A_compactNeckUnion S1

lemma cdxUltra3A_closedBodyClearResidual_isClosed
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (cdxUltra3A_closedBodyClearResidual S1) := by
  have hlf : LocallyFinite (fun l : Qv.Q.S.κ => S1.B.swarmRetainedBase S1.ρ l) :=
    S1.B.N_lf.subset fun l => S1.B.swarmRetainedBase_sub S1.ρ l
  exact ((s24cLocalFillUnion_isClosed S1).union
    (hlf.isClosed_iUnion fun l => (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed)).union
    (cdxUltra3A_compactNeckUnion_isClosed S1)

lemma cdxUltra3A_closedBodyClearResidual_sub_stage1Obs
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) :
    cdxUltra3A_closedBodyClearResidual S1 ⊆ s24cStage1Obs Qv hLift S1 K_par := by
  rintro x ((hLoc | hRet) | hNeck)
  · exact Or.inr hLoc
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hRet
    have ht : x ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inl hl
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ht⟩))
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hNeck
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hk
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, cdxUltra3A_compactNeckAt_sub_stage S1 k j hj⟩))

/-- Exact body-clear equivalence, now with a closed residual whose parallel
pieces are compact and whose added closure does not introduce false contacts. -/
theorem cdxUltra3A_bodyClear_fullShell_iff_closedResidual
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X : Set M}
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (extra05_bodyAndNeckSlabObs Qv)) :
    Disjoint X (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) ↔
      Disjoint X (cdxUltra3A_closedBodyClearResidual S1) := by
  refine ⟨fun h => h.mono_right (cdxUltra3A_closedBodyClearResidual_sub_stage1Obs S1 _), ?_⟩
  intro h
  apply (cdx24_bodyClear_fullShell_iff_residual S1 hSplit hX).2
  exact h.mono_right (Set.union_subset_union_right _ (cdxUltra3A_strictNeck_sub_compactNeck S1))

end
#print axioms cdxUltra3A_compactNeckAt_sub_torus
#print axioms cdxUltra3A_compactNeckAt_isCompact
#print axioms cdxUltra3A_compactNeckAt_disj_protected
#print axioms cdxUltra3A_compactNeckUnion_isClosed
#print axioms cdxUltra3A_compactNeckUnion_eq_closure
#print axioms cdxUltra3A_compactNeckUnion_disj_protected
#print axioms cdxUltra3A_closedBodyClearResidual_isClosed
#print axioms cdxUltra3A_closedBodyClearResidual_sub_stage1Obs
#print axioms cdxUltra3A_bodyClear_fullShell_iff_closedResidual
end Poincare4DModern.Core
