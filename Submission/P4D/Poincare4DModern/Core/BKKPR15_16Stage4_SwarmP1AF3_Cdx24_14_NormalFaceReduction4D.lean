import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_13_MovedCapProtection4D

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
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The side of a local puncture where the normal coordinate is on the unit sphere,
but the radial coordinate remains strictly inside the puncture. -/
def cdx24LocalNormalFace
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Set M :=
  (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
    ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ ‖(p.2 : Euc 2)‖ = 1})

/-- The entire radial seam, including its normal boundary, belongs to the retained base. -/
theorem cdx24_local_seam_sub_retained
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) ⊆
      S1.B.swarmRetainedBase S1.ρ l := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨_, ⟨p, ?_, rfl⟩, rfl⟩
  change ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j at hp
  intro j'
  change (S1.δ l).1 j' ≤ ‖(p.1 : Euc 2) - (S1.C l).u j'‖
  by_cases hj : j = j'
  · subst j'; exact hp.ge
  · have hgap := (S1.C l).size_gap (S1.δ l) hj
    dsimp only at hgap
    have htri : ‖(S1.C l).u j - (S1.C l).u j'‖ ≤
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ + ‖(p.1 : Euc 2) - (S1.C l).u j'‖ := by
      calc
        _ = ‖-((p.1 : Euc 2) - (S1.C l).u j) + ((p.1 : Euc 2) - (S1.C l).u j')‖ := by
          congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_neg])
    linarith

/-- Distinct radial seams can never meet, even at normal boundary points. -/
theorem cdx24_local_seam_disj_other_torus
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j j' : Fin (S1.C l).g) (hne : j ≠ j') :
    Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}))
      ((S1.t l).torusMap j' '' modelPuncturedTorus4D) := by
  rw [Set.disjoint_left]
  intro y hy ht
  have hr := cdx24_local_seam_sub_retained S1 l j hy
  have hi : y ∈ S1.B.swarmRetainedBase S1.ρ l ∩ (S1.t l).torusMap j' '' modelPuncturedTorus4D :=
    ⟨hr, ht⟩
  change y ∈ ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ∀ i, (S1.δ l).1 i ≤ ‖(p.1 : Euc 2) - (S1.C l).u i‖})) ∩
      (S1.t l).torusMap j' '' modelPuncturedTorus4D at hi
  rw [(S1.t l).hbase_inter_torus j'] at hi
  rcases hy with ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
  rcases hi with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
  change ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j at hp
  change ‖(q.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j' at hq
  have hpr : handleToEuc4 p ∈ handleToEuc4 '' {p : StandardHandle |
      ∀ i, (S1.δ l).1 i ≤ ‖(p.1 : Euc 2) - (S1.C l).u i‖} := by
    refine ⟨p, ?_, rfl⟩
    intro i
    by_cases he : j = i
    · subst i; exact hp.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) he
      have htri := norm_add_le ((S1.C l).u j - (p.1 : Euc 2)) ((p.1 : Euc 2) - (S1.C l).u i)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C l).u j) (p.1 : Euc 2)] at htri
      linarith
  have hqr : handleToEuc4 q ∈ handleToEuc4 '' {p : StandardHandle |
      ∀ i, (S1.δ l).1 i ≤ ‖(p.1 : Euc 2) - (S1.C l).u i‖} := by
    refine ⟨q, ?_, rfl⟩
    intro i
    by_cases he : j' = i
    · subst i; exact hq.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) he
      have htri := norm_add_le ((S1.C l).u j' - (q.1 : Euc 2)) ((q.1 : Euc 2) - (S1.C l).u i)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C l).u j') (q.1 : Euc 2)] at htri
      linarith
  have he := isEmbedding_handleToEuc4.injective
    (((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1 hpr hqr (hpEq.trans hqEq.symm))
  subst q
  have hgap := (S1.C l).size_gap (S1.δ l) hne
  dsimp only at hgap
  have htri := norm_add_le ((S1.C l).u j - (p.1 : Euc 2)) ((p.1 : Euc 2) - (S1.C l).u j')
  rw [sub_add_sub_cancel, norm_sub_rev ((S1.C l).u j) (p.1 : Euc 2)] at htri
  linarith

/-- With the native open-local-fill and radial-seam properties, the three remaining closed-local
clearance requirements are equivalent to three normal-face clearances. -/
theorem cdx24_closedLocalFill_of_normalFace
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (hRet : ∀ l j, ¬ S1.isParTorus l j →
      Disjoint (cdx24LocalNormalFace S1 l j) (S1.B.swarmRetainedBase S1.ρ l))
    (hForeign : ∀ l j m, ¬ S1.isParTorus l j → m ≠ l →
      Disjoint (cdx24LocalNormalFace S1 l j) (S1.T m).stage.toThickened.thickening)
    (hPar : ∀ l j j', ¬ S1.isParTorus l j → S1.isParTorus l j' →
      Disjoint (cdx24LocalNormalFace S1 l j) ((S1.t l).torusMap j' '' modelPuncturedTorus4D)) :
    V0Stage1ClosedLocalFillClear S1 := by
  refine ⟨fun l j _ => kp.hLoc_chart S1 hProbe l j, kp.hLoc_pw S1 hProbe, ?_, ?_, ?_⟩
  · intro l j hn
    have hside := hRet l j hn
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill V fill ht hlocal _ _ _ _ =>
      rw [Set.disjoint_left]
      rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hy
      by_cases hv : (p.2 : Euc 2) ∈ OpenD2
      · exact Set.disjoint_left.mp hlocal ⟨_, ⟨p, ⟨hp, hv⟩, rfl⟩, rfl⟩ hy
      · have hnorm : ‖(p.2 : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt (fun h => hv (mem_ball_zero_iff.mpr h)))
        exact Set.disjoint_left.mp hside ⟨_, ⟨p, ⟨hp, hnorm⟩, rfl⟩, rfl⟩ hy
  · intro l j m hn hml
    have hside := hForeign l j m hn hml
    have hopen := S1.localFill_disj_foreign_stage1 l m hml.symm j
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hopen
      rw [Set.disjoint_left]
      rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hy
      change ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j at hp
      rcases lt_or_eq_of_le hp with hlt | heq
      · by_cases hv : (p.2 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp hopen ⟨_, ⟨p, ⟨hlt, hv⟩, rfl⟩, rfl⟩ ((S1.stage1_thickening_eq m) ▸ hy)
        · have hnorm : ‖(p.2 : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt (fun h => hv (mem_ball_zero_iff.mpr h)))
          exact Set.disjoint_left.mp hside ⟨_, ⟨p, ⟨hlt, hnorm⟩, rfl⟩, rfl⟩ hy
      · have hr := cdx24_local_seam_sub_retained S1 l j ⟨_, ⟨p, heq, rfl⟩, rfl⟩
        have hmem : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
            (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]
          exact Or.inl hr
        exact Set.disjoint_left.mp (S1.stage1_pw hml.symm) hmem hy
  · intro l j j' hn hpar
    have hne : j ≠ j' := fun h => hn (h ▸ hpar)
    have hside := hPar l j j' hn hpar
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill V fill ht hlocal hother _ _ _ =>
      rw [Set.disjoint_left]
      rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hy
      change ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j at hp
      rcases lt_or_eq_of_le hp with hlt | heq
      · by_cases hv : (p.2 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hother j' hne.symm) ⟨_, ⟨p, ⟨hlt, hv⟩, rfl⟩, rfl⟩ hy
        · have hnorm : ‖(p.2 : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt (fun h => hv (mem_ball_zero_iff.mpr h)))
          exact Set.disjoint_left.mp hside ⟨_, ⟨p, ⟨hlt, hnorm⟩, rfl⟩, rfl⟩ hy
      · exact Set.disjoint_left.mp (cdx24_local_seam_disj_other_torus S1 l j j' hne)
          ⟨_, ⟨p, heq, rfl⟩, rfl⟩ hy

end
#print axioms cdx24_local_seam_sub_retained
#print axioms cdx24_local_seam_disj_other_torus
#print axioms cdx24_closedLocalFill_of_normalFace
end Poincare4DModern.Core
