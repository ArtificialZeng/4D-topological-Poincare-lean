import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D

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

lemma cdx24_seam_mem_interior_retTor
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j)
    (hv : (p.2 : Euc 2) ∈ OpenD2) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ interior
      (S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) := by
  obtain ⟨W, hWo, hpW, hsub⟩ := (S1.t l).hseam_open j p hp hv
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (hWo.mem_nhds hpW) (hsub.trans ?_)
  rintro y ((⟨z, ⟨q, hq, rfl⟩, hz⟩ | ht) | hs)
  · exact Or.inl ⟨handleToEuc4 q, ⟨q, fun i => (hq.2 i).le, rfl⟩, hz⟩
  · exact Or.inr (Set.image_mono cdx24_modelTorusInt_sub ht)
  · exact Or.inl (cdx24_local_seam_sub_retained S1 l j
      (Set.image_mono (Set.image_mono Set.inter_subset_left) hs))

/-- Any point with outer radial coordinate belongs to the fixed outer collar,
regardless of the thinning. -/
lemma cdx24_retained_outer_mem_collar
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ = 1) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
      (Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf := by
  let q : outerCollarAnnulus :=
    ⟨(⟨(1/2 : ℝ) • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr (by rw [norm_smul, hp]; norm_num)⟩, p.2),
      by change (1/4 : ℝ) ≤ ‖(1/2 : ℝ) • (p.1 : Euc 2)‖; rw [norm_smul, hp]; norm_num⟩
  have hq : ‖(q.1.1 : Euc 2)‖ = 1 / 2 := by
    change ‖(1/2 : ℝ) • (p.1 : Euc 2)‖ = 1 / 2
    rw [norm_smul, hp]; norm_num
  refine ⟨q, hq.ge, ?_⟩
  rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 q hq.le]
  congr 1
  change euc2ProdToEuc4 ((2 : ℝ) • ((1/2 : ℝ) • (p.1 : Euc 2)), p.2.1) =
    euc2ProdToEuc4 (p.1.1, p.2.1)
  rw [smul_smul, show (2:ℝ)*(1/2)=1 by norm_num, one_smul]

lemma cdx24_localOpen_disj_retTor
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (hne : (⟨l,i⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨k,j⟩) :
    Disjoint (cdx24LocalOpenBall S1 l i)
      (S1.B.swarmRetainedBase S1.ρ k ∪ (S1.t k).torusMap j '' modelPuncturedTorus4D) := by
  by_cases hk : k = l
  · subst k
    have hij : j ≠ i := fun h => hne (by subst j; rfl)
    cases he : S1.kind l i with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]))
    | localFill _ _ _ hr ho _ _ _ => exact hr.union_right (ho j hij)
  · have h := S1.localFill_disj_foreign_stage1 l k (Ne.symm hk) i
    cases he : S1.kind l i with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]))
    | localFill =>
      rw [he] at h
      exact h.mono_right (Set.union_subset_union_right _
        (subset_iUnion (fun j => (S1.t k).torusMap j '' modelPuncturedTorus4D) j))

/-- Contact at the same radial seam is impossible even at normal boundary
points: the kept-base probe supplies injectivity on the entire local ball. -/
lemma cdx24_normalFace_disj_ownSeam
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint (cdx24LocalNormalFace S1 l j)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j})) := by
  obtain ⟨U, _, hU, _, _, hInj⟩ := kp.hLoc_chart S1 hProbe l j
  rw [Set.disjoint_left]
  rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, he⟩
  have hm (v : StandardHandle) (hv : ‖(v.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j) :
      handleToEuc4 v ∈ U :=
    hU ⟨(v.1.1, v.2.1), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hv, v.2.2⟩, rfl⟩
  have heq := isEmbedding_handleToEuc4.injective (hInj (hm p hp.1.le) (hm q hq.le) he.symm)
  subst q
  exact hp.1.ne hq

/-- Every retained-base contact with a local normal face has its retained
preimage at the *normal boundary*; all radial seams with strict normal
coordinate are excluded by the native seam-open property. -/
theorem cdx24_localFace_retContact_normalBoundary
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (p : StandardHandle)
    (hret : ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖)
    (hit : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ cdx24LocalNormalFace S1 l i) :
    ‖(p.2 : Euc 2)‖ = 1 := by
  have hu : ‖(p.1 : Euc 2)‖ < 1 := by
    by_contra h
    have he := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt h)
    have hc := cdx24_retained_outer_mem_collar S1 k p he
    rcases hit with ⟨_, ⟨q, hq, rfl⟩, heq⟩
    rw [← heq] at hc
    by_cases hk : k = l
    · subst k
      have hq1 : ‖(q.1 : Euc 2)‖ < 1 := by
        have htri := norm_add_le ((q.1 : Euc 2) - (S1.C l).u i) ((S1.C l).u i)
        rw [sub_add_cancel] at htri
        linarith [hq.1, (S1.C l).size_in (S1.δ l) i]
      exact ((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).1 q hq1 hc
    · exact ((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 k
        (Ne.symm hk) q (Set.image_subset_range _ _ hc)
  by_cases hstrict : ∀ j, (S1.δ k).1 j < ‖(p.1 : Euc 2) - (S1.C k).u j‖
  · exact cdx24_localBall_contact_strictRetained_normalBoundary S1 l i hn k p hu hstrict
      (cdx24_normalFace_sub_closedBall S1 l i hit)
  · push Not at hstrict
    obtain ⟨j, hj⟩ := hstrict
    have hjEq := le_antisymm hj (hret j)
    by_cases hne : (⟨l,i⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) = ⟨k,j⟩
    · have hk : l = k := congrArg Sigma.fst hne
      subst k
      have hij : i = j := eq_of_heq (Sigma.mk.inj hne).2
      subst j
      exact False.elim (Set.disjoint_left.mp (cdx24_normalFace_disj_ownSeam S1 kp hProbe l i)
        hit ⟨_, ⟨p, hjEq, rfl⟩, rfl⟩)
    · refine le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt fun hv => ?_)
      exact Set.disjoint_left.mp
        (cdx24_closedLocal_disj_interior_of_open_disj S1 l i (cdx24_localOpen_disj_retTor S1 l i hn k j hne))
        (cdx24_normalFace_sub_closedBall S1 l i hit)
        (cdx24_seam_mem_interior_retTor S1 k j p hjEq (mem_ball_zero_iff.mpr hv))

end
#print axioms cdx24_seam_mem_interior_retTor
#print axioms cdx24_retained_outer_mem_collar
#print axioms cdx24_localOpen_disj_retTor
#print axioms cdx24_normalFace_disj_ownSeam
#print axioms cdx24_localFace_retContact_normalBoundary
end Poincare4DModern.Core
