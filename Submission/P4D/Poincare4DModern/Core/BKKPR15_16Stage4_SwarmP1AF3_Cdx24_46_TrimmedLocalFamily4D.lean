import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_45_SmoothLocalBallChart4D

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

structure Cdx24TrimmedLocalData (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) where
  ball : Set M
  hCompact : IsCompact ball
  hSub : ball ⊆ s24cPunctureClosedBall S1 l j
  hCenter : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j,0)) ∈ ball
  hTor : ¬ S1.isParTorus l j → (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ ball
  hBlockers : ¬ S1.isParTorus l j → Disjoint ball (cdx24LocalTrimBlockers S1 l j)
  hChart : ¬ S1.isParTorus l j → ∃ (U : Set Euc4) (Φ : Euc4 → M),
    IsOpen U ∧ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ U ∧
    (∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧ Set.InjOn Φ U ∧
    Φ (euc2ProdToEuc4 ((S1.C l).u j,0)) =
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j,0)) ∧
    let R := euc2ProdToEuc4 '' (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ
      Metric.closedBall (0 : Euc 2) 1)
    R ⊆ U ∧ Φ '' R = ball

abbrev Cdx24TrimmedLocalFamily (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :=
  ∀ l j, Cdx24TrimmedLocalData S1 l j

namespace Cdx24TrimmedLocalFamily
variable {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (T : Cdx24TrimmedLocalFamily S1)

def atLabel (l : Qv.Q.S.κ) : Set M :=
  ⋃ j : {j : Fin (S1.C l).g // ¬ S1.isParTorus l j}, (T l j.1).ball

def union : Set M := ⋃ l, T.atLabel l

lemma atLabel_sub (l : Qv.Q.S.κ) : T.atLabel l ⊆ s24cLocalFillAt S1 l := by
  rintro y hy
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨j.1,?_⟩
  cases hk : S1.kind l j.1 with
  | parallelTorus =>
    exact False.elim (j.2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]))
  | localFill => exact (T l j.1).hSub hj

lemma union_sub : T.union ⊆ s24cLocalFillUnion S1 :=
  Set.iUnion_mono (T.atLabel_sub)

lemma atLabel_compact (l : Qv.Q.S.κ) : IsCompact (T.atLabel l) :=
  isCompact_iUnion fun j => (T l j.1).hCompact

lemma union_closed : IsClosed T.union :=
  ((s24cLocalFillAt_lf S1).subset T.atLabel_sub).isClosed_iUnion (fun l => (T.atLabel_compact l).isClosed)

/-- The trimmed obstacle has no foreign Stage-1 body contacts, even when the
original closed local-fill balls have boundary tangencies. -/
lemma atLabel_disj_foreign (l k : Qv.Q.S.κ) (hne : k ≠ l) :
    Disjoint (T.atLabel l) (S1.T k).stage.toThickened.thickening := by
  refine disjoint_iUnion_left.mpr fun j => ((T l j.1).hBlockers j.2).mono_right ?_
  intro y hy
  exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨k,hne⟩,hy⟩))

lemma union_disj_parallel (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j) :
    Disjoint T.union ((S1.t l).torusMap j '' modelPuncturedTorus4D) := by
  refine disjoint_iUnion_left.mpr fun k => ?_
  by_cases hkl : k = l
  · subst k
    refine disjoint_iUnion_left.mpr fun i => ((T l i.1).hBlockers i.2).mono_right ?_
    intro y hy
    have hj : j ≠ i.1 := fun h => i.2 (h ▸ hp)
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hy⟩))
  · refine (T.atLabel_disj_foreign k l (Ne.symm hkl)).mono_right ?_
    intro y hy; rw [S1.stage1_thickening_eq l]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j,hy⟩)

lemma union_inter_ret_sub (l : Qv.Q.S.κ) :
    T.union ∩ S1.B.swarmRetainedBase S1.ρ l ⊆ T.atLabel l := by
  rintro y ⟨hy,hr⟩
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  by_cases he : k = l
  · exact he ▸ hk
  · have ht : y ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inl hr
    exact False.elim (Set.disjoint_left.mp (T.atLabel_disj_foreign k l (Ne.symm he)) hk ht)

lemma torus_sub_union (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j) :
    (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ T.union :=
  fun _y hy => Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨⟨j,hn⟩,(T l j).hTor hn hy⟩⟩

end Cdx24TrimmedLocalFamily

theorem cdx24_exists_trimmedLocalFamily
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept) :
    Nonempty (Cdx24TrimmedLocalFamily S1) := by
  have hOne : ∀ l j, Nonempty (Cdx24TrimmedLocalData S1 l j) := by
    intro l j
    let R := euc2ProdToEuc4 '' (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ
      Metric.closedBall (0 : Euc 2) 1)
    have hRctr : euc2ProdToEuc4 ((S1.C l).u j,0) ∈ R :=
      ⟨_,⟨Metric.mem_closedBall_self ((S1.C l).size_pos (S1.δ l) j).le,
        mem_closedBall_self zero_le_one⟩,rfl⟩
    by_cases hp : S1.isParTorus l j
    · refine ⟨⟨s24cPunctureClosedBall S1 l j,s24cPunctureClosedBall_isCompact S1 l j,
        Set.Subset.rfl,?_,fun h => False.elim (h hp),fun h => False.elim (h hp),fun h => False.elim (h hp)⟩⟩
      let p : StandardHandle :=
        (⟨(S1.C l).u j,mem_closedBall_zero_iff.mpr
          (by linarith [(S1.C l).size_pos (S1.δ l) j,(S1.C l).size_in (S1.δ l) j])⟩,
         ⟨0,mem_closedBall_self zero_le_one⟩)
      exact ⟨_,⟨p,by simpa [p] using ((S1.C l).size_pos (S1.δ l) j).le,rfl⟩,rfl⟩
    · obtain ⟨U,Φ,hU,hΦc,hΦb,hΦi,hctr,hRU,hTor,hsub,hBlock⟩ :=
        cdx24_exists_smoothTrimmedLocalBall_chart S1 kp hProbe l j hp
      have hRc : IsCompact R := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
        euc2ProdToEuc4CLM.continuous
      refine ⟨⟨Φ '' R,hRc.image_of_continuousOn (hΦc.continuousOn.mono hRU),hsub,
        ?_,fun _ => hTor,fun _ => hBlock,fun _ => ⟨U,Φ,hU,hΦc,hΦb,hΦi,hctr,hRU,rfl⟩⟩⟩
      exact ⟨_,hRctr,hctr⟩
  exact ⟨fun l j => Classical.choice (hOne l j)⟩

/-- The existing local Step-C push-off engine applies directly to the new
smooth charted obstacle, preserving every closed disjoint guard. -/
theorem cdx24_clear_trimmedLocalBall_one
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j)
    {K_avoid U_shell : Set M} (hK : IsClosed K_avoid) (hU : IsOpen U_shell)
    (hBa : Disjoint (T l j).ball K_avoid) (hBs : (T l j).ball ⊆ U_shell)
    {f : Euc 2 → M} (hf_c : ContinuousOn f parabLens2D)
    (hf_d : Disjoint (f '' parabLens2D) K_avoid)
    (hf_s : f '' parabLens2D ⊆ U_shell)
    (hf_b : Disjoint (f '' parabLensBdry2D) (T l j).ball)
    (hf_ctr : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j,0)) ∉ f '' parabLens2D) :
    ∃ f' : Euc 2 → M, ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ (T l j).ball) ∧ f' '' parabLens2D ⊆ U_shell := by
  obtain ⟨U,Φ,hUo,hΦc,hΦb,hΦi,hctr,hRU,heq⟩ := (T l j).hChart hn
  obtain ⟨_,f',_,hc,hb,hd,hs,_⟩ :=
    s24c_clear_localFill_ball_one hUo hΦc hΦb ((S1.C l).size_pos (S1.δ l) j)
      hRU (hΦi.mono hRU) hK hU (heq.symm ▸ hBa) (heq.symm ▸ hBs)
      hf_c hf_d hf_s (heq.symm ▸ hf_b) (hctr.symm ▸ hf_ctr)
  exact ⟨f',hc,hb,heq ▸ hd,hs⟩

end
#print axioms Cdx24TrimmedLocalFamily.atLabel_sub
#print axioms Cdx24TrimmedLocalFamily.union_sub
#print axioms Cdx24TrimmedLocalFamily.atLabel_compact
#print axioms Cdx24TrimmedLocalFamily.union_closed
#print axioms Cdx24TrimmedLocalFamily.atLabel_disj_foreign
#print axioms Cdx24TrimmedLocalFamily.union_disj_parallel
#print axioms Cdx24TrimmedLocalFamily.union_inter_ret_sub
#print axioms Cdx24TrimmedLocalFamily.torus_sub_union
#print axioms cdx24_exists_trimmedLocalFamily
#print axioms cdx24_clear_trimmedLocalBall_one
end Poincare4DModern.Core
