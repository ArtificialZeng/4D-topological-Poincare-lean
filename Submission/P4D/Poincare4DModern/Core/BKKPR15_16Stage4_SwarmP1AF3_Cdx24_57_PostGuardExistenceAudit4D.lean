import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D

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

def cdx24ParallelExteriorUnion
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ c : SwarmV5.SwarmStage1ParPunctureIdx S1,
    (S1.t c.1).torusMap c.2.1 '' (modelPuncturedTorus4D \ cdx24Neck516Domain)

theorem cdx24_parallelExteriorUnion_sub_fullPar
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1) :
    cdx24ParallelExteriorUnion S1 ⊆ cdx24FullParUnion Qv := by
  intro y hy
  obtain ⟨⟨l,j,hp⟩,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
  have hs := hSplit l j
  have hd := hKind l j
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hp
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hs hd
    obtain ⟨_,_,_,hKn⟩ := hs
    have hno : ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16) :=
      fun h => hz.2 ⟨hz.1,h⟩
    obtain ⟨w,hw,he⟩ := (hKn z hz.1).2 hno
    rw [(SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap_eq] at he
    exact Set.mem_iUnion.mpr ⟨m,_,⟨sgn,α,ρ,hd.1,hd.2.1,hρ0,hd.2.2.1,w,hw,rfl⟩,he⟩

/-- The least closed guard for the other lane's static specification must
also contain every actual high-angle exterior. -/
def cdx24LeastStaticPostGuard
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  closure (cdx24LeastPostGuard S1 ∪ cdx24ParallelExteriorUnion S1)

theorem cdx24_leastStaticPostGuard_spec
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1) :
    IsClosed (cdx24LeastStaticPostGuard S1) ∧
      cdx24LeastStaticPostGuard S1 ⊆ cdx24ExactClosedParGuardUnion Qv ∧
      Cdx24FullTorProtected S1 (cdx24LeastStaticPostGuard S1) ∧
      ∀ {K_par : Set M}, Cdx24P2PostGuard S1 K_par → Cdx24FullTorProtected S1 K_par →
        cdx24LeastStaticPostGuard S1 ⊆ K_par := by
  have hLeast := cdx24_leastPostGuard_spec hFull S1
  have hExt := cdx24_parallelExteriorUnion_sub_fullPar S1 hKind hSplit
  refine ⟨isClosed_closure,closure_minimal (Set.union_subset hLeast.2.1
    (hExt.trans cdx24_fullParUnion_sub_exactClosed)) (cdx24_exactClosedParGuardUnion_isClosed hFull),?_,?_⟩
  · intro l sgn α ρ hα0 hα hρ0 hρ y hy
    have h := hLeast.2.2.1 l sgn hα0 hα hρ0 hρ hy
    rw [cdx24_stage1Obs_eq_empty_union] at h ⊢
    exact h.imp_right (fun hp => subset_closure (Or.inl hp))
  · intro K_par h hCover
    apply closure_minimal _ h.closed
    apply Set.union_subset (hLeast.2.2.2 h.closed hCover)
    intro y hy
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hy
    exact h.exterior c.1 c.2.1 c.2.2 hc

/-- Exact existence test for the static postguard API. No closed guard can
improve on this candidate's three residual disjointness conditions. -/
theorem cdx24_staticPostGuard_exists_iff
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1) :
    (∃ K_par : Set M, Cdx24P2PostGuard S1 K_par ∧ Cdx24FullTorProtected S1 K_par) ↔
      (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) (cdx24LeastStaticPostGuard S1)) ∧
      (∀ l j, ¬ S1.isParTorus l j → Disjoint (s24cPunctureClosedBall S1 l j) (cdx24LeastStaticPostGuard S1)) ∧
      (∀ l j, S1.isParTorus l j →
        Disjoint ((S1.t l).torusMap j '' cdx24Neck516Domain) (cdx24LeastStaticPostGuard S1)) := by
  have h := cdx24_leastStaticPostGuard_spec hFull S1 hKind hSplit
  constructor
  · rintro ⟨K_par,hK,hCover⟩
    have hSub := h.2.2.2 hK hCover
    exact ⟨fun l => (hK.retained l).mono_right hSub,
      fun l j hn => (hK.localBall l j hn).mono_right hSub,
      fun l j hp => (hK.neck l j hp).mono_right hSub⟩
  · rintro ⟨hRet,hLoc,hNeck⟩
    refine ⟨cdx24LeastStaticPostGuard S1,⟨h.1,
      h.2.1.trans (cdx24_exactClosedParGuardUnion_sub_narrow.trans (s24cNarrowParShellClUnion_sub_shell Qv)),
      hRet,hLoc,hNeck,?_⟩,h.2.2.1⟩
    intro l j hp y hy
    exact subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨⟨l,j,hp⟩,hy⟩))

/-- A contact of the minimal guard with the retained base is a genuine
nonexistence certificate for the static postguard interface. It does not
refute the frozen cap-restoration statement. -/
theorem cdx24_no_staticPostGuard_of_retained_contact
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    {y : M} (hy : y ∈ S1.B.swarmRetainedBase S1.ρ l)
    (hlim : y ∈ cdx24LeastPostGuard S1) :
    ¬ ∃ K_par : Set M, Cdx24P2PostGuard S1 K_par ∧ Cdx24FullTorProtected S1 K_par := by
  rintro ⟨K_par,h,hCover⟩
  exact Set.disjoint_left.mp (h.retained l) hy ((cdx24_leastPostGuard_spec hFull S1).2.2.2 h.closed hCover hlim)

end
#print axioms cdx24_parallelExteriorUnion_sub_fullPar
#print axioms cdx24_leastStaticPostGuard_spec
#print axioms cdx24_staticPostGuard_exists_iff
#print axioms cdx24_no_staticPostGuard_of_retained_contact
end Poincare4DModern.Core
