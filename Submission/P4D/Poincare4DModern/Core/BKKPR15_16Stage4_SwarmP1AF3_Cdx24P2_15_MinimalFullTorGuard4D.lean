import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D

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

/-- The actual union of all allowed full tori in the frozen output, not the
larger model-shell overestimate. -/
def cdx24P2AllowedFullTorUnion (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) : Set M :=
  {y | ∃ (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ)
    (ha0 : 0 < α) (ha : α ≤ 1 / 200) (hr0 : 0 < ρ) (hr : ρ ≤ α / 8),
    y ∈ (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le ha0 ha) hr0 (extra05_rho_le_32_of_le ha hr)).torusMap '' swarmFullThickTorus4D}

theorem cdx24P2_allowedFullTorUnion_sub_shell :
    cdx24P2AllowedFullTorUnion Qv hLift ⊆ s24cParTorusShellUnion Qv := by
  rintro _ ⟨l,sgn,α,ρ,ha0,ha,hr0,hr,w,hw,rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
    (extra05_abs_le_16_of_le ha0 ha) hr0 (extra05_rho_le_32_of_le ha hr)).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l,_,s24c_parTorus_subset_modelParTorusShell sgn ha0 ha hr0 hr ⟨w,hw,rfl⟩,rfl⟩

lemma cdx24P2_stage1Obs_union_guard
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (G : Set M) :
    s24cStage1Obs Qv hLift S1 G = s24cStage1Obs Qv hLift S1 ∅ ∪ G := by
  ext y
  simp only [s24cStage1Obs,s24cBaseObs,Set.mem_union,Set.mem_empty_iff_false,or_false]
  tauto

theorem cdx24P2_fullTorProtected_iff
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (G : Set M) :
    Cdx24FullTorProtected S1 G ↔
      cdx24P2AllowedFullTorUnion Qv hLift ⊆ s24cStage1Obs Qv hLift S1 ∅ ∪ G := by
  rw [← cdx24P2_stage1Obs_union_guard]
  constructor
  · intro h y hy
    obtain ⟨l,sgn,α,ρ,ha0,ha,hr0,hr,hy⟩ := hy
    exact h l sgn ha0 ha hr0 hr hy
  · intro h l sgn α ρ ha0 ha hr0 hr y hy
    exact h ⟨l,sgn,α,ρ,ha0,ha,hr0,hr,hy⟩

/-- Any closed guard giving the full-torus output is forced to contain this
closed set of exposed allowed-torus points. -/
def cdx24P2ExposedFullTorClosure (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  closure (cdx24P2AllowedFullTorUnion Qv hLift \ s24cStage1Obs Qv hLift S1 ∅)

theorem cdx24P2_exposedFullTorClosure_sub_anyGuard
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {G : Set M}
    (hc : IsClosed G) (hcover : Cdx24FullTorProtected S1 G) :
    cdx24P2ExposedFullTorClosure S1 ⊆ G := by
  apply closure_minimal _ hc
  intro y hy
  rcases (cdx24P2_fullTorProtected_iff S1 G).mp hcover hy.1 with h | h
  · exact False.elim (hy.2 h)
  · exact h

theorem cdx24P2_exposedFullTorClosure_sub_shell
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    cdx24P2ExposedFullTorClosure S1 ⊆ s24cParTorusShellUnion Qv :=
  closure_minimal (Set.sdiff_subset.trans cdx24P2_allowedFullTorUnion_sub_shell)
    (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf)

theorem cdx24P2_exposedFullTorClosure_disj_interior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    Disjoint (interior (s24cStage1Obs Qv hLift S1 ∅)) (cdx24P2ExposedFullTorClosure S1) := by
  rw [Set.disjoint_left]
  intro y hy hm
  have hc : cdx24P2ExposedFullTorClosure S1 ⊆ (interior (s24cStage1Obs Qv hLift S1 ∅))ᶜ :=
    closure_minimal (fun _ h hw => h.2 (interior_subset hw)) isOpen_interior.isClosed_compl
  exact hc hm hy

def cdx24P2MinimalFullTorGuard (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  cdx24P2ExteriorUnion S1 ∪ cdx24P2ExposedFullTorClosure S1

theorem cdx24P2_minimalFullTorGuard_protected
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    Cdx24FullTorProtected S1 (cdx24P2MinimalFullTorGuard S1) := by
  apply (cdx24P2_fullTorProtected_iff S1 _).mpr
  intro y hy
  by_cases h : y ∈ s24cStage1Obs Qv hLift S1 ∅
  · exact Or.inl h
  · exact Or.inr (Or.inr (subset_closure ⟨hy,h⟩))

/-- Precisely the remaining static contact tests for the minimal full-torus
guard. The exterior part of the guard itself has already been constructed. -/
def Cdx24P2ExposedContactsClear (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) (cdx24P2ExposedFullTorClosure S1)) ∧
  (∀ l j, ¬ S1.isParTorus l j →
    Disjoint (s24cPunctureClosedBall S1 l j) (cdx24P2ExposedFullTorClosure S1)) ∧
  (∀ l j, S1.isParTorus l j →
    Disjoint ((S1.t l).torusMap j '' cdx24Neck516Domain) (cdx24P2ExposedFullTorClosure S1))

/-- Existence of a static postselected guard giving the complete frozen
all-parameter protection is equivalent to three explicit contact tests.
The forward direction gives necessity only for this particular guard route,
not a no-go theorem for the original Sub2.4 leaf. -/
theorem cdx24P2_exists_exact_postGuard_iff
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hCL : V0Stage1ClosedLocalFillClear S1) :
    (∃ G : Set M, Cdx24P2PostGuard S1 G ∧ Cdx24FullTorProtected S1 G) ↔
      Cdx24P2ExposedContactsClear S1 := by
  constructor
  · rintro ⟨G,hG,hcov⟩
    have hsub := cdx24P2_exposedFullTorClosure_sub_anyGuard S1 hG.closed hcov
    exact ⟨fun l => (hG.retained l).mono_right hsub,
      fun l j hn => (hG.localBall l j hn).mono_right hsub,
      fun l j hp => (hG.neck l j hp).mono_right hsub⟩
  · intro h
    have hE := cdx24P2_actualExterior_postGuard S1 hSplit hKind hCL
    exact ⟨cdx24P2MinimalFullTorGuard S1, {
      closed := hE.closed.union isClosed_closure
      subShell := Set.union_subset hE.subShell (cdx24P2_exposedFullTorClosure_sub_shell hFull S1)
      retained := fun l => (hE.retained l).union_right (h.1 l)
      localBall := fun l j hn => (hE.localBall l j hn).union_right (h.2.1 l j hn)
      neck := fun l j hp => (hE.neck l j hp).union_right (h.2.2 l j hp)
      exterior := fun l j hp => (hE.exterior l j hp).trans Set.subset_union_left
    },cdx24P2_minimalFullTorGuard_protected S1⟩

end
#print axioms cdx24P2_allowedFullTorUnion_sub_shell
#print axioms cdx24P2_stage1Obs_union_guard
#print axioms cdx24P2_fullTorProtected_iff
#print axioms cdx24P2_exposedFullTorClosure_sub_anyGuard
#print axioms cdx24P2_exposedFullTorClosure_sub_shell
#print axioms cdx24P2_exposedFullTorClosure_disj_interior
#print axioms cdx24P2_minimalFullTorGuard_protected
#print axioms cdx24P2_exists_exact_postGuard_iff
end Poincare4DModern.Core
