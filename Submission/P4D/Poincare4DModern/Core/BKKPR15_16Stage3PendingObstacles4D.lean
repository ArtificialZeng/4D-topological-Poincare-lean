import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActiveWhitneyReciprocalClearance4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyBoundaryCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SequentialPendingCancellation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereMixedDeletion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Fixed, isolated protected guide neighborhoods for the entire selected
system. Their locally finite union over foreign pending labels is closed;
the active Whitney core is disjoint from it. These sets are selected
before any local edit, so the obstacle does not accumulate at infinity. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)

/-- Isolated compact neighborhoods of the original guides; every
other selected Whitney core avoids each neighborhood. The radius
selection is already valid over the whole locally finite family. -/
theorem Stage3SelectedMixedWhitneyFamily.exists_pending_guide_protection
    (hWhole : T.actualWholeGenericity) :
    ∃ N : D.κ → Set M, (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, N k ⊆ interior (T.N k)) ∧ LocallyFinite N ∧
      (∀ k l, k ≠ l → Disjoint ((T.framed k).wCore '' parabLens2D) (N l)) := by
  obtain ⟨N,τ,hNc,hNint,hNsub,_,hNlf,_,_,hTc,_,hTdis⟩ :=
    T.exists_isolated_guide_carriers hWhole.2.2.2
  refine ⟨N,hNc,hNint,hNsub,hNlf,?_⟩
  intro k l hne
  apply (hTdis k l hne).mono_left
  intro x hx
  obtain ⟨p,hp,rfl⟩ := hx
  apply hTc k
  exact ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],⟨rfl,rfl,hp⟩,rfl⟩

/-- A closed obstacle consisting of all the protected guides of
the foreign pending labels. -/
def stage3PendingForeignGuideObstacle (N : D.κ → Set M) (L : Set D.κ) (k : D.κ) : Set M :=
  ⋃ j : {j : D.κ // j ∈ L ∧ j ≠ k}, N j.1

theorem stage3PendingForeignGuideObstacle_closed
    {N : D.κ → Set M} (hNc : ∀ k, IsCompact (N k)) (hNlf : LocallyFinite N)
    (L : Set D.κ) (k : D.κ) :
    IsClosed (stage3PendingForeignGuideObstacle N L k) :=
  (hNlf.comp_injective Subtype.val_injective).isClosed_iUnion (fun j => (hNc j.1).isClosed)

theorem Stage3SelectedMixedWhitneyFamily.active_core_avoids_pending_obstacle
    {N : D.κ → Set M}
    (hDisj : ∀ k l, k ≠ l → Disjoint ((T.framed k).wCore '' parabLens2D) (N l))
    (L : Set D.κ) (k : D.κ) :
    Disjoint (T.coreCarrier k) (stage3PendingForeignGuideObstacle N L k) := by
  rw [Set.disjoint_left]
  intro x hx hN
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hN
  obtain ⟨p,hp,hxp⟩ := (T.mem_coreCarrier_iff k x).mp hx
  exact Set.disjoint_left.mp (hDisj k j.1 (Ne.symm j.2.2)) ⟨p,hp,hxp⟩ hj

theorem stage3PendingForeignGuideObstacle_contains
    (N : D.κ → Set M) (L : Set D.κ) {k l : D.κ} (hl : l ∈ L \ {k}) :
    N l ⊆ stage3PendingForeignGuideObstacle N L k := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⟨l,hl.1,fun h => hl.2 (Set.mem_singleton_iff.mpr h)⟩,hx⟩

/-- Source sets are unchanged during guide preparation, so both actual
cuts of the rebased pair transport to the same original set of labels.
The formula does not make any assumptions about labels already removed. -/
theorem Stage3MixedWhitneyArcs.mixedCut_eq_labelPoints
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) (i j : ι) :
    p1aMixedCut (D.pair k).disc (D.pair k).sphere i j
      ((D.pair k).discPoint true,(D.pair k).spherePoint true)
      ((D.pair k).discPoint false,(D.pair k).spherePoint false) =
      (@ite _ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) (Classical.propDecidable _) (D.labelPoints k) ∅) := by
  classical
  split_ifs with h
  · ext p
    constructor
    · rintro ⟨_,_,hp⟩
      rcases hp with hp|hp
      · exact ⟨true,hp.symm⟩
      · exact ⟨false,(Set.mem_singleton_iff.mp hp).symm⟩
    · rintro ⟨b,rfl⟩
      refine ⟨h.1.symm,h.2.symm,?_⟩
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
  · ext p
    constructor
    · rintro ⟨hi,hj,_⟩
      exact (h ⟨hi.symm,hj.symm⟩).elim
    · exact False.elim

end
#print axioms Stage3SelectedMixedWhitneyFamily.exists_pending_guide_protection
#print axioms Stage3SelectedMixedWhitneyFamily.active_core_avoids_pending_obstacle
#print axioms Stage3MixedWhitneyArcs.mixedCut_eq_labelPoints
end Poincare4DModern.Core
