import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_54_GuardedBallDetour4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_55_ConvexGuardPuncturePartition4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C1_ConvexDiscPathAndMeridianCap4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

/-- Path selection in the complement of an actual embedded convex guard.
Unlike the earlier ring-based result, the punctures may lie inside the
quarter chart: it suffices that each closed puncture disk is wholly
inside the guard or is disjoint from it. Exterior disks have independent
positive detour rooms. -/
theorem cdx24P2_path_avoiding_partitioned_guard
    (D : EmbeddedDisc2D) (hDsmall : D.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    {S : Set (Euc 2)} (hSc : IsCompact S) (hScv : Convex ℝ S)
    (hSb : S ⊆ Metric.closedBall (0 : Euc 2) (1 / 2))
    {g : ℕ} (c : Fin g → Euc 2) (r : Fin g → ℝ)
    (hr : ∀ j, 0 < r j) (hin : ∀ j, ‖c j‖ + r j < 1)
    (hgap : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (hClass : ∀ j, Metric.closedBall (c j) (r j) ⊆ D.φ '' S ∨
      Disjoint (Metric.closedBall (c j) (r j)) (D.φ '' S))
    {x y : Euc 2} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hxB : ∀ j, r j < ‖x-c j‖) (hyB : ∀ j, r j < ‖y-c j‖)
    (hxG : x ∉ D.φ '' S) (hyG : y ∉ D.φ '' S) :
    ∃ γ : C(unitInterval,Euc 2), γ 0 = x ∧ γ 1 = y ∧
      ∀ t : unitInterval, ‖γ t‖ < 1 ∧ (∀ j, r j < ‖γ t-c j‖) ∧ γ t ∉ D.φ '' S := by
  classical
  let G := D.φ '' S
  let U := OpenD2 \ G
  have hGc : IsCompact G := hSc.image_of_continuousOn
    (D.cd_φ.continuousOn.mono (hSb.trans (Metric.closedBall_subset_ball (by norm_num))))
  have hUo : IsOpen U := Metric.isOpen_ball.sdiff hGc.isClosed
  have hRing : D.φ '' Metric.closedBall (0 : Euc 2) (3/4) ⊆ OpenD2 := by
    have hsub : D.φ '' Metric.closedBall (0 : Euc 2) (3/4) ⊆ D.φ '' Metric.ball (0 : Euc 2) 2 :=
      Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3/4:ℝ) < 2))
    rw [D.maps_to] at hsub
    exact hsub.trans (hDsmall.trans (Metric.ball_subset_ball (by norm_num)))
  obtain ⟨α,hα0,hα1,hα⟩ :=
    sub24_path_avoiding_balls_and_convex_in_disc (g := 0) (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 i) D (r_box := 1/2) (r_ring := 3/4)
      (by norm_num) (by norm_num) (by norm_num) hSc hScv hSb hRing
      (fun j => Fin.elim0 j) hx hy (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) hxG hyG
  have hPath : JoinedIn U x y := by
    refine ⟨⟨α,hα0,hα1⟩,?_⟩
    intro t
    exact ⟨mem_ball_zero_iff.mpr (hα t).1,(hα t).2.2⟩
  have hBs (i : Fin g) : Metric.closedBall (c i) (r i) ⊆ OpenD2 := by
    intro z hz
    rw [mem_ball_zero_iff]
    have ht := norm_add_le (c i) (z-c i)
    rw [add_comm (c i) (z-c i),sub_add_cancel] at ht
    have hz' : ‖z-c i‖ ≤ r i := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    linarith [hin i]
  have hDisj : Pairwise fun i j => Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hi hj
    have htri := dist_triangle (c i) z (c j)
    rw [dist_comm (c i) z,dist_eq_norm (c i) (c j)] at htri
    linarith [Metric.mem_closedBall.mp hi,Metric.mem_closedBall.mp hj,hgap hij]
  let Ext := {j : Fin g // Disjoint (Metric.closedBall (c j) (r j)) G}
  let W (i : Ext) := U \ ⋃ j : {j : Fin g // j ≠ i.1}, Metric.closedBall (c j.1) (r j.1)
  have hW (i : Ext) : IsOpen (W i) :=
    hUo.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hBw (i : Ext) : Metric.closedBall (c i.1) (r i.1) ⊆ W i := by
    intro z hz
    refine ⟨⟨hBs i.1 hz,fun hg => Set.disjoint_left.mp i.2 hz hg⟩,?_⟩
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (hDisj j.2.symm) hz hj
  have hRoom (i : Ext) : ∃ R : ℝ, r i.1 < R ∧ Metric.closedBall (c i.1) R ⊆ W i := by
    obtain ⟨e,he,hE⟩ := (isCompact_closedBall (c i.1) (r i.1)).exists_thickening_subset_open (hW i) (hBw i)
    rw [thickening_closedBall he (hr i.1).le] at hE
    exact ⟨r i.1+e/2,by linarith,(Metric.closedBall_subset_ball (by linarith)).trans hE⟩
  choose R hR hRsub using hRoom
  have hRsep (i j : Ext) (hij : i ≠ j) :
      Disjoint (Metric.closedBall (c i.1) (R i)) (Metric.closedBall (c j.1) (r j.1)) := by
    rw [Set.disjoint_left]
    intro z hz hj
    exact (hRsub i hz).2 (Set.mem_iUnion.mpr ⟨⟨j.1,fun h => hij (Subtype.ext h.symm)⟩,hj⟩)
  have hP := cdx24P2_joinedIn_remove_finset_balls (Finset.univ : Finset Ext)
    (fun i => c i.1) (fun i => r i.1) R (fun i => (hr i.1).le) hR
    (fun i => (hRsub i).trans Set.sdiff_subset) hRsep hPath
    (fun i hz => (not_le_of_gt (hxB i.1)) (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz))
    (fun i hz => (not_le_of_gt (hyB i.1)) (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz))
  obtain ⟨γ,hγ⟩ := hP
  refine ⟨γ.toContinuousMap,γ.source,γ.target,fun t => ?_⟩
  have h := hγ t
  refine ⟨mem_ball_zero_iff.mp h.1.1,fun j => ?_,h.1.2⟩
  by_contra! hn
  have hb : γ t ∈ Metric.closedBall (c j) (r j) := Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])
  rcases hClass j with hsub | hdisj
  · exact h.1.2 (hsub hb)
  · exact h.2 (Set.mem_iUnion₂.mpr ⟨⟨j,hdisj⟩,Finset.mem_univ _,hb⟩)

#print axioms cdx24P2_path_avoiding_partitioned_guard
end Poincare4DModern.Core
