import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_16_SelectedStaticGuardBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D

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

private theorem cdx24P2_ret_mem_obs
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    S1.B.swarmRetainedBase S1.ρ l ⊆ s24cStage1Obs Qv hLift S1 ∅ :=
  fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,cdx24P2_ret_sub_stage1 S1 l hy⟩))

private theorem cdx24P2_tor_mem_obs
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cStage1Obs Qv hLift S1 ∅ :=
  fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,cdx24P2_tor_sub_stage1 S1 l j hy⟩))

/-- Exposed-torus closure cannot contact the strict normal interior of a
retained base, including its puncture seams. The outer radial collar is
excluded by shell/collar clearance. -/
theorem cdx24P2_exposed_retained_contact_normal
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (p : StandardHandle)
    (hret : ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖)
    (hit : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ cdx24P2ExposedFullTorClosure S1) :
    ‖(p.2 : Euc 2)‖ = 1 := by
  have hux : ‖(p.1 : Euc 2)‖ < 1 := by
    by_contra h
    have he := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt h)
    have hc := cdx24_retained_outer_mem_collar S1 l p he
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (cdx24P2_exposedFullTorClosure_sub_shell hFull S1 hit)
    exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l)
      (s24cParTorusShell_sub_carrier Qv hLift m hm) (Set.image_subset_range _ _ hc)
  refine le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt fun hv => ?_)
  apply Set.disjoint_left.mp (cdx24P2_exposedFullTorClosure_disj_interior S1) ?_ hit
  by_cases hstrict : ∀ j, (S1.δ l).1 j < ‖(p.1 : Euc 2) - (S1.C l).u j‖
  · exact interior_mono (cdx24P2_ret_mem_obs S1 l)
      (cdx24_strictRetained_mem_interior S1 l p hux (mem_ball_zero_iff.mpr hv) hstrict)
  · push Not at hstrict
    obtain ⟨j,hj⟩ := hstrict
    exact interior_mono (Set.union_subset (cdx24P2_ret_mem_obs S1 l) (cdx24P2_tor_mem_obs S1 l j))
      (cdx24_seam_mem_interior_retTor S1 l j p (le_antisymm hj (hret j)) (mem_ball_zero_iff.mpr hv))

theorem cdx24P2_exposed_local_contact_normal
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) kp.Z_kept)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j)
    (p : StandardHandle)
    (hu : ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j)
    (hit : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ cdx24P2ExposedFullTorClosure S1) :
    ‖(p.2 : Euc 2)‖ = 1 := by
  refine le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt fun hv => ?_)
  apply Set.disjoint_left.mp (cdx24P2_exposedFullTorClosure_disj_interior S1) ?_ hit
  rcases lt_or_eq_of_le hu with hlt | he
  · have hL : s24cPunctureClosedBall S1 l j ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
      intro y hy
      refine Or.inr (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨j,?_⟩⟩)
      cases hk : S1.kind l j with
      | localFill => exact hy
      | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]))
    exact interior_mono hL (cdx24_localProduct_mem_interior S1 kp hProbe l j p hlt hv)
  · exact interior_mono (Set.union_subset (cdx24P2_ret_mem_obs S1 l) (cdx24P2_tor_mem_obs S1 l j))
      (cdx24_seam_mem_interior_retTor S1 l j p he (mem_ball_zero_iff.mpr hv))

theorem cdx24P2_exposed_neck_contact_normal
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ φ : BoundaryS1) (v : ClosedD2)
    (hn : torusThickMap θ.1 φ.1 v.1 ∈ cdx24Neck516Domain)
    (hit : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ cdx24P2ExposedFullTorClosure S1) :
    ‖v.1‖ = 1 := by
  have hQ : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 :=
    ((cdx24P2_neck516_iff_angular θ φ v).1 hn).1
  rcases lt_or_eq_of_le hQ with hlt | he
  · refine le_antisymm (mem_closedBall_zero_iff.mp v.2) (le_of_not_gt fun hv => ?_)
    exact Set.disjoint_left.mp (cdx24P2_exposedFullTorClosure_disj_interior S1)
      (interior_mono (cdx24P2_tor_mem_obs S1 l j)
        (cdx24_strictTorus_mem_interior S1 l j θ φ v hlt (mem_ball_zero_iff.mpr hv))) hit
  · have hbd : (θ,φ) ∈ torusPuncturedBdry := he.symm
    obtain ⟨p,hp,hret,hEq⟩ := cdx24_torus_seam_retained_preimage Qv hLift S1 l j hbd v
    have hh := cdx24P2_exposed_retained_contact_normal hFull S1 l p hret (hEq ▸ hit)
    simpa only [hp] using hh

/-- Only three normal-face contact tests remain; all strict interior and seam
contacts have been removed from the exposed closure test. -/
def Cdx24P2ExposedNormalFacesClear (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  (∀ l (p : StandardHandle), (∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖) →
    ‖(p.2 : Euc 2)‖ = 1 →
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∉ cdx24P2ExposedFullTorClosure S1) ∧
  (∀ l j, ¬ S1.isParTorus l j → ∀ p : StandardHandle,
    ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j →
    ‖(p.2 : Euc 2)‖ = 1 →
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∉ cdx24P2ExposedFullTorClosure S1) ∧
  (∀ l j, S1.isParTorus l j → ∀ (θ φ : BoundaryS1) (v : ClosedD2),
    torusThickMap θ.1 φ.1 v.1 ∈ cdx24Neck516Domain →
    ‖v.1‖ = 1 →
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ cdx24P2ExposedFullTorClosure S1)

theorem cdx24P2_exposedContactsClear_iff_normalFaces
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) kp.Z_kept) :
    Cdx24P2ExposedContactsClear S1 ↔ Cdx24P2ExposedNormalFacesClear S1 := by
  constructor
  · intro h
    exact ⟨fun l p hr _ hx => Set.disjoint_left.mp (h.1 l) ⟨_,⟨p,hr,rfl⟩,rfl⟩ hx,
      fun l j hn p hu _ hx => Set.disjoint_left.mp (h.2.1 l j hn) ⟨_,⟨p,hu,rfl⟩,rfl⟩ hx,
      fun l j hp θ φ v hN _ hx => Set.disjoint_left.mp (h.2.2 l j hp) ⟨_,hN,rfl⟩ hx⟩
  · intro h
    refine ⟨fun l => ?_,fun l j hn => ?_,fun l j hp => ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨_,⟨p,hr,rfl⟩,rfl⟩ hx
      exact h.1 l p hr (cdx24P2_exposed_retained_contact_normal hFull S1 l p hr hx) hx
    · rw [Set.disjoint_left]
      rintro _ ⟨_,⟨p,hu,rfl⟩,rfl⟩ hx
      exact h.2.1 l j hn p hu (cdx24P2_exposed_local_contact_normal S1 kp hProbe l j hn p hu hx) hx
    · rw [Set.disjoint_left]
      rintro y ⟨z,hz,he⟩ hx
      obtain ⟨⟨⟨θ,φ⟩,v⟩,_,rfl⟩ := hz.1
      rw [← he] at hx
      exact h.2.2 l j hp θ φ v hz (cdx24P2_exposed_neck_contact_normal hFull S1 l j θ φ v hz hx) hx

end
#print axioms cdx24P2_exposed_retained_contact_normal
#print axioms cdx24P2_exposed_local_contact_normal
#print axioms cdx24P2_exposed_neck_contact_normal
#print axioms cdx24P2_exposedContactsClear_iff_normalFaces
end Poincare4DModern.Core
