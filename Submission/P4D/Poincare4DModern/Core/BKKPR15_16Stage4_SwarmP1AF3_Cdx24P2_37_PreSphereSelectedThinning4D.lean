import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_35_SelectedConvexProtectedHandoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01B_PreStage1Round1Spheres4D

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
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}

/-- The entire maximum-radius puncture domain is disjoint from every
preselected sphere on the unthinned core. This uses the actual strict
hit-radius clause, not merely clearance of the puncture center. -/
theorem cdx24P2_preSphere_maxPuncture_core_clear
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (k : Qv.Q.S.κ) :
    Disjoint
      ((Qv.Q.S.whitney k).core '' {x : ClosedD2 |
        ∃ j : Fin (SwarmV5.swarmS1Choice Qv k).g,
          ‖(x : Euc 2) - (SwarmV5.swarmS1Choice Qv k).u j‖ ≤
            (SwarmV5.swarmS1Choice Qv k).radiusMax j})
      (⋃ m, Set.range (sph m).sphere.core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨j,hj⟩, rfl⟩ hy
  obtain ⟨m,⟨y,hy⟩⟩ := Set.mem_iUnion.mp hy
  by_cases hmk : m = k
  · subst m
    have hy' := (sph k).hit_unique y ⟨x,hy.symm⟩
    have he : (Qv.Q.S.whitney k).core (sph k).x_hit = (Qv.Q.S.whitney k).core x := by
      rw [← (sph k).hit_eq, ← hy',hy]
    let C := SwarmV5.swarmS1Choice Qv k
    let δ : C.Sizes := ⟨C.radiusMax,fun j => ⟨C.radiusMax_pos j,le_rfl⟩⟩
    have hx := C.retained_core δ (sph k).x_hit k x
      (fun j => ((sph k).x_hit_radMax j).le) he
    have hx' : (sph k).x_hit = x := congrArg Prod.snd hx
    exact (not_le_of_gt ((sph k).x_hit_radMax j)) (hx' ▸ hj)
  · exact Set.disjoint_left.mp ((sph m).clear_foreignWhit k hmk)
      ⟨y,hy⟩ ⟨x,rfl⟩

/-- Uniform thinning bounds, protecting every normal fibre of every
maximum-radius puncture and every normal fibre from foreign spheres.
The same bounds protect Stage-1 local fills regardless of the eventual
puncture sizes selected by the native construction. -/
theorem cdx24P2_preSphere_selected_base_bounds
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (k : Qv.Q.S.κ) :
    ∃ a_min ρ_cap : ℝ, a_min < 1/2 ∧ 0 < ρ_cap ∧
      ∀ a ρ : ℝ, a_min ≤ a → a < 1/2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
      (∀ p : StandardHandle,
        (∃ j : Fin (SwarmV5.swarmS1Choice Qv k).g,
          ‖(p.1 : Euc 2) - (SwarmV5.swarmS1Choice Qv k).u j‖ ≤
            (SwarmV5.swarmS1Choice Qv k).radiusMax j) →
        (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∉
          ⋃ m, Set.range (sph m).sphere.core) ∧
      (∀ p : StandardHandle, ∀ m, m ≠ k →
        (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∉
          Set.range (sph m).sphere.core) := by
  let A : Set ClosedD2 := ⋃ j : Fin (SwarmV5.swarmS1Choice Qv k).g,
    Subtype.val ⁻¹' Metric.closedBall ((SwarmV5.swarmS1Choice Qv k).u j)
      ((SwarmV5.swarmS1Choice Qv k).radiusMax j)
  let Z : Set M := ⋃ m, Set.range (sph m).sphere.core
  let Zf : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (sph m.1).sphere.core
  have hA : IsClosed A := isClosed_iUnion_of_finite fun j =>
    isClosed_closedBall.preimage continuous_subtype_val
  have hZ : IsClosed Z := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph
  have hZf : IsClosed Zf :=
    ((sub24Prot_preSphereCore_lf Qv hLift hFull oc sph).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (isCompact_range (sph m.1).sphere.core.continuous).isClosed
  have hZf_sub : Zf ⊆ Z := by
    intro x hx
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨m.1,hm⟩
  have hAc : Disjoint ((Qv.Q.S.whitney k).core '' A) Z := by
    apply (cdx24P2_preSphere_maxPuncture_core_clear sph k).mono_left
    apply Set.image_mono
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact ⟨j,by simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hj⟩
  have hZc : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z :=
    disjoint_iUnion_right.mpr fun m => ((sph m).clear_outerCollar k).symm
  have hZfw : Disjoint ((Qv.Q.S.whitney k).core '' Set.univ) Zf := by
    rw [Set.image_univ]
    exact disjoint_iUnion_right.mpr fun m => ((sph m.1).clear_foreignWhit k m.2).symm
  obtain ⟨a₁,ρ₁,ha₁,hρ₁,hAvoid₁⟩ :=
    cdx24P2_exists_band_and_thin_avoids_on_closed Qv k hA hZ hAc hZc
  obtain ⟨a₂,ρ₂,ha₂,hρ₂,hAvoid₂⟩ :=
    cdx24P2_exists_band_and_thin_avoids_on_closed Qv k isClosed_univ hZf hZfw
      (hZc.mono_right hZf_sub)
  refine ⟨max a₁ a₂,min ρ₁ ρ₂,max_lt ha₁ ha₂,lt_min hρ₁ hρ₂,?_⟩
  intro a ρ ha ha_half hρ hρ_le hρ_one
  constructor
  · intro p ⟨j,hj⟩
    apply Set.disjoint_left.mp
      (hAvoid₁ a ρ ((le_max_left _ _).trans ha) ha_half hρ
        (hρ_le.trans (min_le_left _ _)) hρ_one)
    refine ⟨_,⟨p,Set.mem_iUnion.mpr ⟨j,?_⟩,rfl⟩,rfl⟩
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm] using hj
  · intro p m hmk hm
    exact Set.disjoint_left.mp
      (hAvoid₂ a ρ ((le_max_right _ _).trans ha) ha_half hρ
        (hρ_le.trans (min_le_right _ _)) hρ_one)
      ⟨_,⟨p,Set.mem_univ _,rfl⟩,rfl⟩ (Set.mem_iUnion.mpr ⟨⟨m,hmk⟩,hm⟩)

end
#print axioms cdx24P2_preSphere_maxPuncture_core_clear
#print axioms cdx24P2_preSphere_selected_base_bounds
end Poincare4DModern.Core
