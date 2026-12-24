import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_48_TrimmedRawFamily4D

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
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- Strict radial interior of a retained base cannot meet a torus in the
same Stage-1 label, by the exact native intersection and injectivity. -/
lemma cdx24_strictRetained_not_mem_torus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (p : StandardHandle)
    (hret : ∀ m, (S1.δ l).1 m < ‖(p.1 : Euc 2) - (S1.C l).u m‖) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro htor
  have hy : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
      (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ∀ i, (S1.δ l).1 i ≤ ‖(p.1 : Euc 2) - (S1.C l).u i‖}) ∩
      (S1.t l).torusMap j '' modelPuncturedTorus4D :=
    ⟨⟨_,⟨p,fun m => (hret m).le,rfl⟩,rfl⟩,htor⟩
  rw [(S1.t l).hbase_inter_torus j] at hy
  obtain ⟨_,⟨q,hq,rfl⟩,hEq⟩ := hy
  have hq_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(q.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases he : m = j
    · subst m; exact hq.ge
    · have ht := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - q.1.1)
      rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - q.1.1) = q.1.1 - (S1.C l).u m by abel,
        norm_sub_rev ((S1.C l).u j) q.1.1,hq] at ht
      linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm he)]
  have hz := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1 ⟨q,hq_ret,rfl⟩
    ⟨p,fun m => (hret m).le,rfl⟩ hEq
  have heq := isEmbedding_handleToEuc4.injective hz
  subst q
  exact (hret j).ne hq.symm

/-- The strict retained-interior avoidance lemma now allows a nonempty
predeclared guard and the smoothly trimmed local family. -/
theorem cdx24_round1_strict_base_avoid_trimmed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hPar_sub : K_par ⊆ Z_extra)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (T : Cdx24TrimmedLocalFamily S1)
    (l : Qv.Q.S.κ) (j₀ : Fin (S1.C l).g)
    {K_cur : Set M}
    (hK_inter_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv K_par ∪ T.atLabel l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j₀},
          (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) :
    ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_cur →
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
  let F := (S1.B.base l).F (S1.ρ l)
  have hS1_for : Disjoint (S1.B.swarmRetainedBase S1.ρ l) (sub24_foreignBodyNeckObs Qv l) :=
    probe.hForce_retBase S1 (fun m => (hClear.2.2.2.2.1 m).mono_right hProbe_sub) l
  intro u hu1 hret_str v hK
  have hret : ∀ m, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖ := fun m => (hret_str m).le
  let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
  have hy_ret : F (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
    ⟨handleToEuc4 p_u, ⟨p_u, hret, rfl⟩, rfl⟩
  rcases hK_inter_ret ⟨hK, hy_ret⟩ with ((((((hW | hCol) | hCap) | hNS) | hCr) | hPar) | hLoc) | hPrev
  · exact absurd hW (Set.disjoint_left.mp ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1 hy_ret)
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml
      exact absurd hm (((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1)
    · exact absurd (Set.image_subset_range _ _ hm)
        (((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m (Ne.symm hml) p_u)
  · rcases Set.mem_iUnion.mp hCap with ⟨m, hA | hB⟩
    · rcases hA with ⟨pa, hpa⟩
      have hmem : F (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
        Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩
      exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
    · rcases hB with ⟨pa, hpa⟩
      have hmem : F (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
        Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩
      exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    by_cases hml : m = l
    · exact hml ▸ hm
    · exact absurd
        (show F (euc2ProdToEuc4 (u, v.1)) ∈ sub24_foreignBodyNeckObs Qv l from
          Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inr hm⟩)
        (Set.disjoint_left.mp hS1_for hy_ret)
  · exact absurd (hCresc_sub hCr) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
  · exact absurd (hPar_sub hPar) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hLoc
    have ht : F (euc2ProdToEuc4 (u,v.1)) ∈ (S1.t l).torusMap j.1 '' modelPuncturedTorus4D := by
      by_contra hnot
      exact Set.disjoint_left.mp ((T l j.1).hBlockers j.2) hj (Or.inr ⟨hy_ret,hnot⟩)
    exact False.elim (cdx24_strictRetained_not_mem_torus S1 l j.1 p_u hret_str ht)
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hPrev
    exact False.elim (cdx24_strictRetained_not_mem_torus S1 l j.1 p_u hret_str hj)

end
#print axioms cdx24_strictRetained_not_mem_torus
#print axioms cdx24_round1_strict_base_avoid_trimmed
end Poincare4DModern.Core
