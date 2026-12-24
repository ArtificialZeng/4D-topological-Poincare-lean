import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_46_ProtectedRawSelection4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
namespace SwarmV5
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Native exact-dual clearance plus actual sphere-core clearance of every
Stage-1 torus and the prescribed local-fill tangential radius bounds. -/
theorem cdx24P2_exists_stage1_protected_exactDual_raw
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (α_cap ρ_cap : Qv.Q.S.κ → ℝ)
    (hα_cap : ∀ l, 0 < α_cap l) (hρ_cap : ∀ l, 0 < ρ_cap l)
    (a_min : Qv.Q.S.κ → ℝ) (ha_min : ∀ k, a_min k < 1 / 2)
    (ρ_min_cap : Qv.Q.S.κ → ℝ) (hρ_min_cap : ∀ k, 0 < ρ_min_cap k)
    (x_excl : Qv.Q.S.κ → ClosedD2)
    (hExcl_rad : ∀ k (j : Fin (swarmS1Choice Qv k).g),
      (swarmS1Choice Qv k).radiusMax j < ‖(x_excl k : Euc 2) - (swarmS1Choice Qv k).u j‖)
    (hExcl_shell : ∀ k, (Qv.Q.S.whitney k).core (x_excl k) ∉ sub24NarrowClosedShellUnion Qv)
    (δ_local_cap : ∀ k, Fin (swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (Sph : Set M) (hSph_closed : IsClosed Sph)
    (hSph_shell : Disjoint Sph (sub24NarrowClosedShellUnion Qv))
    (hSph_core : ∀ k (x : ClosedD2), x ≠ x_excl k → (Qv.Q.S.whitney k).core x ∉ Sph)
    {Z_extra : Set M} (hZ_closed : IsClosed Z_extra)
    (hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra) :
    let Z_exact : Set M := ⋃ k : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv k
    let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
      Set.range (Qv.capSmooth m c).disc.framing
    ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
      (∀ k, a_min k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_min_cap k) ∧
      (∀ k j, match S1.kind k j with
        | .localFill .. =>
            Disjoint
              ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))
              (Z_extra ∪ Z_exact ∪ Z_caps) ∧
            Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
              (Z_extra ∪ Z_exact ∪ Z_caps)
        | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
            0 < α ∧ α ≤ α_cap l ∧ α ≤ 1 / 200 ∧
            ρ_par ≤ ρ_cap l ∧ ρ_par ≤ α / 8 ∧
            (∃ K_n : Set M, IsCompact K_n ∧
              (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
                K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
              Disjoint K_n (Z_extra ∪ Z_exact ∪ Z_caps) ∧
              ∀ z ∈ modelPuncturedTorus4D,
                (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
                  (S1.t k).torusMap j z ∈ K_n) ∧
                (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
                  (S1.t k).torusMap j z ∈
                    (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
            Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_exact ∧
            (∀ m (c : PreparedCapIndex (Qv.Q.transverseSurface m)), m ≠ l →
              Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
                (Set.range (Qv.capSmooth m c).disc.framing)) ∧
            (∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
              (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
              z ∈ (S1.t k).torusOpenDom j ∧
              (S1.t k).torusMap j z = (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z)) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
      (∀ k j, Disjoint Sph ((S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  intro Z_exact Z_caps
  obtain ⟨hZe_cl, hZe_clear⟩ := swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift
  obtain ⟨S1, ha, hρ, hkind, hBase, hClosedLoc,hδcap⟩ :=
    cdx24P2_exists_stage1_excluded_hit_local_caps_raw Qv hLift
    α_cap ρ_cap hα_cap hρ_cap a_min ha_min ρ_min_cap hρ_min_cap
    x_excl hExcl_rad hExcl_shell δ_local_cap hδ_local
    ((hZ_closed.union hZe_cl).union hSph_closed)
    (fun l x hx hnq hne hmem => hmem.elim
      (fun h => h.elim (hZ_clear l x hx hnq) (hZe_clear l x hnq))
      (hSph_core l x hne))
  have hsubGuard : Z_extra ∪ Z_exact ∪ Z_caps ⊆ (Z_extra ∪ Z_exact ∪ Sph) ∪ Z_caps :=
    Set.union_subset_union_left _ Set.subset_union_left
  have hSsub : Sph ⊆ (Z_extra ∪ Z_exact ∪ Sph) ∪ Z_caps :=
    Set.subset_union_right.trans Set.subset_union_left
  have hSphTor : ∀ k j, Disjoint Sph ((S1.t k).torusMap j '' modelPuncturedTorus4D) := by
    intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill V fill ht _ _ _ _ _ =>
      rw [h] at hk
      rw [ht]
      exact (hk.mono_right hSsub).symm.mono_right fill.htor_sub
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0,_,hα200,_,hρ8,⟨K_n,hKn,hT,hD,hSplit⟩,hExt⟩ := hk
      exact ((hD.mono_right hSsub).symm.union_right
        (hSph_shell.mono_right (sub24_lifted_parTorus_subset_narrowClosedShellUnion
          Qv hLift l sgn hα0 hα200 hρ0 hρ8))).mono_right hT
  refine ⟨S1, ha, hρ, fun k j => ?_, hBase, hClosedLoc,hδcap,hSphTor⟩
  have hkj := hkind k j
  cases hk : S1.kind k j with
  | localFill V fill htor_eq _ _ _ _ _ =>
      rw [hk] at hkj
      refine ⟨hkj.mono_right hsubGuard, ?_⟩
      rw [htor_eq]
      exact (hkj.mono_left fill.htor_sub).mono_right hsubGuard
  | parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB =>
      rw [hk] at hkj
      obtain ⟨hα0, hαle, hα200, hρle, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, hKn_split⟩, hExtEq⟩ := hkj
      have hKn_disj' := hKn_disj.mono_right hsubGuard
      refine ⟨hα0, hαle, hα200, hρle, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj', hKn_split⟩, ?_, ?_, hExtEq⟩
      · refine (Disjoint.union_left
          (hKn_disj'.mono_right (Set.subset_union_right.trans Set.subset_union_left)) ?_).mono_left hsub
        rw [Set.disjoint_iUnion_right]; intro m
        refine Disjoint.union_right ?_ ?_
        · exact swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
            Qv hLift m l sgn hα0 hα200 hρ0 hρ8 (1 / 16)
        · let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
            Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
          have hSlabEq : (Qv.Q.cornerChart m).chart.scaledEmbed ''
              (swarmModelMeridianB.framing ''
                {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) =
              (Qv.capSmooth m jB).disc.framing ''
                {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
            ext y; constructor
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
              exact ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]⟩
            · rintro ⟨p, hp, rfl⟩
              exact ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
                by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]⟩
          rw [hSlabEq]
          exact swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift m l
            (Qv.capSmooth m jB)
            (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp])
            sgn hα0 hα200 hρ0 hρ8
      · intro m c hml
        refine (Disjoint.union_left
          (hKn_disj'.mono_right ((Set.subset_iUnion₂ m c).trans Set.subset_union_right)) ?_).mono_left hsub
        have hT := (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture
        have hD : Disjoint
            ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
            (Set.range (Qv.capSmooth m c).disc.framing) := by
          rw [Qv.capSmooth_eq m c]
          exact Disjoint.union_left
            (Qv.cap_foreign_body_clear m l hml c).symm
            (Qv.cap_puncture_clear m l c).symm
        exact hD.mono_left hT
#print axioms cdx24P2_exists_stage1_protected_exactDual_raw
end
end SwarmV5
end Poincare4DModern.Core
