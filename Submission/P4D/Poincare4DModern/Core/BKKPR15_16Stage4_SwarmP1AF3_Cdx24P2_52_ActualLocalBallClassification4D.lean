import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_51_ProtectedOpenLocalSelection4D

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

/-- Select all local-fill balls at exterior centers entirely outside
the body, and all balls at genuine interior centers entirely inside
their own carrier. Only centers on the exact carrier frontier remain
for the nontrivial radial-box part of Pass 1. This uses actual selected
tangential widths rather than a center-only clearance argument. -/
theorem cdx24P2_exists_selected_localBall_classification
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z)
    (hCr : extra05E_crescentUnion Qv ⊆ Z) :
    ∃ (D : Qv.Q.S.κ → EmbeddedDisc2D) (d : Qv.Q.S.κ → ℝ)
      (U : Qv.Q.S.κ → Set (Euc 2)),
      (∀ k, 0 < d k) ∧
      (∀ k, U k = (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard) ∧
      (∀ k, IsOpen (U k)) ∧
      (∀ k, U k ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k, (sph k).x_hit.1 ∉ U k) ∧
      (∀ k, (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ U k) ∧
      (∀ k (x : ClosedD2), (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard) ∧
      ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
        Cdx24P2NarrowProjection S1 U ∧
        Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) ∧
        (∀ k j, ¬ S1.isParTorus k j →
          Disjoint (s24cPunctureClosedBall S1 k j) (extra05_bodyAndNeckSlabObs Qv) ∨
          s24cPunctureClosedBall S1 k j ⊆ Qv.swarmClosedTorusCarrier k ∨
          (Qv.Q.S.whitney k).core (SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩) ∈
            frontier (Qv.swarmClosedTorusCarrier k)) ∧
        ∃ roundSphere : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅,
          ∀ m, (roundSphere m).sphere = (sph m).sphere ∧ (roundSphere m).x_hit = (sph m).x_hit := by
  classical
  let ctr (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) :=
    (Qv.Q.S.whitney k).core (SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩)
  let G := ⋃ l, Qv.swarmClosedTorusCarrier l
  have hG : IsClosed G := cdx24P2_carrierUnion_isClosed Qv hLift hEx.toFull.cornerChart_lf
  let O (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : Set M :=
    if ctr k j ∈ interior (Qv.swarmClosedTorusCarrier k) then interior (Qv.swarmClosedTorusCarrier k)
    else if ctr k j ∈ G then Set.univ else Gᶜ
  have hO (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : IsOpen (O k j) := by
    unfold O
    split_ifs
    · exact isOpen_interior
    · exact isOpen_univ
    · exact hG.isOpen_compl
  have hCtr (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : ctr k j ∈ O k j := by
    unfold O
    split_ifs with h1 h2
    · exact h1
    · trivial
    · exact h2
  obtain ⟨D,d,U,hd,hUeq,hU,hUs,hHit,hDU,hContact,S1,hClear,hProj,hFibre,hRoom,roundSphere,hSphere⟩ :=
    cdx24P2_exists_protected_openLocal_selection hEx oc sph O hO hCtr ε hε Z hZ hZw hZc
  refine ⟨D,d,U,hd,hUeq,hU,hUs,hHit,hDU,hContact,S1,hClear,hProj,hFibre,?_,roundSphere,hSphere⟩
  intro k j hn
  have hr := hRoom k j
  by_cases hi : ctr k j ∈ interior (Qv.swarmClosedTorusCarrier k)
  · right; left
    have := hr
    simp only [O,ite_eq_left hi] at this
    exact this.trans interior_subset
  · by_cases hg : ctr k j ∈ G
    · right; right
      have hOwn : ctr k j ∈ Qv.swarmClosedTorusCarrier k := by
        obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hg
        by_cases hlk : l = k
        · simpa only [hlk] using hl
        · exact False.elim (Set.disjoint_left.mp
            (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l k hlk) hl
            ⟨SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩,rfl⟩)
      rw [frontier, (Qv.swarm_closed_torus_carrier_compact k).isClosed.closure_eq]
      exact ⟨hOwn,hi⟩
    · left
      have hDisj : Disjoint (s24cPunctureClosedBall S1 k j) G := by
        rw [Set.disjoint_left]
        intro y hy hg'
        have h := hr hy
        have hnot : y ∉ G := by simpa only [O,ite_eq_right hi,ite_eq_right hg,Set.mem_compl_iff] using h
        exact hnot hg' 
      have hb := sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCr S1 hClear.1.1 k j hn
      rw [Set.disjoint_left]
      rintro y hy (((hW | hCol) | hCar) | hNS)
      · exact Set.disjoint_left.mp hb hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW)))))
      · exact Set.disjoint_left.mp hb hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol)))))
      · exact Set.disjoint_left.mp hDisj hy hCar
      · exact Set.disjoint_left.mp hb hy (Or.inl (Or.inl (Or.inr hNS)))

end
#print axioms cdx24P2_exists_selected_localBall_classification
end Poincare4DModern.Core
