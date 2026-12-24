import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_38_ActualSphereGuardSelection4D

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

/-- Closed sphere tails can be predeclared as original Stage-1 obstacles
after removing an arbitrary open neighborhood of each unique core hit. -/
def cdx24P2PreSphereTailUnion
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (N : Qv.Q.S.κ → Set M) : Set M :=
  ⋃ m, Set.range (sph m).sphere.core \ N m

theorem cdx24P2_preSphereTail_closed_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (N : Qv.Q.S.κ → Set M) (hN : ∀ m, IsOpen (N m))
    (hHit : ∀ m, (sph m).sphere.core swarmContractionHitPole ∈ N m) :
    IsClosed (cdx24P2PreSphereTailUnion sph N) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (cdx24P2PreSphereTailUnion sph N)) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (cdx24P2PreSphereTailUnion sph N)) := by
  refine ⟨((sub24Prot_preSphereCore_lf Qv hLift hFull oc sph).subset fun _ => Set.sdiff_subset).isClosed_iUnion
    (fun m => (isCompact_range (sph m).sphere.core.continuous).isClosed.sdiff (hN m)),?_,?_⟩
  · intro k
    rw [Set.disjoint_left]
    rintro y hw ht
    obtain ⟨m,⟨⟨u,hu⟩,hn⟩⟩ := Set.mem_iUnion.mp ht
    by_cases hmk : m = k
    · subst m
      have h := (sph k).hit_unique u (hu ▸ hw)
      exact hn (by rw [← hu,h]; exact hHit k)
    · exact Set.disjoint_left.mp ((sph m).clear_foreignWhit k hmk) ⟨u,hu⟩ hw
  · intro k
    rw [Set.disjoint_left]
    rintro y hc ht
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp ht
    exact Set.disjoint_left.mp ((sph m).clear_outerCollar k) hm.1 hc

/-- All surviving actual torus contacts of the selected sphere family
occur in the strict neck and inside the arbitrarily prescribed deleted
hit neighborhoods. No whole-sphere clearance is inferred here. -/
theorem cdx24P2_preSphere_torus_contact_localized
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (N : Qv.Q.S.κ → Set M)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdx24P2PreSphereTailUnion sph N) S1)
    (hBall : ∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core))
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (m : Qv.Q.S.κ)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (h : (S1.t k).torusMap j z ∈ Set.range (sph m).sphere.core) :
    S1.isParTorus k j ∧ z ∈ cdx24Neck516Domain ∧ (S1.t k).torusMap j z ∈ N m := by
  have hp : S1.isParTorus k j := by
    by_contra hn
    exact Set.disjoint_left.mp (hBall k j m)
      (cdx24_localFill_torus_sub_closedBall S1 k j hn ⟨z,hz,rfl⟩) h
  have hgs : Disjoint (Set.range (sph m).sphere.core) (sub24NarrowClosedShellUnion Qv) := by
    rw [Set.disjoint_left]
    rintro y hy hg
    obtain ⟨l,u,hu,rfl⟩ := Set.mem_iUnion.mp hg
    exact Set.disjoint_left.mp ((sph m).clear_parTorusShell l) hy ⟨u,hu.1,rfl⟩
  have hn := cdx24P2_narrowShell_parContact_neck516 S1 hClear.1.1.2.2.1 hClear.1.2.2.1 hgs k j hp hz h
  refine ⟨hp,hn,?_⟩
  by_contra hnot
  have htail : (S1.t k).torusMap j z ∈ cdx24P2PreSphereTailUnion sph N :=
    Set.mem_iUnion.mpr ⟨m,h,hnot⟩
  have hs := hClear.1.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hp
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hs
    obtain ⟨Kn,_,hd,hSplit⟩ := hs
    exact Set.disjoint_left.mp hd ((hSplit z hz).1 hn.2)
      (Or.inl (Or.inl (Or.inr htail)))

/-- Actual simultaneous selection with arbitrary small prescribed positive
sphere-hit neighborhoods. The full original ClosedLoc guard is retained:
only the new sphere-tail obstruction is adjoined. -/
theorem cdx24P2_exists_selected_sphere_tail_protection
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z)
    (e : Qv.Q.S.κ → ℝ) (he : ∀ m, 0 < e m) :
    ∃ (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
      (D : Qv.Q.S.κ → EmbeddedDisc2D) (d : Qv.Q.S.κ → ℝ)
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
        (∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core)) ∧
        (∀ k m, m ≠ k →
          Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
            (Set.range (sph m).sphere.core)) ∧
        (∀ k j m z, z ∈ modelPuncturedTorus4D →
          (S1.t k).torusMap j z ∈ Set.range (sph m).sphere.core →
          S1.isParTorus k j ∧ z ∈ cdx24Neck516Domain ∧
          dist ((S1.t k).torusMap j z) ((sph m).sphere.core swarmContractionHitPole) < e m) := by
  obtain ⟨sph⟩ := sub24Prot_exists_preSpheres_all Qv hLift hEx.toFull oc
  let N (m : Qv.Q.S.κ) := Metric.ball ((sph m).sphere.core swarmContractionHitPole) (e m)
  obtain ⟨hT,hTw,hTc⟩ := cdx24P2_preSphereTail_closed_clear hEx.toFull sph N
    (fun _ => Metric.isOpen_ball) (fun m => Metric.mem_ball_self (he m))
  obtain ⟨D,d,U,hd,hUeq,hU,hUs,hHit,hDU,hC,S1,hClear,hProj,hFibre,hBall,hFor⟩ :=
    cdx24P2_exists_sphereGuard_selection_of_preSpheres hEx oc sph ε hε
      (Z ∪ cdx24P2PreSphereTailUnion sph N) (hZ.union hT)
      (fun k => (hZw k).union_right (hTw k)) (fun k => (hZc k).union_right (hTc k))
  refine ⟨sph,D,d,U,hd,hUeq,hU,hUs,hHit,hDU,hC,S1,
    v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear,hProj,hFibre,hBall,hFor,?_⟩
  intro k j m z hz hh
  obtain ⟨hp,hn,hN⟩ := cdx24P2_preSphere_torus_contact_localized sph N S1 hClear hBall k j m hz hh
  exact ⟨hp,hn,Metric.mem_ball.mp hN⟩

end
#print axioms cdx24P2_preSphereTail_closed_clear
#print axioms cdx24P2_preSphere_torus_contact_localized
#print axioms cdx24P2_exists_selected_sphere_tail_protection
end Poincare4DModern.Core
