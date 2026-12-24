import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_49_ProtectedSphereGuardSelection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_50_LocalPunctureOpenRoom4D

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

/-- Native Stage-1 selection with arbitrary predeclared open local-fill
rooms, exact narrow-shell projection, and the actual preselected Round-1
sphere family. Both the tangential and normal widths are selected, so
the protected rooms contain the entire closed four-dimensional ball. -/
theorem cdx24P2_exists_protected_openLocal_selection
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (O : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → Set M)
    (hO : ∀ k j, IsOpen (O k j))
    (hCtr : ∀ k j, (Qv.Q.S.whitney k).core (SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩) ∈ O k j)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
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
        (∀ k j, s24cPunctureClosedBall S1 k j ⊆ O k j) ∧
        ∃ roundSphere : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅,
          ∀ m, (roundSphere m).sphere = (sph m).sphere ∧ (roundSphere m).x_hit = (sph m).x_hit := by
  classical
  have hRoom (k : Qv.Q.S.κ) := cdx24P2_exists_localPuncture_open_room k (O k) (hO k) (hCtr k)
  choose a ρ δ ha hρ hδ hAv using hRoom
  obtain ⟨D,d,U,hd,hUeq,hU,hUs,hHit,hDU,hContact,S1,hClear,hProj,hFibre,
    _hBall,_hFor,hδcap,haS,hρS,roundSphere,hSphere⟩ :=
    cdx24P2_exists_protected_sphereGuard_selection hEx oc sph δ (fun k j => (hδ k j).1)
      a ρ ha hρ ε hε Z hZ hZw hZc
  refine ⟨D,d,U,hd,hUeq,hU,hUs,hHit,hDU,hContact,S1,hClear,hProj,hFibre,?_,roundSphere,hSphere⟩
  intro k j
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact hAv k (S1.B.a k) (S1.ρ k).1 (haS k) (S1.B.a_room k).2 (S1.ρ k).2.1
    (hρS k) j p (hp.trans (hδcap k j))

end
#print axioms cdx24P2_exists_protected_openLocal_selection
end Poincare4DModern.Core
