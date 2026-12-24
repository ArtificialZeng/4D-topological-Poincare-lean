import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_11_NeckCenterline4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Geometry-only residual for the frozen V2 sphere factory.
Embedded outer collar, half-core separation, transversality,
all signed filled pairings, and the two-dimensional arrival clearance
are derived rather than requested as output fields. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Localize every self-intersection in the two polar half-disk sheets,
then use the existing geometric puncture and pairing engine to obtain V2. -/
theorem cdx25B2_sphereV2_of_geometry
    {Z_body : Set M} (hBody : IsClosed Z_body) {k : Qv.Q.S.κ}
    {Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k}
    (Gm : S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k Th)
    (hDP : ∀ p ∈ Gm.D_sph.disc.doublePoints,
      ‖(p.1 : Euc 2)‖ < 1/2 ∧ ‖(p.2 : Euc 2)‖ < 1/2)
    (hCenter : ∀ v : Euc 2, ‖v‖ ≤ 1+Gm.ε_punc →
      let y := ((S1.B.base k).F (S1.ρ k) ∘ Gm.Φ_str.toEquiv)
        (euc2ProdToEuc4 (Gm.x_hit.1,v))
      y ∈ (Qv.Q.cornerChart k).chart.imgOpenBall ∧
        y ∉ cdx25B2_sphereArrivalObs sep Z_body k) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) := by
  have hInj : InjOn Gm.D_sph.disc.core {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖} := by
    intro u hu v _ he
    by_contra hne
    exact not_lt_of_ge (show 1/2 ≤ ‖(u : Euc 2)‖ from hu)
      (hDP (u,v) ⟨hne,he⟩).1
  have hDisj : Disjoint
      (Gm.D_sph.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
      (Gm.D_sph.disc.core '' {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖}) := by
    rw [Set.disjoint_left]
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    change ‖(u : Euc 2)‖ < 1/2 at hu
    change 1/2 ≤ ‖(v : Euc 2)‖ at hv
    have hne : u ≠ v := by intro h; rw [h] at hu; exact not_lt_of_ge hv hu
    exact not_lt_of_ge hv (hDP (u,v) ⟨hne,he.symm⟩).2
  let Sph := s32c_puncturedDualSphere_of_geom η_fill Qv hLift S1 sep Z_body k Th Gm
  exact cdx25B2_sphereV2_of_centerline hBody Sph hInj hDisj hCenter

end

/-- Remaining geometry factory: finite localized geometric puncture,
with inner double points and a clear arrival centerline, but without
filled pairing, an embedded outer collar, or the V2 arrival cylinder. -/
def Cdx25B2DualSphereGeometryPiece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ m l : Qv.Q.S.κ, m ≠ l →
        Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (Z_body : Set M),
        IsClosed Z_body →
        (∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) →
        (∀ k : Qv.Q.S.κ, Disjoint Z_body (S1.B.swarmRetainedBase S1.ρ k)) →
        ∀ (k : Qv.Q.S.κ)
          (Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k),
          ∃ Gm : S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k Th,
            (∀ p ∈ Gm.D_sph.disc.doublePoints,
              ‖(p.1 : Euc 2)‖ < 1/2 ∧ ‖(p.2 : Euc 2)‖ < 1/2) ∧
            (∀ v : Euc 2, ‖v‖ ≤ 1+Gm.ε_punc →
              let y := ((S1.B.base k).F (S1.ρ k) ∘ Gm.Φ_str.toEquiv)
                (euc2ProdToEuc4 (Gm.x_hit.1,v))
              y ∈ (Qv.Q.cornerChart k).chart.imgOpenBall ∧
                y ∉ cdx25B2_sphereArrivalObs sep Z_body k)

theorem cdx25B2_dualSpherePieceV2_of_geometry
    (hGeometry : Cdx25B2DualSphereGeometryPiece) : S31CSub25DualSpherePieceV2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact hRetZ k
  obtain ⟨Th⟩ := s32c_exists_sheet_pairing_thresh η_fill Qv hLift outCaps S1 sep k
  obtain ⟨Gm,hDP,hCenter⟩ := hGeometry η_fill Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact hRetZ k Th
  exact cdx25B2_sphereV2_of_geometry hZ Gm hDP hCenter

#print axioms cdx25B2_sphereV2_of_geometry
#print axioms cdx25B2_dualSpherePieceV2_of_geometry
end Poincare4DModern.Core
