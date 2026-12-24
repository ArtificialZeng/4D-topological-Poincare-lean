import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_16_PunctureSheetTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual raw-sphere lane chooses its own positive sheet threshold.
Transport that very threshold to the S32 pairing engine, rather than
requiring the geometry construction to work with an unrelated choice. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {k : Qv.Q.S.κ}

def cdx25B2_threshold_to_s32
    (Th : S31SSheetPairingThresh (s31sSixthCapRadius η_fill) Qv hLift S1 sep k) :
    S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k where
  r_hit := Th.r_hit
  ε_sheet := Th.ε_sheet
  hr_pos := Th.hr_pos
  hr_lt := Th.hr_lt
  hε_pos := Th.hε_pos
  hε_le := Th.hε_le
  hSlice_clear_obs := Th.hSlice_clear_obs
  hSlice_hit_inner := Th.hSlice_hit_inner
  hSlice_hit_transv := Th.hSlice_hit_transv
  hSlice_pair := Th.hSlice_pair

end

/-- Geometry residual in which the threshold is existential and tied to
the actual raw sphere, as opposed to an arbitrarily prescribed threshold. -/
def Cdx25B2ChosenSphereGeometryPiece : Prop :=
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
        ∀ (k : Qv.Q.S.κ),
          ∃ (Th : S31SSheetPairingThresh (s31sSixthCapRadius η_fill) Qv hLift S1 sep k)
            (Gm : S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k (cdx25B2_threshold_to_s32 Th)),
            (∀ p ∈ Gm.D_sph.disc.doublePoints,
              ‖(p.1 : Euc 2)‖ < 1/2 ∧ ‖(p.2 : Euc 2)‖ < 1/2) ∧
            (∀ v : Euc 2, ‖v‖ ≤ 1+Gm.ε_punc →
              let y := ((S1.B.base k).F (S1.ρ k) ∘ Gm.Φ_str.toEquiv)
                (euc2ProdToEuc4 (Gm.x_hit.1,v))
              y ∈ (Qv.Q.cornerChart k).chart.imgOpenBall ∧
                y ∉ cdx25B2_sphereArrivalObs sep Z_body k)

theorem cdx25B2_dualSpherePieceV2_of_chosen_geometry
    (hGeometry : Cdx25B2ChosenSphereGeometryPiece) : S31CSub25DualSpherePieceV2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact hRetZ k
  obtain ⟨Th,Gm,hDP,hCenter⟩ := hGeometry η_fill Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact hRetZ k
  exact cdx25B2_sphereV2_of_geometry hZ Gm hDP hCenter

#print axioms cdx25B2_threshold_to_s32
#print axioms cdx25B2_dualSpherePieceV2_of_chosen_geometry
end Poincare4DModern.Core
