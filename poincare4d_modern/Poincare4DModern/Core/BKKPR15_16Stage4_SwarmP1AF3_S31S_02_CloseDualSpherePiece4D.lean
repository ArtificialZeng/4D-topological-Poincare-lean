import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02_HF3Sub2NoParBridge4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 02: Unconditional Closure & Downstream Bridges
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_02_CloseDualSpherePiece4D`)

Unconditionally closes **`S31CSub25DualSpherePieceV2`** (`Sub2.5` `ChildB` Piece 1 of 2, `k = 0`)
and chains directly into all compiled downstream `ChildB`, `hF3_sub2`, and frozen `hP1A_v3` seals:
1. `s31s_sub25_dualSpherePieceV2_uncond : S31CSub25DualSpherePieceV2` — **unconditional closure of V2 Piece 1**!
2. `s31s_sub25_puncturedDualSphere_of_hRetNS` — direct projection to `S31C_04B0.S31CSub25PuncturedDualSphere`
   given `hRetNS` (note: `S31C_04B0.S31CSub25DualSpherePiece` omitted the foreign neck-slab clearance
   `hRetNS` hypothesis, which `S31C_04B1.S31CSub25DualSpherePieceV2` and every downstream seal include
   and supply unconditionally from `Sub24ForeignBaseProbe` + `V0Stage1ClearV3`).
3. `s31s_sub25_childB_v2_of_merTubeV2` — plugs `s31s_sub25_dualSpherePieceV2_uncond` into
   `s31c_sub25_childB_v2_of_pieces`, reducing `ChildB V2` from `k = 2 → 1`.
4. `s31s_hF3_sub2_of_normalFaces_restore_outCorAnnulus`,
   `s31s_hP1A_v3_of_restore_outCorAnnulus`, and
   `s31s_hP1A_v3_of_restore_s31cV2Annulus` — eliminates `hDualV2` all the way into literal untouched
   `hF3_sub2` and untouched frozen `Poincare4DModern.Core.hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open scoped Manifold ContDiff

section S31SClosureAndBridges

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional Closure of `Sub2.5` `ChildB` V2 Piece 1 (`S31CSub25DualSpherePieceV2`, `k = 0`)**. -/
theorem s31s_sub25_dualSpherePieceV2_uncond : S31CSub25DualSpherePieceV2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps ownProbe S1 hS1_own hRetNS
    sep Z_body hZbody_cl hBody_clear_exact _ k
  exact s31s_build_puncturedDualSphereV2 η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own hRetNS
    sep Z_body hZbody_cl hBody_clear_exact k

/-- Direct projection to `S31C_04B0.S31CSub25PuncturedDualSphere` given foreign neck-slab clearance `hRetNS`. -/
theorem s31s_sub25_puncturedDualSphere_of_hRetNS
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M) (hZbody_cl : IsClosed Z_body)
    (hBody_clear_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (k : Qv.Q.S.κ) :
    Nonempty (S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k) := by
  obtain ⟨SphV2⟩ := s31s_build_puncturedDualSphereV2 η_fill Qv hLift hFull outCaps ownProbe S1
    hS1_own hRetNS sep Z_body hZbody_cl hBody_clear_exact k
  exact ⟨SphV2.toS31CSub25PuncturedDualSphere⟩

/-- **Reduced V2 `ChildB` Assembly (`k = 2 → 1`)**:
Eliminates `S31CSub25DualSpherePieceV2` from `S31C_04B1.s31c_sub25_childB_v2_of_pieces`. -/
theorem s31s_sub25_childB_v2_of_merTubeV2
    (hP2 : S31CSub25MeridianTubePieceV2)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body) :
    Nonempty (Extra05ESub25ChildBData Body) :=
  s31c_sub25_childB_v2_of_pieces s31s_sub25_dualSpherePieceV2_uncond hP2
    Qv hLift hFull outCaps ownProbe S1 hS1_own hRetNS sep G Body Spec

/-- **Direct Bridge to Literal Untouched `hF3_sub2` (`OutCor` Annulus, Zero `hDualV2`)**. -/
theorem s31s_hF3_sub2_of_normalFaces_restore_outCorAnnulus
    (hFace : Cdx24Stage1NormalFaceForce)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece sub25SealOutCorSpec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus
    hFace hRestore hBody hChildA s31s_sub25_dualSpherePieceV2_uncond hAnn

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (`OutCor` Annulus, Zero `hDualV2`)**. -/
theorem s31s_hP1A_v3_of_restore_outCorAnnulus
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece sub25SealOutCorSpec) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub25Seal_hP1A_v3_of_restore_outCorAnnulus
    hRestore hBody hChildA s31s_sub25_dualSpherePieceV2_uncond hAnn

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (`S31C-V2` Annulus, Zero `hDualV2`)**. -/
theorem s31s_hP1A_v3_of_restore_s31cV2Annulus
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CV2Spec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CV2Spec)
    (hAnnV2 : Cdx25BMeridianAnnulusPieceV2) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub25Seal_hP1A_v3_of_restore_s31cV2Annulus
    hRestore hBody hChildA s31s_sub25_dualSpherePieceV2_uncond hAnnV2

end S31SClosureAndBridges

#print axioms s31s_sub25_dualSpherePieceV2_uncond
#print axioms s31s_sub25_puncturedDualSphere_of_hRetNS
#print axioms s31s_sub25_childB_v2_of_merTubeV2
#print axioms s31s_hF3_sub2_of_normalFaces_restore_outCorAnnulus
#print axioms s31s_hP1A_v3_of_restore_outCorAnnulus
#print axioms s31s_hP1A_v3_of_restore_s31cV2Annulus

end Poincare4DModern.Core
