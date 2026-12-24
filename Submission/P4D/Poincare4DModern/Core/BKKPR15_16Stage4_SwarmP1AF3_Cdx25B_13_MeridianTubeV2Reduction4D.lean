import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_09_JointExteriorCorridor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The only local meridian-tube input remaining after smooth gluing and
pairing transfer is the actual framed annulus in the chosen geometry. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Exact V2 local geometry obligation for the regular annulus. -/
def Cdx25BMeridianAnnulusPieceV2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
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
        (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (extra05E_sub25_initCap sep) P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
        (Body : Extra05ESub25BodyData G),
        S31CSub25ConcreteShellBodySpecV2 Body →
        ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
          (j : Fin (Body.branch x).genus),
          let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
          ∀ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv) k_y,
            Nonempty (Cdx25BExteriorAnnulusData Body x j Sph.D_sph)


/-- The S31C meridian-tube package follows once the actual annulus is built.
All cap, transversality and pairing fields are discharged by the gluer. -/
theorem cdx25B_meridianTubePieceV2_of_annulus
    (hAnn : Cdx25BMeridianAnnulusPieceV2) : S31CSub25MeridianTubePieceV2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps ownProbe S1 hOwn hRetNS sep G Body Spec x j k_y Sph
  obtain ⟨A⟩ := hAnn η_fill Qv hLift hFull outCaps ownProbe S1 hOwn hRetNS sep G Body Spec x j Sph
  exact cdx25B_singleChildB_of_exteriorAnnulus Body x j Sph A

/-- A single concrete V2 body together with its ChildA data. -/
def Cdx25BConcreteBodyAFactoryV2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∃ Body : Extra05ESub25BodyData G,
            Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (S31CSub25ConcreteShellBodySpecV2 Body)



/-- Joint V2 concrete-body route to the untouched V3 conclusion. It uses
the supplied ownProbe and foreign-neck clearance instead of quantifying
over unrelated bodies. -/
theorem cdx25B_sub25V3_of_concreteV2_annulus
    (hBA : Cdx25BConcreteBodyAFactoryV2)
    (hDual : S31CSub25DualSpherePieceV2)
    (hAnn : Cdx25BMeridianAnnulusPieceV2) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  apply cdx25B_sub25V3_of_joint_factory
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.1.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  obtain ⟨ownProbe, hOwn⟩ := hClear.2.2.2
  obtain ⟨Body, hA, ⟨Spec⟩⟩ := hBA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  exact ⟨Body, hA, s31c_sub25_childB_v2_of_pieces hDual
    (cdx25B_meridianTubePieceV2_of_annulus hAnn) Qv hLift hFull outCaps ownProbe S1 hOwn
    (fun m l hml => extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml)
    sep G Body Spec⟩

/-- Original S31C interface: the annulus construction must also certify
the two embedded-half-collar conditions not recorded on the original sphere. -/
def Cdx25BMeridianAnnulusPiece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
      (Body : Extra05ESub25BodyData G),
      S31CSub25ConcreteShellBodySpec Body →
      ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (j : Fin (Body.branch x).genus),
        let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
        ∀ Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep
          (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv) k_y,
          Set.InjOn Sph.D_sph.disc.extMap
            {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
          Disjoint (Sph.D_sph.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
            (Sph.D_sph.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖}) ∧
          Nonempty (Cdx25BExteriorAnnulusData Body x j Sph.D_sph)

theorem cdx25B_meridianTubePiece_of_annulus
    (hAnn : Cdx25BMeridianAnnulusPiece) : S31CSub25MeridianTubePiece := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps S1 sep G Body Spec x j k_y Sph
  obtain ⟨hCollar, hCoreHalf, ⟨A⟩⟩ :=
    hAnn η_fill Qv hLift hFull outCaps S1 sep G Body Spec x j Sph
  exact cdx25B_singleChildB_of_annulus Body x j Sph hCollar hCoreHalf A

#print axioms cdx25B_meridianTubePiece_of_annulus
#print axioms cdx25B_meridianTubePieceV2_of_annulus
#print axioms cdx25B_sub25V3_of_concreteV2_annulus
end Poincare4DModern.Core
