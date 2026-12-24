import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_04_JointV3Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pointwise sphere inputs and joint annulus assembly for the frozen V3 goal. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BodySphere
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}




/-- The arbitrary literal body supplies the closedness and both clearances
required by the dual-sphere piece. No pinched-shell hypothesis is used. -/
theorem cdx25B_dualSphere_on_body
    (hDual : S31CSub25DualSpherePiece)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ) :
    Nonempty (S31CSub25PuncturedDualSphere Qv hLift S1 sep (⋃ x, (Body.branch x).bodyEnv) k) := by
  obtain ⟨ownProbe, hOwn⟩ := hClear.2.2.2
  exact hDual η_fill Qv hLift hFull outCaps ownProbe S1 hOwn sep _
    (r2b_bodyEnv_union_isClosed Body) (cdx25B_body_union_clear_exact Body)
    (cdx25B_body_union_clear_retBase Body) k

/-- The V2 dual-sphere interface additionally needs foreign exact neck/slab
avoidance. This follows from the retained-base clearance of the supplied
probe, not an extra assumption on Body. -/
theorem cdx25B_dualSphereV2_on_body
    (hDual : S31CSub25DualSpherePieceV2)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ x, (Body.branch x).bodyEnv) k) := by
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.1.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  obtain ⟨ownProbe, hOwn⟩ := hClear.2.2.2
  exact hDual η_fill Qv hLift hFull outCaps ownProbe S1 hOwn
    (fun m l hml => extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml)
    sep _ (r2b_bodyEnv_union_isClosed Body) (cdx25B_body_union_clear_exact Body)
    (cdx25B_body_union_clear_retBase Body) k

end BodySphere

/-- Joint input allowing a shell construction which uses the exterior
corridor: only the matching actual annulus is needed, not pinched-shell
parametrization or the original S31C four-leg specification. -/
def Cdx25BJointExteriorAnnulusFactory : Prop :=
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
            Nonempty (Extra05ESub25ChildAData Body) ∧
            (∀ x (j : Fin (Body.branch x).genus),
              ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
                (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1,
                Nonempty (Cdx25BExteriorAnnulusData Body x j Sph.D_sph))


theorem cdx25B_sub25V3_of_joint_exterior_annuli
    (hJoint : Cdx25BJointExteriorAnnulusFactory) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  apply cdx25B_sub25V3_of_joint_factory
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
  obtain ⟨Body, hA, hLocal⟩ := hJoint η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  exact ⟨Body, hA, cdx25B_childB_of_exteriorAnnuli Body hLocal⟩

#print axioms cdx25B_dualSphere_on_body
#print axioms cdx25B_dualSphereV2_on_body
#print axioms cdx25B_sub25V3_of_joint_exterior_annuli
end Poincare4DModern.Core
