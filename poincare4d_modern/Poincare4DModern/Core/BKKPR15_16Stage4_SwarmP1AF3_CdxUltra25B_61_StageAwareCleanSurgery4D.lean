import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02B_InnerHalfBBElim4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D

/-! A selected clean surgery system suffices for the exact closed-local
stage-aware choice. This is a large surgery, not a small perturbation.
The global complementary obstructions apply to the final generic
B-side disks themselves, even if the initial separated witness changes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- An actual selected clean Whitney system can be consumed directly by
the frozen Stage-A slot; all initial B-core intersections and the
outer/inner crossings are removed on the same chosen separated witness. -/
theorem cdxUltra25B_selectedCaseA_of_cleanBBWhitney
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (D : Sub25BInjCleanBBWhitneyData sep) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
      CdxUltra25BSelectedCaseA sep' := by
  obtain ⟨sep',_,hB⟩ := sub25BInj_exists_fresh_sep_of_cleanBBWhitney sep hFull D
  exact ⟨sep',cdxUltra25B_selectedCaseA_of_initialBCores hFull hB⟩

/-- The fixed-stage global wall certificate obstructs even a repaired
generic family, not just collective injectivity of the separated
initial disks. The certificate uses only the two attaching boundaries
and the common stage obstacle. -/
theorem cdxUltra25B_no_selectedCaseA_of_wallCrossing
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true) (hne : x ≠ y)
    (H : Sub25BInjGlobalWallCrossingCert (s2bParBdry x) (s2bParBdry y) (s2bZopen Qv S1)) :
    ¬ CdxUltra25BSelectedCaseA sep := by
  rintro ⟨G,Sel,hSel⟩
  have hB := (cdxUltra25_preferred_puncture_selection_iff G
      (fun z => z.2.1.isRight)).mp ⟨Sel,fun z u => hSel ⟨z,u⟩⟩
  obtain ⟨u,v,hEq⟩ := sub25BInj_global_caps_intersect_of_wallCrossing H
    (G.C x) (G.C y) (G.open_disj x) (G.open_disj y)
  exact hne (congrArg Prod.fst (hB x y u v hx hy hEq))

/-- Likewise, the obstruction from a fixed-stage covering detects a
self-hit of the final generic B disk regardless of its initial carrier. -/
theorem cdxUltra25B_no_selectedCaseA_of_selfPlumbing
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = true)
    (H : Sub25BInjGlobalSelfPlumbingCert (s2bParBdry x) (s2bZopen Qv S1)) :
    ¬ CdxUltra25BSelectedCaseA sep := by
  rintro ⟨G,Sel,hSel⟩
  have hB := (cdxUltra25_preferred_puncture_selection_iff G
      (fun z => z.2.1.isRight)).mp ⟨Sel,fun z u => hSel ⟨z,u⟩⟩
  obtain ⟨u,v,hne,hEq⟩ := sub25BInj_global_cap_self_hits_of_selfPlumbing H
    (G.C x) (G.open_disj x)
  exact hne (congrArg Prod.snd (hB x x u v hx hx hEq))

/-- The obstruction can be given before choosing a separated witness:
the two literal Stage-1 B attaching boundaries do not depend on that
choice. -/
theorem cdxUltra25B_no_reselectedCaseA_of_wallCrossing
    {kx ky : Qv.Q.S.κ}
    {jx : Fin (S1.T kx).stage.toThickened.genus}
    {jy : Fin (S1.T ky).stage.toThickened.genus}
    (hne : (⟨kx,jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky,jy⟩)
    (H : Sub25BInjGlobalWallCrossingCert ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy) (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx)) ∧ S1.isParTorus ky (jy.cast (hG_eq ky))) :
    ¬ (∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
      CdxUltra25BSelectedCaseA sep) := by
  rintro ⟨sep,hCaseA⟩
  let x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
    ⟨kx, ⟨Sum.inr jx, (hpar sep.hG_eq).1⟩⟩
  let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
    ⟨ky, ⟨Sum.inr jy, (hpar sep.hG_eq).2⟩⟩
  have hxy : x ≠ y := by
    intro he
    exact hne (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      (⟨z.1, Sum.elim id id z.2.1⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus)) he)
  exact cdxUltra25B_no_selectedCaseA_of_wallCrossing sep x y rfl rfl hxy H hCaseA

theorem cdxUltra25B_no_reselectedCaseA_of_selfPlumbing
    {kx : Qv.Q.S.κ}
    {jx : Fin (S1.T kx).stage.toThickened.genus}
    (H : Sub25BInjGlobalSelfPlumbingCert ((S1.T kx).stage.toThickened.basisB jx) (s2bZopen Qv S1))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx))) :
    ¬ (∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
      CdxUltra25BSelectedCaseA sep) := by
  rintro ⟨sep,hCaseA⟩
  let x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
    ⟨kx, ⟨Sum.inr jx, hpar sep.hG_eq⟩⟩
  exact cdxUltra25B_no_selectedCaseA_of_selfPlumbing sep x rfl H hCaseA

end Pointwise

/-- The remaining clean Whitney system factory is existential over the
actual separated witness: it need not work on a prescribed adversarial
representative, and it can use the complete closed-local stage data. -/
def CdxUltra25BSelectedCleanWhitneyChoice : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) →
        ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
          Nonempty (Sub25BInjCleanBBWhitneyData sep)

theorem cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney
    (hWhitney : CdxUltra25BSelectedCleanWhitneyChoice) :
    V0D03StageAwareCaseAChoice_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep,⟨D⟩⟩ := hWhitney η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  exact cdxUltra25B_selectedCaseA_of_cleanBBWhitney hFull sep D

#print axioms cdxUltra25B_selectedCaseA_of_cleanBBWhitney
#print axioms cdxUltra25B_no_selectedCaseA_of_wallCrossing
#print axioms cdxUltra25B_no_selectedCaseA_of_selfPlumbing
#print axioms cdxUltra25B_no_reselectedCaseA_of_wallCrossing
#print axioms cdxUltra25B_no_reselectedCaseA_of_selfPlumbing
#print axioms CdxUltra25BSelectedCleanWhitneyChoice
#print axioms cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney
end Poincare4DModern.Core
