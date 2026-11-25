import I4VCloseI4
import I3WConclusion
import I5XCircleClosure
import H345MasterR4
import Lean

#check @Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds
#check @Poincare4D.H1.Handle.I3W.i3GeometryW_holds
#check @Poincare4D.H1.Handle.I5X.i5GeometryW_holds
#check @Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed
#check @Poincare4D.H345.OwnH1LeavesR22
#check @Poincare4D.H345.poincare_of_all_named_leaves_R4

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1A

open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

theorem exists_anchored_h1Target
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧ H1Target R := by
  obtain ⟨c, hc, U, R, init, meets, _, hasm⟩ := I4V.exists_anchored_i4_closed h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets,
    hasm (I3W.i3GeometryW_holds R) (I5X.i5GeometryW_holds R)⟩

theorem ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22 :=
  fun N _ _ _ _h p c hc _U seed =>
    let : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
    let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
    ⟨I3W.i3GeometryW_holds (H1F.anchoredOriginalRealization seed),
      I4V.i4GeometryWR22_holds (H1F.anchoredOriginalRealization seed),
      I5X.i5GeometryW_holds (H1F.anchoredOriginalRealization seed)⟩

universe u

theorem poincare_of_named_leaves_R4_h1_closed
    (LabelsAdmissible : Poincare4D.H2F.Diagram106Labels → Prop)
    (labels : Poincare4D.H2F.Diagram106Labels) (_labels : LabelsAdmissible labels)
    (K : Poincare4D.H345.R4.H3Policy labels)
    (h2 : Poincare4D.H345.OwnH2LeavesR2 labels)
    (h345 : Poincare4D.H345.R4.OwnH345LeavesR4 K)
    (h67 : Poincare4D.H345.R4.OwnH67LeavesR4 K) :
    Poincare4D.Section10Skeleton.H9Target.{u} :=
  Poincare4D.H345.poincare_of_all_named_leaves_R4.{u} LabelsAdmissible labels _labels K
    ownH1LeavesR22_holds h2 h345 h67

#print axioms Poincare4D.H1A.exists_anchored_h1Target
#print axioms Poincare4D.H1A.ownH1LeavesR22_holds
#print axioms Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let some ciI4 := env.find? `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed
    | throwError "Missing I4V.exists_anchored_i4_closed"
  let some ciMaster := env.find? `Poincare4D.H345.poincare_of_all_named_leaves_R4
    | throwError "Missing master theorem"
  let some ciT1 := env.find? `Poincare4D.H1A.exists_anchored_h1Target
    | throwError "Missing T1"
  let some ciT2 := env.find? `Poincare4D.H1A.ownH1LeavesR22_holds
    | throwError "Missing T2"
  let some ciT3 := env.find? `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed
    | throwError "Missing T3"
  -- Verify T1 uses only constants already present in I4V.exists_anchored_i4_closed
  let i4Consts := ciI4.type.getUsedConstants
  for c in ciT1.type.getUsedConstants do
    unless i4Consts.contains c do
      throwError "T1 uses constant {c} not in I4V.exists_anchored_i4_closed"
  for req in #[`Poincare4D.H1.Handle.H1F.InitialExhaustionMeetsSides,
      `Poincare4D.H1.Handle.stagesMeetFrontier, `Poincare4D.H1.H1Target,
      `Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization] do
    unless ciT1.type.getUsedConstants.contains req do
      throwError "T1 missing expected constant {req}"
  if ciMaster.levelParams != ciT3.levelParams then
    throwError "Level params mismatch: master={ciMaster.levelParams} vs T3={ciT3.levelParams}"
  liftTermElabM do
    let t2Expected := mkConst `Poincare4D.H345.OwnH1LeavesR22
    unless ← Meta.isDefEq ciT2.type t2Expected do
      throwError "T2 type mismatch"
    Meta.forallTelescope ciMaster.type fun xsMaster bodyMaster => do
      Meta.forallTelescope ciT3.type fun xsT3 _bodyT3 => do
        if xsMaster.size != 8 || xsT3.size != 7 then
          throwError "Unexpected binder counts: master={xsMaster.size}, T3={xsT3.size}"
        let h1Ty ← Meta.inferType xsMaster[4]!
        unless ← Meta.isDefEq h1Ty (mkConst `Poincare4D.H345.OwnH1LeavesR22) do
          throwError "Master binder 4 is not OwnH1LeavesR22"
        let keptMaster := xsMaster.extract 0 4 ++ xsMaster.extract 5 8
        let expectedT3 ← Meta.mkForallFVars keptMaster bodyMaster
        unless ← Meta.isDefEq ciT3.type expectedT3 do
          throwError "T3 type does not match master with h1 removed"
        for i in [:7] do
          let biM ← xsMaster[if i < 4 then i else i + 1]!.fvarId!.getBinderInfo
          let bi3 ← xsT3[i]!.fvarId!.getBinderInfo
          if biM != bi3 then
            throwError "Binder info mismatch at index {i}"
    logInfo "H1AProbe EXACT_SIGNATURES PASS"

end Poincare4D.H1A
