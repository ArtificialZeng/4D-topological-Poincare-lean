import IdealDecompositionAdapterTarget
import DesignDecompositionRoot
import IdealPathDesign
import Lean

open Poincare4D.IdealAdapter
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.ActualDepthDesign (rootN)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)

-- Elaboration checks only; no theorem declaration or proof of a target.
#check fun (T : LevelTree) (F : SupportedFamily Parameters Parameters) (h : IsParameterAdapter T F) =>
  decompositionHomeomorph_holds F (parent T) (standardTube T) (idealTube T) h.tubes
#check fun (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T))) (h : IsRootAdapter T F) =>
  decompositionHomeomorph_holds F (parent T) (rootStandardTube T) (rootIdealTube T) h.tubes

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`IdealOneStepAdapterTarget, `IdealTreeAdapterTarget, `IdealDecompositionAdapterTarget]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe declaration: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Unexpected axioms: {n}: {axs}"
        counts := counts.insert m (counts.getD m 0 + 1)
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations found for {m}"
    liftIO <| IO.println s!"STATEMENT_ONLY_SAFE_STD3 {m} {counts.getD m 0}"
  for n in #[`Poincare4D.IdealAdapter.oneStepAdapterTarget, `Poincare4D.IdealAdapter.treePathDesignTarget,
      `Poincare4D.IdealAdapter.treeTubeAdapterTarget, `Poincare4D.IdealAdapter.decompositionAdapterTarget] do
    let some ci := env.find? n | throwError "Missing proposition: {n}"
    unless ci.type == mkSort .zero do throwError "Target is not Prop: {n}"
    let .defnInfo _ := ci | throwError "Target is not a proposition definition: {n}"
    liftIO <| IO.println s!"UNPROVED_PROP_DEFINITION {n}"
