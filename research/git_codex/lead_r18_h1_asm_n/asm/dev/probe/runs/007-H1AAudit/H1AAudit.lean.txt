import H1AClose
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr

/-!
Audit probe for `H1AClose`:
1. Checks every constant declared in `H1AClose` (no axioms, no unsafe/partial/implemented_by,
   no `_unsafe_rec`).
2. Walks the full transitive kernel dependency closure of all constants in `H1AClose`
   (only `propext`, `Classical.choice`, `Quot.sound`; nothing unsafe/partial).
3. Verifies exact theorem status, universe params, binder infos, and defEq types of T1–T3.
4. Prints `#print axioms` for T1–T3.
-/
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1AAudit

open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

def T1_spec : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (_h : M ≃ₕ Sphere4) (p : M),
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧ H1Target R

example : T1_spec := @Poincare4D.H1A.exists_anchored_h1Target

open Lean Elab Command Meta in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedModules : Array Name := #[`H1AClose]

  -- 1. Collect and inspect all owned constants
  let mut owned : Array Name := #[]
  for m in ownedModules do
    let some idx := env.header.moduleNames.idxOf? m
      | throwError "Missing owned module {m}"
    let cnames := env.header.moduleData[idx]!.constNames
    logInfo m!"MODULE {m} declarations={cnames.size} names={cnames}"
    for n in cnames do
      let some ci := env.find? n | throwError "Missing owned constant {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome ||
          (n.toString.splitOn "_unsafe_rec").length > 1 then
        throwError "Rejected owned constant: {n}"
      owned := owned.push n

  -- 2. Full transitive kernel dependency closure of all owned constants
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut stack : Array Name := owned
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      let some ci := env.find? name | throwError "Unknown constant in closure: {name}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial constant in closure: {name}"
      seen := seen.insert name
      for c in ci.type.getUsedConstants do
        unless seen.contains c do stack := stack.push c
      if let some val := ci.value? (allowOpaque := true) then
        for c in val.getUsedConstants do
          unless seen.contains c do stack := stack.push c
      match ci with
      | .inductInfo v =>
        for c in v.all do unless seen.contains c do stack := stack.push c
        for c in v.ctors do unless seen.contains c do stack := stack.push c
      | .ctorInfo v =>
        unless seen.contains v.induct do stack := stack.push v.induct
      | .recInfo v =>
        for c in v.all do unless seen.contains c do stack := stack.push c
        for rule in v.rules do
          unless seen.contains rule.ctor do stack := stack.push rule.ctor
          for c in rule.rhs.getUsedConstants do
            unless seen.contains c do stack := stack.push c
      | .axiomInfo _ =>
        unless allowed.contains name do
          throwError "Nonstandard axiom in closure: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  logInfo m!"CLOSURE PASS: owned={owned.size}, closure={seen.size}, axioms={axioms.toArray}"

  -- 3. Verify exact types, theorem kind, levelParams, and binder infos of T1, T2, T3
  let some ciI4 := env.find? `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed
    | throwError "Missing I4V.exists_anchored_i4_closed"
  let some ciMaster := env.find? `Poincare4D.H345.poincare_of_all_named_leaves_R4
    | throwError "Missing Poincare4D.H345.poincare_of_all_named_leaves_R4"
  let some ciT1 := env.find? `Poincare4D.H1A.exists_anchored_h1Target
    | throwError "Missing T1"
  let some ciT2 := env.find? `Poincare4D.H1A.ownH1LeavesR22_holds
    | throwError "Missing T2"
  let some ciT3 := env.find? `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed
    | throwError "Missing T3"
  for (lbl, ci) in #[("T1", ciT1), ("T2", ciT2), ("T3", ciT3)] do
    match ci with
    | .thmInfo _ => pure ()
    | _ => throwError "{lbl} is not a theorem"
  if !ciT1.levelParams.isEmpty then throwError "T1 unexpected levelParams {ciT1.levelParams}"
  if !ciT2.levelParams.isEmpty then throwError "T2 unexpected levelParams {ciT2.levelParams}"
  if ciMaster.levelParams != ciT3.levelParams then
    throwError "T3 levelParams mismatch: master={ciMaster.levelParams} vs T3={ciT3.levelParams}"
  let i4Consts := ciI4.type.getUsedConstants
  for c in ciT1.type.getUsedConstants do
    unless i4Consts.contains c do
      throwError "T1 uses constant {c} not in I4V.exists_anchored_i4_closed"
  liftTermElabM do
    Meta.withTransparency .reducible do
      let some t1SpecVal := (← getConstInfo `Poincare4D.H1AAudit.T1_spec).value?
        | throwError "Missing T1_spec value"
      unless ← Meta.isDefEq ciT1.type t1SpecVal do
        throwError "T1 type mismatch vs T1_spec"
      unless ← Meta.isDefEq ciT2.type (mkConst `Poincare4D.H345.OwnH1LeavesR22) do
        throwError "T2 type mismatch vs OwnH1LeavesR22"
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
            throwError "T3 type does not match master with OwnH1LeavesR22 removed"
          for i in [:7] do
            let biM ← xsMaster[if i < 4 then i else i + 1]!.fvarId!.getBinderInfo
            let bi3 ← xsT3[i]!.fvarId!.getBinderInfo
            if biM != bi3 then
              throwError "T3 binder info mismatch at index {i}"
  logInfo "H1AAudit ALL_CHECKS PASS"

#print axioms Poincare4D.H1A.exists_anchored_h1Target
#print axioms Poincare4D.H1A.ownH1LeavesR22_holds
#print axioms Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed

end Poincare4D.H1AAudit
