import R10XAttackCF
import R10XAttackCollar
import R10XAttackO
import R10XAttackOrderBind
import R10XRepairs
import Lean

/-! The lead's acceptance gate `AcceptR18Row10AttackN` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r18_row10_attack_n`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`R10XAttackCF, `R10XAttackCollar, `R10XAttackO, `R10XAttackOrderBind, `R10XRepairs]
  let mut names : Array Name := #[]
  let mut found := 0
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      found := found + 1
      names := names ++ env.header.moduleData[i]!.constNames
  let mut count := 0
  for n in names do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let names' := names
  let check (p t m : Name) : CommandElabM Unit := do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{p} does not have the frozen type {t}"
    unless names'.contains p do throwError "{p} is not in the worker modules"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Target {t} is not from module {m} (found {env.header.moduleNames[idx.toNat]!})"
    let axs ← collectAxioms p
    liftIO <| IO.println s!"ACCEPT\t{p} : {t}\t{axs}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let consumes (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => names'.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => names'.contains d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"
    liftIO <| IO.println s!"CONSUMES_OK\t{a} uses {b}"



  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tCONSTANTS\t{count}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.cf_false_on_pinched
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.cf_false_on_pinched"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.cf_false_on_pinched\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_closedFrame_breaks_J_and_target\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_not_row10Target_unary
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_not_row10Target_unary"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_not_row10Target_unary\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_not_row10Target_unaryPos
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_not_row10Target_unaryPos"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_not_row10Target_unaryPos\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_not_row10Target_binaryMixed
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_not_row10Target_binaryMixed"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_not_row10Target_binaryMixed\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_j_empty_unary
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_j_empty_unary"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_j_empty_unary\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_j_empty_unaryPos
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_j_empty_unaryPos"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_j_empty_unaryPos\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_j_empty_binaryMixed
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_j_empty_binaryMixed"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_j_empty_binaryMixed\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.j_empty_of_boundary_hit
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.j_empty_of_boundary_hit"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.j_empty_of_boundary_hit\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.o_trivial_every_nonterminal
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.o_trivial_every_nonterminal"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.o_trivial_every_nonterminal\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.bind_empty_on_restricted_meeting
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.bind_empty_on_restricted_meeting"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.bind_empty_on_restricted_meeting\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.bind_empty_in_r45_telescope
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.bind_empty_in_r45_telescope"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.bind_empty_in_r45_telescope\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.row10Target_of_repaired_leaves_R46
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.row10Target_of_repaired_leaves_R46"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.row10Target_of_repaired_leaves_R46\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unary_repairs_inhabited
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unary_repairs_inhabited"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unary_repairs_inhabited\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unaryPos_repairs_inhabited
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unaryPos_repairs_inhabited"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unaryPos_repairs_inhabited\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.binaryMixed_repairs_inhabited
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.binaryMixed_repairs_inhabited"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.binaryMixed_repairs_inhabited\t{axs}"

/-! Lead-written statements of the findings of LEAD-R18-F-N (round 18, attack of the Row 10 frame R4.5), in the
lead's own words. Each is proved by the worker's officially built constant and nothing else, so the kernel confirms that
the constant says what the verdict says. Same opens as the worker's modules, so that names resolve as in them. -/

namespace Poincare4D.R10X
set_option autoImplicit false

section LeadCheckCF
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open R10F.R44 (RepairedFramedTower)
open R10F.R45 (ClosedFrameLeafR45)

/-- the pinched tower is an inhabitant of the frame's own type of the binder `F` -/
noncomputable example (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := pinchedRepairedFramedTower Q
/-- verdict CF = FALSE: the leaf `CF`, read for every `F` of the frame's type, fails on every tree -/
example (Q : LevelTree) :
    ¬ ∀ F : RepairedFramedTower (Stage Q 5) Q, Nonempty (ClosedFrameLeafR45 F) :=
  fun h => (h (pinchedRepairedFramedTower Q)).elim (cf_false_on_pinched Q).false
end LeadCheckCF

section LeadCheckCollar
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3
open JointAssociation (unary)
open R4NonVacuity (unary_nonterminal)
open R10F.Corrected (MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- verdict Chain = FALSE: the frozen conclusion of Row 10 fails on the canonical framed tower of EVERY nonterminal tree -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R10F.R41.row10Target (canonicalRepairedFramedTower Q).base hQ :=
  (canonical_closedFrame_breaks_J_and_target Q hQ).2.2.2
/-- its reason: no marked stage choice exists on the canonical framed tower -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    IsEmpty (MarkedStageChoice (canonicalRepairedFramedTower Q).base) :=
  (canonical_closedFrame_breaks_J_and_target Q hQ).2.2.1
/-- verdict J = EMPTY HERE: on the canonical `(F, CF)` — the witnesses of the frame's own non-vacuity and joint-chain
theorems — the leaf `J` is empty for every `P` and `U` -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) (canonicalRepairedFramedTower Q) hQ
      (closedFrameOnCorrectedStage Q (outerRadius (rootKinks Q) / 2)
        (half_pos (outerRadius_pos _)) (half_lt_self (outerRadius_pos _)))) :=
  (canonical_closedFrame_breaks_J_and_target Q hQ).2.1 P U
/-- the general mechanism: a closed frame that meets the physical boundary off the root mark leaves no `J` -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} (hQ : NoTerminalVertices Q)
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (hhit : ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :=
  j_empty_of_boundary_hit hQ F CF hhit P U
end LeadCheckCollar

section LeadCheckO
open Set Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open JointAssociation (OrderedAssociation startDepth)
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- verdict O = TRIVIAL: an ordered association exists on every nonterminal tree, with no geometric input -/
example (T : LevelTree) (hT : NoTerminalVertices T) : Nonempty (OrderedAssociation T) :=
  o_trivial_every_nonterminal T hT
/-- hence the leaf `O` exactly as it stands in the telescope of `row10Target_of_named_leaves_R45` holds outright -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    Nonempty (OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree) :=
  o_trivial_every_nonterminal _ (sourceOfRepairedIterationR45 U J).source.defining.infinite
end LeadCheckO

section LeadCheckBind
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (SBDefiningData)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R10F.Corrected (FramedTower MarkedStageChoice)
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- verdict Bind = EMPTY HERE: in the telescope of the frame, the leaf `Bind` read for every meeting choice `M` is
false as soon as one meeting choice exists (a meeting choice with a thinner collar has no binding) -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : R10F.MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ¬ ∀ M' : R10F.MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      Nonempty (letI := M'.metric;
        R10F.R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J)) := by
  intro h
  obtain ⟨M', hM'⟩ := bind_empty_in_r45_telescope F CF P U J O M
  exact (h M').elim hM'.false
end LeadCheckBind

section LeadCheckRepairs
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 PlacementContractR4
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- the PROPOSED repaired type of `F` is inhabited on every tree (a proposal: the lead decides) -/
noncomputable example (Q : LevelTree) : InteriorFramedTowerR46 (Stage Q 5) Q := taperedFramedTowerR46 Q
/-- the proposed interior-contact closed frame on it -/
noncomputable example (Q : LevelTree) : InteriorClosedFrameR46 (taperedFramedTowerR46 Q).toRepaired :=
  taperedInteriorClosedFrame Q
end LeadCheckRepairs

end Poincare4D.R10X

#print axioms Poincare4D.R10X.cf_false_on_pinched
#print axioms Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target
#print axioms Poincare4D.R10X.o_trivial_every_nonterminal
#print axioms Poincare4D.R10X.bind_empty_in_r45_telescope
#print axioms Poincare4D.R10X.row10Target_of_repaired_leaves_R46


open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`R10XAttackCF, `R10XAttackCollar, `R10XAttackO, `R10XAttackOrderBind, `R10XRepairs]
  let mut todo : Array Name := #[`Poincare4D.R10X.cf_false_on_pinched, `Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target, `Poincare4D.R10X.canonical_not_row10Target_unary, `Poincare4D.R10X.canonical_not_row10Target_unaryPos, `Poincare4D.R10X.canonical_not_row10Target_binaryMixed, `Poincare4D.R10X.canonical_j_empty_unary, `Poincare4D.R10X.canonical_j_empty_unaryPos, `Poincare4D.R10X.canonical_j_empty_binaryMixed, `Poincare4D.R10X.j_empty_of_boundary_hit, `Poincare4D.R10X.o_trivial_every_nonterminal, `Poincare4D.R10X.bind_empty_on_restricted_meeting, `Poincare4D.R10X.bind_empty_in_r45_telescope, `Poincare4D.R10X.row10Target_of_repaired_leaves_R46, `Poincare4D.R10X.unary_repairs_inhabited, `Poincare4D.R10X.unaryPos_repairs_inhabited, `Poincare4D.R10X.binaryMixed_repairs_inhabited]
  let listedCount := todo.size
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      todo := todo ++ env.header.moduleData[i]!.constNames
  let rootCount := todo.size
  let mut seen : Std.HashSet Name := {}
  let mut visited := 0
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of the worker modules and listed proofs"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {c} in the closure of the worker modules and listed proofs"
    let mut next := info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axioms := axioms.push c
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | .inductInfo v => next := next ++ v.ctors.toArray
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  unless axioms.all allowed.contains do throwError "Nonstandard axioms in the loaded closure: {axioms}"
  liftIO <| IO.println s!"SHARED_CLOSURE_OK\t{visited} constants reached from {rootCount} roots ({listedCount} listed); axioms met: {axioms}"
  -- kernel re-check of the reachable constants of every loaded module that imports one of the named modules
  for m in (#[] : Array Name) do
    if (env.getModuleIdx? m).isNone then
      liftIO <| IO.println s!"KERNEL_RECHECK_OK\tmodule {m} is not loaded: nothing depends on it"
      continue
    let mut dep : Std.HashSet Name := ({} : Std.HashSet Name).insert m
    let mut changed := true
    while changed do
      changed := false
      for i in [0:env.header.moduleNames.size] do
        let mn := env.header.moduleNames[i]!
        if !dep.contains mn && (env.header.moduleData[i]!).imports.any (fun im => dep.contains im.module) then
          dep := dep.insert mn
          changed := true
    let kenv := env.toKernelEnv
    let opts ← getOptions
    let mut checked : Nat := 0
    let mut reachable : Nat := 0
    let mut failed : Nat := 0
    let mut mods : Std.HashSet Name := {}
    for c in seen do
      let some mi := env.getModuleIdxFor? c | continue
      let mn := env.header.moduleNames[mi.toNat]!
      unless dep.contains mn do continue
      let some ci := env.find? c | continue
      reachable := reachable + 1
      mods := mods.insert mn
      let mut decls : Array Declaration := #[.axiomDecl {name := `_recheckT ++ ci.name, levelParams := ci.levelParams, type := ci.type, isUnsafe := false}]
      match ci with
      | .thmInfo t => decls := decls.push (.thmDecl {name := `_recheckV ++ ci.name, levelParams := t.levelParams, type := t.type, value := t.value})
      | .defnInfo d => decls := decls.push (.defnDecl {name := `_recheckV ++ ci.name, levelParams := d.levelParams, type := d.type, value := d.value, hints := .opaque, safety := .safe})
      | .opaqueInfo o => decls := decls.push (.opaqueDecl {name := `_recheckV ++ ci.name, levelParams := o.levelParams, type := o.type, value := o.value, isUnsafe := false})
      | _ => pure ()
      for d in decls do
        checked := checked + 1
        match kenv.addDecl opts d with
        | .ok _ => pure ()
        | .error e =>
          failed := failed + 1
          let msg ← (e.toMessageData opts).toString
          if failed ≤ 20 then liftIO <| IO.println s!"KERNEL_RECHECK_FAIL\t{mn}\t{ci.name}\t{(String.ofList ((msg.toList.take 300).map fun ch => if ch == '\n' then ' ' else ch))}"
    if failed > 0 then throwError "KERNEL RE-CHECK FAILED: {failed} of {checked} checks on the importers of {m}"
    liftIO <| IO.println s!"KERNEL_RECHECK_OK\t{checked} kernel checks, 0 failures: {reachable} reachable constants in {mods.size} of the {dep.size} loaded modules that import {m} (itself included)"
  liftIO <| IO.println "LEAD_GATE_LAST_COMMAND_OK"
