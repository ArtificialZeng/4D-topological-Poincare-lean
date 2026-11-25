import R10XRefuteBind
import R10XRefuteCF
import R10XRefuteJ
import R10XRepairsR2
import R10XSurvivingProbes
import R10XTaperedFrameR2
import Lean

/-! The lead's acceptance gate `AcceptR18Row10AttackC` for the worker scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row10_attack_c`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`R10XRefuteBind, `R10XRefuteCF, `R10XRefuteJ, `R10XRepairsR2, `R10XSurvivingProbes, `R10XTaperedFrameR2]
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
  let p : Name := `Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.pinchedRepairedFramedTower_row10Target_false
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.pinchedRepairedFramedTower_row10Target_false"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.pinchedRepairedFramedTower_row10Target_false\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unary_pinched_closedFrame_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unary_pinched_closedFrame_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unary_pinched_closedFrame_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unaryPos_pinched_closedFrame_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unaryPos_pinched_closedFrame_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unaryPos_pinched_closedFrame_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.binaryMixed_pinched_closedFrame_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.binaryMixed_pinched_closedFrame_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.binaryMixed_pinched_closedFrame_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_closedFrame_extra_boundary_point
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_closedFrame_extra_boundary_point"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_closedFrame_extra_boundary_point\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_repairedBallIteration_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_repairedBallIteration_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_repairedBallIteration_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_row10Target_false
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_row10Target_false"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_row10Target_false\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unary_canonical_repairedBallIteration_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unary_canonical_repairedBallIteration_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unary_canonical_repairedBallIteration_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unaryPos_canonical_repairedBallIteration_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unaryPos_canonical_repairedBallIteration_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unaryPos_canonical_repairedBallIteration_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.binaryMixed_canonical_repairedBallIteration_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.binaryMixed_canonical_repairedBallIteration_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.binaryMixed_canonical_repairedBallIteration_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.row10Target_of_corrected_row10Target
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.row10Target_of_corrected_row10Target"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.row10Target_of_corrected_row10Target\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.sphereResidualOn_iff_of_other_chart
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.sphereResidualOn_iff_of_other_chart"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.sphereResidualOn_iff_of_other_chart\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.row10Target_of_named_leaves_R2
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.row10Target_of_named_leaves_R2"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.row10Target_of_named_leaves_R2\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.joint_chain_R2
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.joint_chain_R2"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.joint_chain_R2\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.canonical_joint_chain_R2
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.canonical_joint_chain_R2"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.canonical_joint_chain_R2\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.unaryPos_joint_chain_R2
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.unaryPos_joint_chain_R2"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.unaryPos_joint_chain_R2\t{axs}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := `Poincare4D.R10X.binaryMixed_joint_chain_R2
  let some _ := env.find? p | throwError "missing root Poincare4D.R10X.binaryMixed_joint_chain_R2"
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"

  liftIO <| IO.println s!"ROOT_OK\tPoincare4D.R10X.binaryMixed_joint_chain_R2\t{axs}"

/-! Lead-written statements of the findings of LEAD-R18-F-C (round 18, attack of the Row 10 frame R4.5), in the
lead's own words — the SAME statements as for LEAD-R18-F-N wherever both sessions made the finding. Each is proved by
the worker's officially built constant and nothing else. Same opens as the worker's modules. -/

namespace Poincare4D.R10X
set_option autoImplicit false

section LeadCheckCF
open Set Metric Topology Filter Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 (Stage ClosedCollar)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- the pinched tower is an inhabitant of the frame's own type of the binder `F` -/
noncomputable example (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := pinchedRepairedFramedTower Q
/-- verdict CF = FALSE: the leaf `CF`, read for every `F` of the frame's type, fails on every tree -/
example (Q : LevelTree) :
    ¬ ∀ F : RepairedFramedTower (Stage Q 5) Q, Nonempty (ClosedFrameLeafR45 F) :=
  fun h => (h (pinchedRepairedFramedTower Q)).elim (pinchedRepairedFramedTower_closedFrame_empty Q).false
/-- and the frozen conclusion of Row 10 fails on that tower -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (pinchedRepairedFramedTower Q).base hQ :=
  pinchedRepairedFramedTower_row10Target_false Q hQ
end LeadCheckCF

section LeadCheckJ
open Set Metric Topology Filter Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos bandRadius)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (Stage blockIn rootMark ClosedCollar RootTorus standardMark
  fullParameter blockBoundary openSeams physicalBoundary)
open FiniteCorrectedOuterMark (markingTwist markingTwist_norm)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- verdict Chain = FALSE: the frozen conclusion of Row 10 fails on the canonical framed tower of EVERY nonterminal tree -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (canonicalRepairedFramedTower Q).base hQ :=
  canonical_row10Target_false Q hQ
/-- EVERY closed frame of the canonical tower meets the physical boundary off the root mark -/
example (Q : LevelTree) (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q)) :
    ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5) :=
  canonical_closedFrame_extra_boundary_point Q CF
/-- verdict J = FALSE on the frame's own canonical tower: empty for EVERY closed frame, every `P`, every `U` -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q)
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) (canonicalRepairedFramedTower Q) hQ CF) :=
  canonical_repairedBallIteration_empty Q hQ CF P U
end LeadCheckJ

section LeadCheckBind
open Set Metric Topology Filter Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (SBDefiningData)
open JointAssociation (OrderedAssociation)
open ActualBetaDesignR4 (BetaPresentationR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- verdict Bind = FALSE: in the telescope of the frame, the leaf `Bind` read for every meeting choice `M` is false as
soon as one meeting choice exists (a meeting choice with a thinner collar has no binding) -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ¬ ∀ M' : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      Nonempty (letI := M'.metric;
        R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J)) := by
  intro h
  obtain ⟨M', hM'⟩ := exists_narrowed_meeting_on_repairedPlacement_empty U CF J O M
  exact (h M').elim hM'.false
end LeadCheckBind

section LeadCheckProbes
open Set Metric Topology Filter Function
open scoped OnePoint ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open JointAssociation (unary OrderedAssociation startDepth)
open PlacementContractR3 (SBDefiningData GeometricTower physicalBoundary lowerSpine)
open ActualBetaDesignR4 (BetaPresentationR4 betaSphereMapR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- conclusion check: the conclusion of the EARLIER corrected frame (four spines, the one the master frame reads)
implies the conclusion of R4.1–R4.5 (three spines) — the frame R4.5 concludes the WEAKER statement -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : Corrected.FramedTower N Q}
    {hQ : NoTerminalVertices Q} (h : Corrected.row10Target F hQ) : R41.row10Target F hQ :=
  row10Target_of_corrected_row10Target h
/-- SURVIVES evidence for `B8`: the residual does not depend on the chosen sphere chart of the source -/
example {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)
    (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere) (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s₁ t ↔ SphereResidualOn B s₂ t :=
  sphereResidualOn_iff_of_other_chart B s₁ s₂ t
end LeadCheckProbes

section LeadCheckRepairs
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree rootVertex rootVertex_unique)
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)
open PlacementContractR3 (Stage blockIn rootMark rootOpen ClosedCollar RootTorus standardMark
  collarRestriction fullParameter physicalBoundary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- the PROPOSED repaired type of `F` is inhabited on every tree (a proposal: the lead decides) -/
noncomputable example (Q : LevelTree) : CollaredFramedTowerR2 (Stage Q 5) Q := taperedCollaredFramedTowerR2 Q
end LeadCheckRepairs

end Poincare4D.R10X

#print axioms Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty
#print axioms Poincare4D.R10X.canonical_repairedBallIteration_empty
#print axioms Poincare4D.R10X.canonical_row10Target_false
#print axioms Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty
#print axioms Poincare4D.R10X.row10Target_of_named_leaves_R2


open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`R10XRefuteBind, `R10XRefuteCF, `R10XRefuteJ, `R10XRepairsR2, `R10XSurvivingProbes, `R10XTaperedFrameR2]
  let mut todo : Array Name := #[`Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty, `Poincare4D.R10X.pinchedRepairedFramedTower_row10Target_false, `Poincare4D.R10X.unary_pinched_closedFrame_empty, `Poincare4D.R10X.unaryPos_pinched_closedFrame_empty, `Poincare4D.R10X.binaryMixed_pinched_closedFrame_empty, `Poincare4D.R10X.canonical_closedFrame_extra_boundary_point, `Poincare4D.R10X.canonical_repairedBallIteration_empty, `Poincare4D.R10X.canonical_row10Target_false, `Poincare4D.R10X.unary_canonical_repairedBallIteration_empty, `Poincare4D.R10X.unaryPos_canonical_repairedBallIteration_empty, `Poincare4D.R10X.binaryMixed_canonical_repairedBallIteration_empty, `Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty, `Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty, `Poincare4D.R10X.row10Target_of_corrected_row10Target, `Poincare4D.R10X.sphereResidualOn_iff_of_other_chart, `Poincare4D.R10X.row10Target_of_named_leaves_R2, `Poincare4D.R10X.joint_chain_R2, `Poincare4D.R10X.canonical_joint_chain_R2, `Poincare4D.R10X.unaryPos_joint_chain_R2, `Poincare4D.R10X.binaryMixed_joint_chain_R2]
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
