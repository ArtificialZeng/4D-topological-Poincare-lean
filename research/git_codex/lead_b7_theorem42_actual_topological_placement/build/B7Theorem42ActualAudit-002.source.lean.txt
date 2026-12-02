import B7Theorem42ActualAccess
import Lean

/-! Exact original placement contracts and kernel dependency audit. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7Theorem42Actual
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower RootTorus blockIn rootMark lowerSpine)
open Poincare4D.Thm51Rows34 (InternalTower castTorus upperPart)
open Poincare4D.Thm51Rows34.R2 (BlockPin ComponentAccess basedUpperImage upperInternalInclusion)
open Poincare4D.Row4Design (theorem41Strong theorem42ChildReembeddings)
open Poincare4D.SmoothStageLead SeamCompression
open Poincare4D.B7GraftSource (theorem42Tree theorem42Tower rootBlock into rootKinks_eq)

run_cmd do
  let env := (← getEnv).setExporting false
  let pieces := `B7Theorem42ActualPieces
  let placement := `B7Theorem42ActualPlacement
  let access := `B7Theorem42ActualAccess
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (pieces, ``certifiedCollars, ← `(∀ Q : LevelTree, Collars Q)),
    (pieces, ``adjustedFamily, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q),
        B7BBranch.Theorem42AdjustedChildFamily K.seam (theorem42ChildReembeddings h41 G pin)
          (half Q) (half_pos Q) (half_lt_one Q))),
    (pieces, ``overlap, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)
        (a : PortIndex Q 0), range (rootMap G K) ∩ range (childMap h41 G pin K a) =
          range (fun x : RootTorus (((theorem42ChildReembeddings h41 G pin).J a).tree) =>
            childMap h41 G pin K a (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x)))),
    (pieces, ``attach, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)
        (a : PortIndex Q 0) (x : RootTorus ((theorem42ChildReembeddings h41 G pin).J a).tree),
        rootMap G K (B7GraftPaste.attachInRoot Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) a x) =
          childMap h41 G pin K a (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x))),
    (pieces, ``rootSpineFixed, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (K : Collars Q), B7GraftSource.RootSpineFixed G (rootMap G K))),
    (placement, ``pastedTower, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q),
        InternalTower Q 3 (theorem42Tree h41 G pin) 3)),
    (placement, ``actualPlacement, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        Placement h41 G pin (certifiedCollars Q))),
    (placement, ``Placement.I, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q},
        Placement h41 G pin K → InternalTower Q 3 (theorem42Tree h41 G pin) 3)),
    (placement, ``Placement.sourcePin, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q},
        Placement h41 G pin K → BlockPin (theorem42Tower h41 G pin))),
    (placement, ``Placement.root_count, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K),
        P.I.rootKinks_eq = rootKinks_eq Q (fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree))),
    (placement, ``Placement.readRoot, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K) (p : B7GraftPaste.RootBlock Q),
        P.I.into (rootBlock Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) 2 (rootVertex Q) p) = rootMap G K p)),
    (placement, ``Placement.readChild, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K) (a : PortIndex Q 0) (x : Stage ((theorem42ChildReembeddings h41 G pin).J a).tree 2),
        P.I.into (into Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) a 2 x) = childMap h41 G pin K a x)),
    (placement, ``Placement.negative_mark, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K) (x : RootTorus Q), P.I.into
          (rootBlock Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) 2 (rootVertex Q)
            (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x)) = rootMark Q 3 x)),
    (placement, ``Placement.child_mark, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K) (a : PortIndex Q 0) (x : RootTorus ((theorem42ChildReembeddings h41 G pin).J a).tree),
        P.I.into (into Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) a 2
          (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x)) =
          blockIn Q 3 0 (Nat.zero_le 3) a.1
            (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
              (compressMark (half Q a) (half_pos Q a) (half_lt_one Q a)
                (castTorus (((theorem42ChildReembeddings h41 G pin).J a).into.rootKinks_eq.trans
                  (B7A.branchRootKinks_eq Q a)) x))))),
    (placement, ``Placement.whole_image, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K), range P.I.into = range (rootMap G K) ∪ ⋃ a, range (childMap h41 G pin K a))),
    (placement, ``Placement.upper_image, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K), P.I.into '' upperPart (theorem42Tree h41 G pin) 3 = ⋃ a, range (childMap h41 G pin K a))),
    (placement, ``Placement.agreement, ← `(
      ∀ {Q : LevelTree} {h41 : theorem41Strong} {G : GeometricTower Q 3} {pin : BlockPin G} {K : Collars Q}
        (P : Placement h41 G pin K) (k : ℕ) (hk : k ≤ 2),
        P.I.Agreement G.spines (theorem42Tower h41 G pin).spines k (Nat.le_trans hk (Nat.le_succ 2)) (Nat.le_trans hk (Nat.le_succ 2)))),
    (access, ``upperHomeomorph_apply, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (x : ↥(upperPart (theorem42Tree h41 G pin) 3)),
        (upperHomeomorph h41 G pin x).val = (actualPlacement h41 G pin).I.into x.val)),
    (access, ``sourceUpperAccess, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        ComponentAccess
          (upperInternalInclusion (actualPlacement h41 G pin).I G.spines (actual_upper_off h41 G pin))
          (upperWitness h41 G pin).base)),
    (access, ``sourceBasedUpperImage_le, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G),
        basedUpperImage (sourceUpperAccess h41 G pin) ≤ basedUpperImage (upperWitness h41 G pin).oldAccess))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (moduleName, name, syntaxType) in contracts do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar && binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let literals : Array (Name × TSyntax `term) := #[
    (``half, ← `(fun (Q : LevelTree) (_ : PortIndex Q 0) => (1 / 2 : ℝ))),
    (``certifiedCollars, ← `(fun Q : LevelTree =>
      let h := SBA5.R4.stageBase_of_A2certified_and_parentR4
        ParentCollarLead.pcollA2CertifiedTargetR2_holds_nov18 SBA5.R4.parentCompatibilityTargetR4_holds Q 3
      Collars.mk (Classical.choose h) (fun s => Classical.choice (Classical.choose_spec h s)))),
    (``rootMap, ← `(fun {Q : LevelTree} (G : GeometricTower Q 3) (K : Collars Q) =>
      (B7Thinning.rootThinning (half Q) (half_pos Q) (half_lt_one Q) G (fun i => K.seam i.val)).into
        (half Q) (half_pos Q) (half_lt_one Q))),
    (``adjustedFamily, ← `(fun {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q) =>
      B7BBranch.theorem42AdjustedChildFamily h41 G pin K.seam (half Q) (half_pos Q) (half_lt_one Q))),
    (``pastedTower, ← `(fun {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q) =>
      let U := B7Thinning.rootThinning (half Q) (half_pos Q) (half_lt_one Q) G (fun i => K.seam i.val)
      let F := B7BBranch.theorem42AdjustedChildFamily h41 G pin K.seam (half Q) (half_pos Q) (half_lt_one Q)
      B7GraftPaste.internalTower Q (fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree)
        2 (U.into (half Q) (half_pos Q) (half_lt_one Q)) (fun a => (F.child a).map)
        (U.into_embedding (half Q) (half_pos Q) (half_lt_one Q))
        (fun a => (F.child a).embedding) F.pairwise_disjoint (overlap h41 G pin K) (attach h41 G pin K)
        (U.negative_mark (half Q) (half_pos Q) (half_lt_one Q))
        (U.boundary_overlap (half Q) (half_pos Q) (half_lt_one Q)) (fun a => (F.child a).avoids_boundary))),
    (``actualPlacement, ← `(fun {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) =>
      placementOfCollars h41 G pin (certifiedCollars Q)))]
  for (name, rhs) in literals do
    liftTermElabM do
      let actual := mkConst name
      let expected ← Term.elabTerm rhs (some (← Meta.inferType actual))
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      unless !expected.hasMVar && (← Meta.isDefEq actual expected) do
        throwError "Literal definition mismatch {name}"
    logInfo m!"LITERAL_DEFINITION_PASS {name}"

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7Theorem42ActualPieces, `B7Theorem42ActualPlacement, `B7Theorem42ActualAccess] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? |
      throwError "Missing module data {moduleName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected owned origin {name}"
      roots := roots.push name
    logInfo m!"OWNED_MODULE {moduleName} {data.constNames.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned constant {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Nonstandard transitive axioms for {name}: {axioms}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"

  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless seen.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
