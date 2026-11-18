import B7OffSeamTarget
import B7OffSeamDepth
import B7OffSeamCompare
import B7OffSeamRooms
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7OffSeam Poincare4D.SmoothStageLead
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.Row4Design (theorem41Strong branchSet)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.B7Theorem42Actual Poincare4D.B7Thinning Poincare4D.B7BBranch
open Poincare4D.B7RimGerm (graftPortSeam originalPortSeam)
open Poincare4D.B7SectorSplice (Scale Fits tube formula)
open Poincare4D.B7FullRim (placedRadius)
open Poincare4D.SSRimCharts (forwardNormal)
open Poincare4D.SmoothStageLead.SeamCompression
open DifferentialGeometry.Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7OffSeamNative, ``old_root_cylinder, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : RootPositive Q) (t : unitInterval),
        let S := rootSpine G
        let b := ((cylinderMotion (Q := Q)).move (t,p)).2
        oldMap h41 G pin (B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q)
          (S.cylinder (mappingCylinderProduct S.collapse (p,t)))) =
          rootIn Q (S.cylinder (mappingCylinderProduct S.collapse
            (b,scaledTime (cylinderScale (Q := Q)).scale (cylinderScale (Q := Q)).pos
              (cylinderScale (Q := Q)).le_one (b,t)))))),
    (`B7OffSeamChild, ``old_child_strip, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) (x : Stage (OldChild h41 G pin a) 2) {q : Ambient},
        q ∈ strip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a) →
        unadjusted h41 G pin a x = (oldHost a).Γ q →
        oldMap h41 G pin (B7GraftSource.into Q (ChildTree h41 G pin) a 2 x) =
          (oldHost a).Γ (compressCoord (stripHeight h41 G pin a) (half Q a) q))),
    (`B7OffSeamObstruction, ``old_root_depthZero_bound, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3) (a : PortIndex Q 0) {q : Ambient},
        q.1.im = 0 → ‖q.2‖ ≤ (originalPortSeam Q 2 a).delta →
        (oldHost a).Γ q ∈ range (rootMap G (certifiedCollars Q)) →
        ‖q.2‖ ≤ placedRadius a)),
    (`B7OffSeamDepth, ``exposed_parent_old_depth, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) {B' : StageBase (OldSource h41 G pin) 3}
        (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
        {q : Ambient} {τ : ℝ},
        q ∈ seamModel (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta C'.ε →
        q.1.im ≤ 0 →
        ¬ (q.1.im = 0 ∧ ‖q.2‖ ≤ (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta) →
        C'.Γ q ∈ rootRoom h41 G pin a τ →
        (oldCoordinates a τ (oldMap h41 G pin (C'.Γ q))).1.im < 0)),
    (`B7OffSeamCompare, ``compression_smooth_rank, ← `(
      ∀ {h lam : ℝ} {q : Ambient}, 0 < scale h lam q.1.im →
        ContDiffAt ℝ ∞ (compressCoord h lam) q ∧
          Injective (fderiv ℝ (compressCoord h lam) q))),
    (`B7OffSeamCompare, ``child_affine_compare, ← `(
      ∀ {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) {B' : StageBase (OldSource h41 G pin) 3}
        (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
        {P : Scale} {η : ℝ}, Fits P C' (oldHost a) (placedRadius a) η →
        ∀ (x : Stage (OldChild h41 G pin a) 2) {q u : Ambient},
          q ∈ tube C' η →
          P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta q‖ →
          u ∈ strictStrip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a) →
          unadjusted h41 G pin a x = (oldHost a).Γ u →
          C'.Γ q = B7GraftSource.into Q (ChildTree h41 G pin) a 2 x →
          let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
          let k := scale (stripHeight h41 G pin a) (half Q a) u.1.im
          let R := placedRadius a + P.lam * (‖q.2‖ - delta)
          formula C' (oldHost a) P (placedRadius a) η (C'.Γ q) = oldMap h41 G pin (C'.Γ q) ↔
            ∃ j : ℤ, u.1.re = q.1.re + j ∧ u.1.im = P.lam * q.1.im ∧
              k * ‖u.2‖ = R ∧ k • u.2 = (R / ‖q.2‖) • q.2)),
    (`B7OffSeamRooms, ``exists_branchRooms, ← `(
      ∀ (Q : LevelTree), ∃ U : PortIndex Q 0 → Set (Stage Q 3),
        (∀ a, IsOpen (U a) ∧ branchSet Q 2 a ⊆ U a) ∧
          Pairwise (fun a b => Disjoint (U a) (U b)))),
    (`B7OffSeamTarget, ``wideAgreementObstruction_holds, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) {B' : StageBase (OldSource h41 G pin) 3}
        (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
        {P : Scale} {η : ℝ}, Fits P C' (oldHost a) (placedRadius a) η →
        ∀ τ θ : ℝ, ∃ U : Set (Stage (OldSource h41 G pin) 3),
          IsOpen U ∧ U.Nonempty ∧ U ⊆ B7SpliceRank.patch C' η τ θ ∧
          ∀ x ∈ U, P.b < ‖B7SpliceRank.rawNormal C' τ θ x‖ ∧
            formula C' (oldHost a) P (placedRadius a) η x ≠ (actualPlacement h41 G pin).I.into x))]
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
    let actual ← liftTermElabM <| Meta.whnf info.type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos actual == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq actual expected) do
      throwError "Exact type mismatch for {name}:\nactual: {actual}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let modules := #[`B7OffSeamNative, `B7OffSeamChild, `B7OffSeamObstruction,
    `B7OffSeamChart, `B7OffSeamDepth, `B7OffSeamCompare, `B7OffSeamRooms, `B7OffSeamTarget]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for moduleName in modules do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing import {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    let mut owned : Nat := 0
    for name in data.constNames do
      let some origin := env.getModuleIdxFor? name | throwError "Missing owned origin {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if origin.toNat != idx.toNat then
        -- Lean may serialize a lazily generated equation again in a consumer.
        -- Accept the extra export only if its original owner is in this audit
        -- and its raw type, body and safety flags equal the audited declaration.
        let some raw := data.constants.find? (fun decl => decl.name == name)
          | throwError "Missing raw duplicate {name}"
        unless modules.any (fun mod => (env.getModuleIdx? mod).map ModuleIdx.toNat == some origin.toNat) &&
            raw.isTheorem && info.isTheorem && raw.type == info.type &&
            raw.levelParams == info.levelParams && raw.value? true == info.value? true &&
            !raw.isUnsafe && !raw.isPartial do
          throwError "Unexpected owned origin or different duplicate for {name}"
        logInfo m!"IDENTICAL_GENERATED_EXPORT {moduleName} {name}"
      else
        if info.isAxiom || info.isUnsafe || info.isPartial ||
            (Lean.Compiler.getImplementedBy? env name).isSome then
          throwError "Unaccepted owned declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do
          throwError "Nonstandard transitive axioms for {name}: {axioms}"
        logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"
        roots := roots.push name
        owned := owned + 1
    logInfo m!"MODULE_PASS {moduleName} owned={owned}"

  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      if #[`Poincare4D.Row4Design.Graft, `Poincare4D.Row4Design.graftTarget,
          `Poincare4D.Row4Design.theorem42Strong, `Poincare4D.Row4Design.graftPi1Target].contains name then
        throwError "Unexpected whole-graft dependency {name}"
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unaccepted closure declaration {name}"
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        overrides := overrides.push name
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo value => #[value.value]
        | .defnInfo value => #[value.value]
        | .opaqueInfo value => #[value.value]
        | .recInfo value => value.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo value => value.all ++ value.ctors
        | .ctorInfo value => [value.induct]
        | .recInfo value => value.all ++ value.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless visited.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless visited.contains dependency do
            pending := pending.push dependency
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  let suppliers : Array (Name × Name) := #[
    (`B7Theorem42ActualPlacement, ``actualPlacement),
    (`B7RootThinning, ``rootThinning),
    (`B7RootOverlap, ``RootThinning.old_overlap),
    (`B7CylinderMotion, ``verticalCylinder_product),
    (`B7AdjustedChild, ``adjustChild),
    (`B7BSeamCollarCompression, ``compressionMap_apply),
    (`B7BPastedBranch, ``pasted_on_strip),
    (`B7BBranchStrip, ``branch_inter_collarBelow),
    (`B7SectorCollar, ``B7SectorSplice.lift_far),
    (`B7SectorPaste, ``B7SectorSplice.formula_rep),
    (`B7FullRimCoordinates, ``B7FullRim.eq_shift_of_collar),
    (`B7SpliceRankManifold, ``B7SpliceRank.rankTarget_holds),
    (`B7SpliceRankAtlas, ``B7SpliceRank.canonicalOriginal_eq_on_rim),
    (`SSRimCompat, ``SSRimCompat.crossing_apply_val)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
