import H3OriginalLensFilling
import Lean

open Lean Meta Elab Command
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.WholeWhitneyCollar (Lens lensDiam lensUpper BoundaryComparison)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead retainedWhitneyLensFillingTarget_holds)
open Poincare4D.WhitneyBoundaryCircle (firstHalf secondHalf)

namespace Poincare4D.H3.OriginalSheetPair

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Expected official Lean 4.35.0"
  let halfReads := ``physicalCircle_retained_half_reads
  let filling := ``originalLensFilling_holds
  let env := (← getEnv).setExporting false

  for (n, module) in #[
      (halfReads, `H3OriginalLensFilling),
      (filling, `H3OriginalLensFilling),
      (``originalLensFillingTarget, `H3OriginalLensFillingRaw),
      (``physicalCircle, `H3OriginalSheetPairRaw),
      (``physicalCircle_holds, `H3OriginalPhysicalCircle),
      (``original_descending_embedding, `H3OriginalSheetPair),
      (``original_ascending_embedding, `H3OriginalSheetPair),
      (``originalCircleNullity_holds, `H3OriginalCircleNullity),
      (``BoundaryComparison, `WholeCollarTarget),
      (``retainedWhitneyCircleRead, `RetainedWhitneyLensFillingTarget),
      (``retainedWhitneyLensFillingTarget_holds, `RetainedWhitneyLensFillingCore)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let actualModule := env.header.moduleNames[ix.toNat]!
    unless actualModule == module do
      throwError "Wrong owner for {n}: expected {module}, got {actualModule}"
    logInfo m!"SUPPLIER_PASS {module} {n}"

  for (n, deps) in #[
      (halfReads, #[``physicalCircle_holds, ``original_descending_embedding,
        ``original_ascending_embedding]),
      (filling, #[halfReads, ``originalCircleNullity_holds,
        ``retainedWhitneyLensFillingTarget_holds])] do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    for dep in deps do
      unless info.value.getUsedConstants.contains dep do
        throwError "{n} does not directly use {dep}"
    logInfo m!"DIRECT_USES_PASS {n}"

  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      let actual ← inferType (← mkConstWithFreshMVarLevels n)
      unless !expected.hasMVar && (← isDefEq actual expected) do
        throwError "Exact type mismatch at {n}: {actual}"
      logInfo m!"EXACT_TYPE_PASS {n}"
    check halfReads (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}
      (B : BSystem T i) (p : SheetPair B.signs),
      (∀ t : unitInterval, physicalCircle p (firstHalf t) = B.d p.k (p.dArc t)) ∧
      (∀ t : unitInterval, physicalCircle p (secondHalf t) =
        B.a p.j (p.aArc (unitInterval.symm t)))))
    check filling (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}
      (B : BSystem T i) (p : SheetPair B.signs),
      ∃ (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F : C(Lens,T.N i 7)),
        BoundaryComparison χ ∧
        (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
          physicalCircle p (retainedWhitneyCircleRead z)) ∧
        (∀ z : Lens, F z = D (χ z)) ∧
        (∀ t : unitInterval, F (lensDiam t) = B.d p.k (p.dArc t)) ∧
        (∀ t : unitInterval, F (lensUpper t) = B.a p.j (p.aArc (unitInterval.symm t)))))

  let mut roots : Array Name := #[]
  for module in #[`H3OriginalLensFillingRaw, `H3OriginalLensFilling] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless (runtime.contains (n,impl)) && env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n,impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms physicalCircle_retained_half_reads
#print axioms originalLensFilling_holds

end Poincare4D.H3.OriginalSheetPair
