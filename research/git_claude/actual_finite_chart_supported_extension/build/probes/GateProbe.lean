import ChartSupportedExtension
import ChartSupportedExtensionRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ChartSupportedExtensionTarget` and `ChartSupportedExtensionRaw`, the proof `ChartSupportedExtension`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a non-canonical import (including root's GP-b and interior-atlas scopes).

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - DG's `exists_homeomorph_extension_of_isOpenEmbedding`, reused;
  - the canonical `chartMap`, `sourceSet`, `isOpenEmbedding_chartMap`, `isOpen_sourceSet`,
    `chartMap_not_mem_boundary` and `exists_chartMap`;
  - `FiniteKinkBoundary.boundarySet`, `Homeomorph.subtype`, `Subtype.isCompact_iff` and `closure_minimal`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: an unconditional ambient move, Stage PS, framing, changed `C_j` arcs, 4.3, DET. -/

#print axioms Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartSupportedExtensionGate
open Poincare4D.ActualFiniteChartSupportedExtensionNext
open Poincare4D.ActualFiniteChartSupportedExtensionProof (finiteChartSupportedExtensionTarget_holds)

example : finiteChartSupportedExtensionTarget := finiteChartSupportedExtensionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_finiteChartSupportedExtension : finiteChartSupportedExtensionTarget :=
  finiteChartSupportedExtensionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw finiteChartSupportedExtensionTarget_holds

end Poincare4D.ActualFiniteChartSupportedExtensionGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ChartSupportedExtensionTarget, `ChartSupportedExtensionRaw,
    `ChartSupportedExtension, `GateChartSupportedExtension]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateChartSupportedExtension
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let root := `Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds
  unless env.contains root do throwError "Missing producer"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        -- the kernel already rejects unsafe constants in theorems; `implemented_by` there is core compiler data
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core) besides the owned modules
  let canonRoots : Array Name := #[`Poincare4D, `DifferentialGeometry, `Mathlib, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      throwError "Non-canonical import: {m}"
  liftIO <| IO.println "IMPORTS\tcanonical only (Poincare4D/DG/Mathlib/core)"
  for m in [`SupportedTranslationMain, `SupportedTranslationCore, `SupportedTranslationTarget,
      `FiniteInteriorSmoothMain] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding,
    `Poincare4D.FiniteOrientationTransitions.chartMap,
    `Poincare4D.FiniteOrientationTransitions.sourceSet,
    `Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap,
    `Poincare4D.FiniteOrientationTransitions.isOpen_sourceSet,
    `Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary,
    `Poincare4D.FiniteOrientationTransitions.exists_chartMap,
    `Poincare4D.FiniteKinkBoundary.boundarySet,
    `Homeomorph.subtype,
    `Subtype.isCompact_iff,
    `closure_minimal]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- collaring-type names: allowed ONLY through the canonical original tree realization `nodeBlock`
  let suspicious (n : Name) : Bool :=
    ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"].any fun b => (n.toString.splitOn b).length > 1
  let closureOf (r : Name) : Std.HashSet Name := Id.run do
    let mut s : Std.HashSet Name := {}
    let mut st : Array Name := #[r]
    while !st.isEmpty do
      let n := st.back!
      st := st.pop
      unless s.contains n do
        s := s.insert n
        match env.find? n with
        | some ci =>
          let vals : Array Expr := match ci with
            | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
          for e in vals.push ci.type do
            for m in e.getUsedConstants do
              unless s.contains m do st := st.push m
        | none => pure ()
    return s
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualFiniteChartSupportedExtensionNext.finiteChartSupportedExtensionTarget).toList do
    if suspicious n then
      unless viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\t{tgtUp}\tall via canonical nodeBlock"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateChartSupportedExtension
    if owned.contains moduleName then
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
      for e in vals.push ci.type do
        for m in e.getUsedConstants do
          if suspicious m then throwError "Owned declaration {n} references a collaring-type name directly: {m}"
  liftIO <| IO.println s!"COLLARING-UPSTREAM\t{upstream}\tall via canonical nodeBlock; owned direct refs: 0"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
