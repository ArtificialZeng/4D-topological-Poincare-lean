import GlobalPortNegative
import GlobalPortNegativeRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-GLOBAL-PORT-NEGATIVE.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`GlobalPortNegativeTarget` and `GlobalPortNegativeRaw`, the proof `GlobalPortNegative`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's actual `globalRay`/`globalProjection`/`globalRealization` and `globalRay_exterior`;
  - the old block `blockRealization_negative_surjective`, `blockProjection_edge` and `blockRay_edge`;
  - my `negative_mem_exterior` and `cut_eq`.
- Root's in-development `GlobalPortRayPositive` is not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: positive injection or the global homeomorphism (root), the all-height Stage MC, smooth/Kirby, infinite
Casson/DET/product. -/

#print axioms Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalPortNegativeGate
open Poincare4D.ActualGlobalPortNegativeNext
open Poincare4D.ActualGlobalPortNegativeProof (globalPortNegativeTarget_holds)

example : globalPortNegativeTarget := globalPortNegativeTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_globalPortNegative : globalPortNegativeTarget := globalPortNegativeTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw globalPortNegativeTarget_holds

end Poincare4D.ActualGlobalPortNegativeGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GlobalPortNegativeTarget, `GlobalPortNegativeRaw,
    `GlobalPortNegative, `GateGlobalPortNegative]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateGlobalPortNegative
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
  let root := `Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds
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
  -- root's in-development positive-injection module is NOT imported
  for m in [`GlobalPortRayPositive] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualGlobalPortRay.globalRay,
    `Poincare4D.ActualGlobalPortRay.globalRay_exterior,
    `Poincare4D.ActualGlobalPortRay.globalProjection,
    `Poincare4D.ActualGlobalPortRay.globalRealization,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRealization_negative_surjective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockProjection_edge,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_edge,
    `Poincare4D.ActualExteriorPortRaysProof.negative_mem_exterior,
    `Poincare4D.ActualMultiportAnnularProof.cut_eq]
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
  for t in [`Poincare4D.ActualGlobalPortNegativeNext.globalPortNegativeTarget] do
    for n in (closureOf t).toList do
      if suspicious n then throwError "Collaring-type name in a FROZEN target closure: {n}"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateGlobalPortNegative
    if owned.contains moduleName then
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
      for e in vals.push ci.type do
        for m in e.getUsedConstants do
          if suspicious m then throwError "Owned declaration {n} references a collaring-type name directly: {m}"
  liftIO <| IO.println s!"COLLARING-UPSTREAM\t{upstream}\tall via canonical nodeBlock; frozen targets: 0; owned direct refs: 0"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
