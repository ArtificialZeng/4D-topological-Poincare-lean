import LowSpinePi1
import LowSpinePi1Raw
import Lean

/-! Strict all-owned gate for CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 2: nonemptiness and surjectivity
supplied; injectivity reduced).

It audits ALL declarations of the owned modules, private and generated ones included:
- the frozen `LowSpinePi1Target` and `LowSpinePi1Raw`;
- the reduction `LowSpineCollar`;
- the generic pushoff `PathPushoff`;
- the block flat pieces `BlockFlatPieces`;
- the collar-free assembly `CollarSurjectivity`;
- the milestone `LowSpinePi1`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an owned theorem whose type is the main target or the injectivity checkpoint.

The REAL producers are compiled against the FROZEN `exactNonemptyRaw` and `exactSurjRaw`; `exactRaw` is used only
through the CONDITIONAL assembly.

The closure USES:
- my `positiveRay` homeomorphism (`f83202f09`) and root's `positiveRay_injective`/`_away`/`blockRay_one`;
- the original seam law `adjacent_block_equal_iff`;
- the CP1/CP1b supplier lemmas (claude `160623043` lineage);
- `outerMark_not_mem_core`/`markingTwist_norm`;
- DG `square_boundary_homotopic`;
- Mathlib `ContinuousOn.union_of_isClosed`.

Collaring-type names (if any) occur only via canonical `nodeBlock`.

The closure also USES the canonical block charts, the open attaching tube, the CP1 seam lemmas, DG uniform subdivision
and Mathlib's Lebesgue number lemma.

Efficiency clause: no import whitelist and no transitive supplier census. NOT claimed: the main target, the
injectivity checkpoint, `CollarInjObligation`, 4.2–5.1, DET. -/

#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineMilestone
#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineNonemptyTarget_holds
#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineSurjectivityTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Gate
open Poincare4D.ActualLowSpinePi1Next
open Poincare4D.ActualLowSpinePi1Proof (lowSpineNonemptyTarget_holds lowSpineSurjectivityTarget_holds
  lowSpineMilestone main_of_injObligation)

example : lowSpineNonemptyTarget := lowSpineNonemptyTarget_holds

/-- The gate's own named restatement of the supplied checkpoint (so the owned-module audit covers this gate). -/
theorem gate_lowSpineNonempty : lowSpineNonemptyTarget := lowSpineNonemptyTarget_holds

/-- The gate's own named restatement of the supplied surjectivity checkpoint. -/
theorem gate_lowSpineSurjectivity : lowSpineSurjectivityTarget := lowSpineSurjectivityTarget_holds

/-- The REAL nonemptiness producer through the FROZEN literal raw consumer. -/
example := @exactNonemptyRaw lowSpineNonemptyTarget_holds

/-- The REAL surjectivity producer through the FROZEN literal raw consumer. -/
example := @exactSurjRaw lowSpineSurjectivityTarget_holds

/-- The FROZEN main raw consumer, applied only to the CONDITIONAL assembly. -/
example := fun hi => @exactRaw (main_of_injObligation hi)

end Poincare4D.ActualLowSpinePi1Gate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`LowSpinePi1Target, `LowSpinePi1Raw,
    `LowSpineCollar, `PathPushoff, `BlockFlatPieces, `CollarSurjectivity, `LowSpinePi1, `GateLowSpinePi1]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateLowSpinePi1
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
  let root := `Poincare4D.ActualLowSpinePi1Proof.lowSpineMilestone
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
  -- efficiency clause: no import whitelist or supplier census; only the DIRECT suppliers must be used
  let required : Array Name := #[`Poincare4D.ActualPositiveRayOpenProof.isOpenEmbedding_positiveRay,
    `Poincare4D.ActualPositiveRayOpenProof.range_positiveRay,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_away,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_one,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap_mem_boundary,
    `Poincare4D.ThreeStageMeridian.explicitAttach_ne_outerMark,
    `Poincare4D.ThreeStageMeridian.root_ne_depth2,
    `Poincare4D.ThreeStageMeridian.root_child_coincidence,
    `Poincare4D.ThreeStageMeridian.root_point_not_core,
    `Poincare4D.ThreeStageMeridian.child_point_not_mem_lowSpine,
    `Poincare4D.ThreeStageMeridian.local_not_core,
    `Poincare4D.ThreeStageMeridian.isClosedEmbedding_spineEval,
    `Poincare4D.ThreeStageMeridian.attachCylinder_zero,
    `Poincare4D.ThreeStageMeridian.meridianPoint_mem,
    `Poincare4D.FinitePeripheralHomotopy.outerMark_not_mem_core,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_norm,
    `Poincare4D.FiniteOrientationTransitions.exists_chartMap,
    `Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary,
    `Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap,
    `Poincare4D.FiniteOrientationTransitions.finiteSeamMap_low,
    `Poincare4D.FiniteOrientationTransitions.finiteSeamMap_high,
    `Poincare4D.FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap,
    `Poincare4D.FiniteKinkBoundary.outsideInclusion_mem_iff,
    `Poincare4D.ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube,
    `Poincare4D.ActualStageRetainedBoundary.corrected_mem_boundary,
    `DifferentialGeometry.Topology.square_boundary_homotopic,
    `DifferentialGeometry.Topology.VanKampen.standardConcat_quotient_eq,
    `lebesgue_number_lemma_of_metric,
    `Path.concat_succ,
    `ContinuousOn.union_of_isClosed]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- honesty: the main target and both checkpoints are NOT claimed by any owned theorem
  let unclaimed : Array Name := #[`Poincare4D.ActualLowSpinePi1Next.lowSpineComplementPi1Target,
    `Poincare4D.ActualLowSpinePi1Next.lowSpineInjectivityTarget]
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateLowSpinePi1
    if owned.contains moduleName then
      if let .thmInfo _ := ci then
        for u in unclaimed do
          if ci.type == mkConst u then throwError "Owned theorem {n} claims the unproved {u}"
  liftIO <| IO.println s!"NOT_CLAIMED\tlowSpineComplementPi1Target, lowSpineInjectivityTarget"
  match env.find? `Poincare4D.ActualLowSpinePi1Proof.lowSpineNonemptyTarget_holds with
  | some ci =>
    unless ci.type == mkConst `Poincare4D.ActualLowSpinePi1Next.lowSpineNonemptyTarget do
      throwError "lowSpineNonemptyTarget_holds has the wrong type"
    liftIO <| IO.println s!"SUPPLIED\tlowSpineNonemptyTarget (exact frozen type)"
  | none => throwError "Missing lowSpineNonemptyTarget_holds"
  match env.find? `Poincare4D.ActualLowSpinePi1Proof.lowSpineSurjectivityTarget_holds with
  | some ci =>
    unless ci.type == mkConst `Poincare4D.ActualLowSpinePi1Next.lowSpineSurjectivityTarget do
      throwError "lowSpineSurjectivityTarget_holds has the wrong type"
    liftIO <| IO.println s!"SUPPLIED\tlowSpineSurjectivityTarget (exact frozen type, every basepoint)"
  | none => throwError "Missing lowSpineSurjectivityTarget_holds"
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
  for n in (closureOf `Poincare4D.ActualLowSpinePi1Next.lowSpineComplementPi1Target).toList do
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
      | none => `GateLowSpinePi1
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
