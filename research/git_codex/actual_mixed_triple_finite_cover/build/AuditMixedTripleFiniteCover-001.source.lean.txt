import MixedTripleCoverRawConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MixedTripleCoverTarget, `ActualMixedTripleBumps,
    `MixedTripleCoverLocal, `OriginalMixedTripleGeometry, `MixedTripleFiniteCoverCore,
    `MixedTripleCoverRawConsumer, `AuditMixedTripleFiniteCover]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMixedTripleFiniteCover
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditMixedTripleFiniteCover
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditMixedTripleFiniteCover then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualMixedTripleFiniteCover.exists_two_actual_mixed_bumps, `SmoothBumpFunction.nhds_basis_tsupport),
    (`Poincare4D.ActualMixedTripleFiniteCover.exists_original_mixed_triple_data, `Poincare4D.ActualMixedTripleFiniteCover.exists_two_actual_mixed_bumps),
    (`Poincare4D.ActualMixedTripleFiniteCover.originalMixedTriples_compact, `Poincare4D.ActualMixedTripleFiniteCover.mixedTripleAssoc),
    (`Poincare4D.ActualMixedTripleFiniteCover.exists_indexed_original_mixed_triple_data, `Poincare4D.ActualImmersionSelfPairs.finiteTransverseSelfPairsTarget_holds),
    (`Poincare4D.ActualMixedTripleFiniteCover.exists_indexed_original_mixed_triple_data, `Poincare4D.ActualMixedTripleFiniteCover.originalMixedTriples_compact),
    (`Poincare4D.ActualMixedTripleFiniteCover.exists_indexed_original_mixed_triple_data, `Poincare4D.ActualMixedTripleFiniteCover.exists_original_mixed_triple_data),
    (`Poincare4D.ActualMixedTripleFiniteCover.empty_original_mixed_triple_cover, `Fin.elim0),
    (`Poincare4D.ActualMixedTripleFiniteCover.mixedTripleFiniteCoverTarget_holds, `Poincare4D.ActualMixedTripleFiniteCover.exists_indexed_original_mixed_triple_data),
    (`Poincare4D.ActualMixedTripleFiniteCover.mixedTripleFiniteCoverTarget_holds, `Poincare4D.ActualMixedTripleFiniteCover.mixedTripleResidual_compact),
    (`Poincare4D.ActualMixedTripleFiniteCover.mixedTripleFiniteCoverTarget_holds, `Poincare4D.ActualMixedTripleFiniteCover.mixedTripleResidual_no_original_triples),
    (`Poincare4D.ActualMixedTripleFiniteCover.exact_raw_mixed_triple_finite_cover, `Poincare4D.ActualMixedTripleFiniteCover.mixedTripleFiniteCoverTarget_holds)] do
    let mut pending := #[n]
    let mut seen : Std.HashSet Name := {}
    let mut found := false
    while !pending.isEmpty do
      let k := pending.back!
      pending := pending.pop
      unless seen.contains k do
        seen := seen.insert k
        let some ci := env.find? k | throwError "Missing declaration {k}"
        let value := match ci with
          | .thmInfo i => some i.value
          | .defnInfo i => some i.value
          | _ => none
        if let some value := value then
          for d in value.getUsedConstants do
            if d == c then found := true
            let m := match env.getModuleIdxFor? d with
              | some idx => env.header.moduleNames[idx.toNat]!
              | none => `AuditMixedTripleFiniteCover
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_MIXED_TRIPLE_FINITE_COVER_FULL_TARGET_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_TWO_DISK_BUMPS_FIXED_SPHERE_COMPACT_NOT_FINITE_TRIPLE_SET_EMPTY_COVER_ALL_POSITIVE_SCALES"
