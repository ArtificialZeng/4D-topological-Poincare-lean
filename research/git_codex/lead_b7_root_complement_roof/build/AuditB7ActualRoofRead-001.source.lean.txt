import B7ActualRoofRead
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open Poincare4D B7Roof
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (Stage GeometricTower blockIn lowerSpine)
open Thm51Rows34 (SpineComplement upperPart linkingCircle S1)
open Thm51Rows34.R2 (BlockPin)
open ActualReembeddingContract (positiveBoundary)
open ActualPositiveRayOpenProof (coreCompl)
open ActualLowSpinePi1Proof (blockPush)

#check (rootComplementRoof :
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → Nonempty (Deformation G))

section
variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)

example : roof Q = (blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) ''
    positiveBoundary (Q.sign 0 (rootVertex Q))) ∪ upperPart Q 3 := rfl

#check (rootBlock_mem_spine_iff G pin :
  ∀ p : FiniteKinkPlumbing.Space (Q.sign 0 (rootVertex Q)),
    blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) p ∈ lowerSpine G.spines 0 ↔
      p ∈ FiniteKinkRetraction.coreSet (Q.sign 0 (rootVertex Q)))

local notation "R" => actualDeformation G pin

#check ((R).off : roof Q ⊆ (lowerSpine G.spines 0)ᶜ)
#check ((R).motion : C(I × SpineComplement G.spines 0, SpineComplement G.spines 0))
#check ((R).zero : ∀ x : SpineComplement G.spines 0, (R).motion (0,x) = x)
#check ((R).one_mem : ∀ x : SpineComplement G.spines 0, ((R).motion (1,x)).val ∈ roof Q)
#check ((R).fixed : ∀ (t : I) (x : SpineComplement G.spines 0), x.val ∈ roof Q → (R).motion (t,x) = x)
#check ((R).root_step : ∀ (t : I) (q : ↥(coreCompl (sign Q))) (x : SpineComplement G.spines 0),
  x.val = blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) q.val →
  ((R).motion (t,x)).val = blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) (blockPush (sign Q) t q).val)
#check ((R).roofRead : ∀ b : SpineComplement G.spines 0,
  FundamentalGroup (SpineComplement G.spines 0) b ≃* FundamentalGroup ↥(roof Q) ((R).retract b))

example (b : SpineComplement G.spines 0) :
    ((R).roofRead b).toMonoidHom = FundamentalGroup.map (R).retract b := rfl

#check (fun (b : SpineComplement G.spines 0) (p : Path b b) =>
  (show p.Homotopic (((R).track b).trans
    (((p.map (R).retract.continuous).map (R).inclusion.continuous).trans ((R).track b).symm))
    from (R).loop_tracks p))

example (z : S1) : (meridian G pin z).val = linkingCircle Q 3 0 (Nat.zero_le _) (rootVertex Q) z := rfl
end

section
variable {Q : LevelTree} (J : B7UpperAccess.Input Q) (a : PortIndex Q 0)
local notation "W" => B7UpperAccess.actualWitness J
local notation "R" => actualDeformation J.G J.pin

#check (actualRoofLoopClass_eq J a :
  ∀ p : Path ((W).new.anchor a) ((W).new.anchor a),
    ((R).accessOnRoof (W).newAccess).loopClass a p =
      ((R).accessOnRoof (W).oldAccess).loopClass a ((W).oldLoop a p))

#check ((R).roofWhisker_eq W a :
  ((R).accessOnRoof (W).newAccess).whisker a =
    (((R).accessOnRoof (W).oldAccess).whisker a).cast rfl (congrArg (R).retract ((W).map_anchor a)))

#check ((R).pushedMeridian_eq (J := J) :
  ∀ z : S1, ((R).pushedMeridian z).val =
    blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) (blockPush (sign Q) 1 (meridianCorePoint Q z)).val)

#check (actualRoofRead_meridian J :
  (R).roofRead (W).base (FundamentalGroup.fromPath ⟦meridianLoop W⟧) =
    FundamentalGroup.fromPath ⟦(R).pushedMeridianLoop W⟧)
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7RoofTarget, `B7RoofDeformation, `B7RoofBased, `B7ActualRoofRead] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7Roof
  for n in #[`rootComplementRoofTarget, `rootComplementRoof, `actualDeformation,
      `continuous_pushStage, `rootBlock_mem_spine_iff, `Deformation.roofRead,
      `Deformation.loop_tracks, `Deformation.roofWhisker_eq, `Deformation.pushedMeridian_eq,
      `actualRoofLoopClass_eq, `actualRoofRead_meridian] do
    unless owned.contains (ns ++ n) do throwError "Missing owned result {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axs}"
  let provenance := #[
    (`Poincare4D.ActualLowSpinePi1Proof.rayHomeo, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.blockPush, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.rayHomeo_one, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.pushTime_oneTime, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.continuous_blockPush, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.root_overlap_mem_positiveBoundary, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.homotopic_of_deformation, `LowSpineCollar),
    (`Poincare4D.ActualLowSpinePi1Proof.outside_core_iff, `BlockFlatPieces),
    (`Poincare4D.B7UpperAccess.actualWitness, `B7ActualUpperAccess),
    (`Poincare4D.B7UpperAccess.Witness.loopClass_eq, `B7ActualUpperAccess),
    (`Poincare4D.Thm51Rows34.R2.ComponentAccess.loopClass, `R34Row4R2),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.block_not_mem_two_levels,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axs := axs.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in provenance do
    unless seen.contains n do throwError "Required dependency absent from closure: {n}"
  if seen.contains `Poincare4D.ActualLowSpinePi1Proof.pushX then
    throwError "Unexpected older-prefix deformation in closure"
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_ACTUAL_ROOF_READ_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7Roof.rootComplementRoof
#print axioms Poincare4D.B7Roof.Deformation.roofRead
#print axioms Poincare4D.B7Roof.actualRoofLoopClass_eq
#print axioms Poincare4D.B7Roof.actualRoofRead_meridian
