import WhiteheadDiskCut
import WhiteheadDiskCutBoundary
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Lean Elab Command Set Topology CategoryTheory
open DifferentialGeometry.Topology.VanKampen
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"

  check ``complement `WhiteheadDiskCutTarget (← `(C(Disk, Parameters) → Set Parameters))
  check ``complement_pathConnected `WhiteheadDiskCutGeometry (← `(
    ∀ {d : C(Disk, Parameters)} (c : BoundaryBicollar d),
      Joined (markU c false) (markU c true) → PathConnectedSpace ↑((range d)ᶜ)))
  check ``overlap_loop_null `WhiteheadDiskCutOverlap (← `(
    ∀ {d : C(Disk, Parameters)} (c : BoundaryBicollar d) (b : Bool)
      (p : Path (markW c b) (markW c b)), p.Homotopic (Path.refl (markW c b))))
  check ``parentFreeProduct `WhiteheadDiskCutFreeProduct (← `(
    ∀ {d : C(Disk, Parameters)} (c : BoundaryBicollar d),
      Joined (markU c false) (markU c true) →
      ParentGroup c ≃* Monoid.CoprodI (Factors c)))
  check ``complement_simplyConnected `WhiteheadDiskCut (← `(
    ∀ {d : C(Disk, Parameters)} (c : BoundaryBicollar d),
      Joined (markU c false) (markU c true) → SimplyConnectedSpace ↑((range d)ᶜ)))
  check ``signedCore_intersects_of_outerBoundary_pathConnected `WhiteheadDiskCut (← `(
    ∀ {d : C(Disk, Parameters)} (c : BoundaryBicollar d) (b : Bool),
      IsPathConnected (outerBoundary \ range d) →
        ∃ u : Real.Angle, ∃ z : Disk, signedTubeParam₀ b (zeroTubeParam u) = d z))

  let owned := #[`WhiteheadDiskCutTarget, `WhiteheadDiskCutGeometry,
    `WhiteheadDiskCutOverlap, `WhiteheadDiskCutGroupoids, `WhiteheadDiskCutParent,
    `WhiteheadDiskCutBoundary, `WhiteheadDiskCutFreeProduct, `WhiteheadDiskCut]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"

  for (m,n) in #[
      (`ActualWhiteheadCoreEssential, ``signedCore_not_in_simplyConnected_region),
      (`DifferentialGeometry.Topology.VanKampen.SelectedObjects, ``seifertVanKampenOn),
      (`B7TwoPointGroupoids, ``Poincare4D.B7Based.singleExtend),
      (`Mathlib.GroupTheory.CoprodI, ``Monoid.CoprodI.Word.equiv)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"WhiteheadDiskCutAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms parentFreeProduct
#print axioms signedCore_intersects_of_outerBoundary_pathConnected

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
