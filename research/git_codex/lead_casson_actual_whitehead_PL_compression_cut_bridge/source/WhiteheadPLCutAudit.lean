import WhiteheadPLCutShell
import WhiteheadPLCutRim
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum.WhiteheadPLCut
open Lean Elab Command Set Topology CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open WhiteheadDiskCut (Disk BoundaryBicollar EssentialBoundary)
open Poincare4D.ActualFrontier
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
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



  check ``actualOuterCompression_essentialBoundary `WhiteheadPLCutConsumer (← `(
    ∀ {b : Bool} {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk,prototypeExterior b)},
      IsActualOuterCompression b T d →
      ∀ c : BoundaryBicollar (parentDisk d), EssentialBoundary c))
  check ``actualOuterCompression_bicollar_contradiction `WhiteheadPLCutConsumer (← `(
    ∀ {b : Bool} {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk,prototypeExterior b)},
      IsActualOuterCompression b T d → BoundaryBicollar (parentDisk d) → False))
  check ``footprint_PL_rim `WhiteheadPLCutRim (← `(
    ∀ {b : Bool} (T : WhiteheadExteriorTriangulation b) (d : C(closedDisk,prototypeExterior b)),
      IsActualOuterCompression b T d → ∃ r : (Fin 3 → ℝ) → TriangulationAmbient T,
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (footprint T d) ∧
        footprint T d ∩ T.Bd.space = r '' stdSimplexBoundary 2))
  check ``actualBoundaryBicollar_of_relativeClosedPLPrism `WhiteheadPLCutPrism (← `(
    ∀ {b : Bool} {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk,prototypeExterior b)},
      IsActualOuterCompression b T d → RelativeClosedPLPrism T d →
      Nonempty (BoundaryBicollar (parentDisk d))))
  check ``actualOuterBoundary_pi1_injective_of_compression_bicollars `WhiteheadPLCutConsumer (← `(
    ∀ {b : Bool}, BoundaryLoop252 → ∀ T : WhiteheadExteriorTriangulation b,
      CompressionBicollarSupplier b T →
      Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase)))
  check ``adjacentSignedShellOuterMark_pi1_injective_of_relative_PL_prisms `WhiteheadPLCutShell (← `(
    BoundaryLoop252 → ∀ (T : LevelTree) (b : End T) (n : ℕ)
      (hn : T.kinkCount n (b.val n) = 1) (_ : T.kinkCount (n+1) (b.val (n+1)) = 1)
      (P : WhiteheadExteriorTriangulation (xor (signedBranchPortSign T b (n+1)) true)),
      CompressionPrismSupplier (xor (signedBranchPortSign T b (n+1)) true) P →
      Function.Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase)))
  let some (.thmInfo terminal) := env.find? ``actualOuterCompression_bicollar_contradiction
    | throwError "Missing the actual bicollar contradiction theorem"
  let app := terminal.value.getUsedConstants
  unless app.contains ``WhiteheadDiskCut.signedCore_intersects_actual_essential_disk &&
      app.contains ``actualOuterCompression_essentialBoundary do
    throwError "The terminal must apply the exact public intersection theorem"
  logInfo "TERMINAL_CONSUMER_PASS"

  let owned := #[`WhiteheadPLCutTarget, `WhiteheadPLCutConsumer, `WhiteheadPLCutFootprint,
    `WhiteheadPLCutRim, `WhiteheadPLCutPrism, `WhiteheadPLCutShell]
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
      (`WhiteheadBoundaryNonseparation, ``WhiteheadDiskCut.signedCore_intersects_actual_essential_disk),
      (`WhiteheadBoundaryPL, ``IsActualOuterCompression),
      (`WhiteheadOuterCompression, ``outerBoundaryLoopClass_eq_one_iff),
      (`WhiteheadOuterCompression, ``actualOuterCompression_of_not_injective),
      (`WhiteheadCompressionAtMark, ``adjacentSignedShellOuterMark_compression),
      (`DifferentialGeometry.Topology.InvarianceOfDomainManifold, ``invariance_of_domain_isOpen_image)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"WhiteheadPLCutAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms actualOuterCompression_bicollar_contradiction
#print axioms footprint_PL_rim
#print axioms actualBoundaryBicollar_of_relativeClosedPLPrism
#print axioms adjacentSignedShellOuterMark_pi1_injective_of_relative_PL_prisms

end Poincare4D.ActualDesignDatum.WhiteheadPLCut
