import WhiteheadCompressionAtMark
import WhiteheadExteriorCollars
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Lean Elab Command Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualFrontier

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
  check ``actualOuterCompression_of_not_injective `WhiteheadOuterCompression (← `(
    ∀ (h252 : BoundaryLoop252) (b : Bool) (T : WhiteheadExteriorTriangulation b),
      (¬ Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase)) →
        ∃ d : C(closedDisk, prototypeExterior b), IsActualOuterCompression b T d))
  check ``prototypeExterior_chart_iff `WhiteheadBoundaryGeometry (← `(
    ∀ (b : Bool) (a : PrototypeAmbient) (x : Parameters),
      a ∈ (prototypeOpenChart b).source →
      prototypeOpenChart b a = ActualDesignOpenCharts.toPair x →
      (x ∈ prototypeExterior b ↔ 2 ≤ ‖a.2‖)))
  check ``prototypeOuterFace_component `WhiteheadBoundaryGeometry (← `(
    ∀ b : Bool, connectedComponentIn (prototypeBoundaryFaces b) (actualOuterBase b) =
      prototypeOuterFace b))
  check ``prototypeOuterCollar_boundary `WhiteheadExteriorCollars (← `(
    ∀ (b : Bool) (q : OuterPhases),
      (prototypeOuterCollar b (q, ⟨2, by norm_num, le_rfl⟩)).val = actualOuterBoundary b q))
  check ``actualOuterCompression_meridian_at_mark `WhiteheadCompressionAtMark (← `(
    ∀ {b : Bool} {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk, prototypeExterior b)},
      IsActualOuterCompression b T d →
      ∃ γ : freeLoop (Real.Angle × Real.Angle), (actualOuterBoundary b).comp γ = diskTrace d ∧
        ∀ p : Path (γ 0) innerPeripheralPhaseBase, ∃ k : ℤ, k ≠ 0 ∧
          FundamentalGroup.fundamentalGroupMulEquivOfPath p (outerBoundaryLoopClass γ) =
            innerMeridianClass ^ k ∧ actualOuterMeridian b ^ k = 1))
  check ``prototypeExteriorInteriorChart `WhiteheadExteriorCollars (← `(
    ∀ b : Bool, ↥((prototypeBoundaryFaces b)ᶜ) ≃ₜ prototypeExteriorInterior b))
  check ``WhiteheadExteriorTriangulation.outerMark_isPolyhedron `WhiteheadCompressionAtMark (← `(
    ∀ {b : Bool} (T : WhiteheadExteriorTriangulation b),
      IsPolyhedron (Subtype.val '' (T.homeo ⁻¹' range (actualOuterBoundary b)))))
  check ``adjacentSignedShellOuterMark_physical_disk `WhiteheadCompressionAtMark (← `(
    ∀ (h252 : BoundaryLoop252) (T : LevelTree) (b : End T) (n : ℕ)
      (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1)
      (P : WhiteheadExteriorTriangulation (xor (signedBranchPortSign T b (n+1)) true)),
      (¬ Function.Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase)) →
        ∃ d : C(closedDisk, signedClosedShell T b (n+1)),
          IsEmbedding (fun z : closedDisk => (d z).val) ∧
          (∀ z : closedDisk, d z ∈ range (adjacentSignedShellOuterMark T b n hn) ↔ ‖(z : ℂ)‖ = 1) ∧
          ∃ γ : freeLoop InnerBoundaryParameters, Function.Injective γ ∧
            (adjacentSignedShellOuterMark T b n hn).comp γ = diskTrace d ∧ ¬ γ.Nullhomotopic))
  let owned := #[`WhiteheadBoundaryGeometry, `WhiteheadExteriorCollars, `WhiteheadBoundaryPL,
    `WhiteheadOuterCompression, `WhiteheadCompressionAtMark]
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
      (`ActualWhiteheadOuterGroup, ``actualOuterBoundary_null_iff),
      (`ActualWhiteheadPrototypeExterior, ``prototypeExterior),
      (`ActualUnaryOuterGroup, ``Poincare4D.ActualFrontier.adjacentSignedShellOuterMark_pi1_injective_iff),
      (`DifferentialGeometry.Topology.PiecewiseLinear.Orientation, ``IsOrientable),
      (`DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex, ``connectedComponentComplex),
      (`DifferentialGeometry.Topology.PiecewiseLinear.CenteredDiskSimplexMap,
        ``exists_continuous_injective_image_closedBall_eq_stdSimplex)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"WhiteheadCompressionAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

example (b : Bool) (T : WhiteheadExteriorTriangulation b) (d : C(closedDisk, prototypeExterior b)) :
    IsActualOuterCompression b T d ↔
      IsEmbedding ((parentDiskInclusion b).comp d) ∧
        (∀ z : closedDisk, d z ∈ prototypeBoundaryFaces b ↔ ‖(z : ℂ)‖ = 1) ∧
        (∀ z : closedDisk, d z ∈ prototypeOuterFace b ↔ ‖(z : ℂ)‖ = 1) ∧
        (∀ z : closedDisk, (d z).val ∉ range (signedTubeParam₀ b)) ∧
        IsPLBall 2 (Subtype.val '' (T.homeo ⁻¹' range d)) ∧
        ∃ γ : freeLoop (Real.Angle × Real.Angle), Function.Injective γ ∧
          (actualOuterBoundary b).comp γ = diskTrace d ∧
          firstPhaseWind (γ 0) (outerBoundaryLoopClass γ) = 1 ∧
          secondPhaseWind (γ 0) (outerBoundaryLoopClass γ) ≠ 1 := Iff.rfl

#print axioms actualOuterCompression_of_not_injective
#print axioms actualOuterCompression_meridian_at_mark
#print axioms Poincare4D.ActualFrontier.adjacentSignedShellOuterMark_physical_disk

end Poincare4D.ActualDesignDatum
