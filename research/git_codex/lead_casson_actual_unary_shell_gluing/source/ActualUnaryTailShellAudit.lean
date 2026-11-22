import ActualUnaryTailShellInterface
import ActualUnaryTailPuncturedCapture
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Real Topology Filter Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel std_child_interior)
open ActualDepthDesign (stdPath stdPath_succ)
open ActualDesignDatum (prototypeExterior InnerBoundaryParameters innerPeripheralBase
  actualInnerBoundary_pi1_injective signedCore_not_in_simplyConnected_region zeroTubeParam)
open ActualMultiChildFramed (radialNormalizer_target)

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
  check ``standardEnds_inter_signedTube_eq `ActualUnaryTailShellSets (← `(
    ∀ {T : LevelTree} {b : End T} {d : ℕ}, UnarySignedTail T b d →
      standardEnds T ∩ signedTube T b d = ⋂ n, signedTube T b n))
  check ``signedFiniteShell_eq_union `ActualUnaryTailShellSets (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ), signedFiniteShell T b d e =
      ⋃ k : Fin (e+1), signedClosedShell T b (d+k.val)))
  check ``signedPuncturedHomeomorph `ActualUnaryTailPuncturedCapture (← `(
    ∀ {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ},
      (∀ n, a ∈ signedTube T b n) → UnarySignedTail T b d →
      signedPuncturedSource T b d ≃ₜ signedPuncturedNeighborhood T b d a))
  check ``exists_based_homotopy_in_finite_signedShell `ActualUnaryTailPuncturedCapture (← `(
    ∀ {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ},
      (∀ n, a ∈ signedTube T b n) → UnarySignedTail T b d →
      ∀ {x : StandardFrontier T} {γ : Path x x} (H : γ.Homotopy (.refl x)),
      (∀ p, H p ∈ signedPuncturedNeighborhood T b d a) →
      ∃ (e : ℕ) (z : signedFiniteShell T b d e) (p : Path z z) (J : p.Homotopy (.refl z)),
        (∀ t, Quot.mk (componentRel (standardEnds T)) (p t).val = γ t) ∧
        (∀ t, Quot.mk (componentRel (standardEnds T)) (J t).val = H t)))
  check ``signedBranchChild_read `ActualUnaryTailShellCoordinates (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ), T.kinkCount n (b.val n) = 1 →
      ∀ a : Parameters,
        stdPath T (n+1) (b.val (n+1)) a = stdPath T n (b.val n)
          (unaryRadialCoordinates (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)
            (parameterGauge true (signedBranchPortSign T b n) a)))))
  check ``signedClosedShellHomeomorph `ActualUnaryTailShellExterior (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ), T.kinkCount n (b.val n) = 1 →
      prototypeExterior (xor (signedBranchPortSign T b n) true) ≃ₜ signedClosedShell T b n))
  check ``signedFiniteShell_inter_next_eq_frontier `ActualUnaryTailShellExterior (← `(
    ∀ (T : LevelTree) (b : End T) (d e : ℕ),
      signedFiniteShell T b d e ∩ signedClosedShell T b (d+e+1) =
        frontier (signedTube T b (d+e+1))))
  check ``signedClosedShellInnerMark_pi1_injective `ActualUnaryTailShellInterface (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ) (hu : T.kinkCount n (b.val n) = 1),
      Injective (FundamentalGroup.map (signedClosedShellInnerMark T b n hu) innerPeripheralBase)))
  check ``signedSharedTorusHomeomorph `ActualUnaryTailShellInterface (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ), T.kinkCount n (b.val n) = 1 →
      InnerBoundaryParameters ≃ₜ frontier (signedTube T b (n+1))))
  check ``adjacentSignedShellOuterMark_read `ActualUnaryTailShellInterface (← `(
    ∀ (T : LevelTree) (b : End T) (n : ℕ) (hu : T.kinkCount n (b.val n) = 1)
      (p : InnerBoundaryParameters),
      (adjacentSignedShellOuterMark T b n hu p).val = stdPath T (n+1) (b.val (n+1))
        (parameterGauge true (signedBranchPortSign T b n) (ActualDesignDatum.wholeInnerBoundaryParameter p))))

  let owned := #[`ActualUnaryTailShellSets, `ActualUnaryTailPuncturedCapture,
    `ActualUnaryTailShellCoordinates, `ActualUnaryTailShellExterior, `ActualUnaryTailShellInterface]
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
      (`ActualEndStandardTubeBasis, ``standardEnd_fiber_eq),
      (`ActualEndStandardTubeBasis, ``preimage_signedFrontierNeighborhood),
      (`ActualEndStandardTubeBasis, ``signedTube_succ_interior),
      (`DepthDesignContract, ``stdPath_succ),
      (`ActualMultiChildContract, ``radialNormalizer_target),
      (`ActualWhiteheadInnerPeripheralInjective, ``actualInnerBoundary_pi1_injective),
      (`ActualWhiteheadCoreEssential, ``signedCore_not_in_simplyConnected_region)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualUnaryTailShellAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms exists_based_homotopy_in_finite_signedShell
#print axioms signedClosedShellHomeomorph
#print axioms signedClosedShellInnerMark_pi1_injective

end Poincare4D.ActualFrontier
