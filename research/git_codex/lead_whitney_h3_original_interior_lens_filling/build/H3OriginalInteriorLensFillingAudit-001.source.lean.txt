import H3OriginalInteriorLensFilling
import Lean

open Lean Meta Elab Command
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper BoundaryComparison)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)
open Poincare4D.ActualRetainedWhitneyInteriorFilling (retainedWhitneyInteriorFillingTarget_holds)

namespace Poincare4D.H3.OriginalSheetPair

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Expected official Lean 4.35.0"
  let boundary := ``originalLensBoundary_interior
  let filling := ``originalInteriorLensFilling_holds
  let env := (← getEnv).setExporting false
  for (n, module) in #[
      (boundary, `H3OriginalInteriorLensFilling),
      (filling, `H3OriginalInteriorLensFilling),
      (``ChosenOriginalLensFilling, `H3OriginalInteriorLensFillingRaw),
      (``originalInteriorLensFillingTarget, `H3OriginalInteriorLensFillingRaw),
      (``physicalCircle_retained_half_reads, `H3OriginalLensFilling),
      (``CornerAlignment, `H3MiddleCornerAlignment),
      (``DiskAdmission.interior, `H3MiddleDiskAdmission),
      (``SheetRoom.curve_in_disk, `H3MiddleRoomsRaw),
      (``OriginalRooms, `H3OriginalMiddleEdges),
      (``desc_boundary_read, `H3OriginalMiddleEdges),
      (``asc_boundary_read, `H3OriginalMiddleEdges),
      (``retainedWhitneyInteriorFillingTarget_holds, `RetainedWhitneyInteriorFillingCore)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let actualModule := env.header.moduleNames[ix.toNat]!
    unless actualModule == module do
      throwError "Wrong owner for {n}: expected {module}, got {actualModule}"
    logInfo m!"SUPPLIER_PASS {module} {n}"

  for (n, deps) in #[
      (boundary, #[``DiskAdmission.interior, ``SheetRoom.curve_in_disk]),
      (filling, #[boundary, ``physicalCircle_retained_half_reads, ``desc_boundary_read,
        ``asc_boundary_read, ``retainedWhitneyInteriorFillingTarget_holds])] do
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
    check boundary (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
      {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
      {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
      {C : BPairCertificate B first second χd χa ud vd ua va}
      {G₀ : ActualGerms C false} {G₁ : ActualGerms C true} {δ : ℝ}
      (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
      (V : OriginalRooms C δ), CornerAlignment N₀ N₁ δ →
      (letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) V.rd) →
      (letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) V.ra) →
      letI := (T.Nsmooth i 7).charts
      ∀ t : unitInterval,
        JFour.IsInteriorPoint (sheetRead (B.d k) χd (descCurve C t.val)) ∧
        JFour.IsInteriorPoint (sheetRead (B.a j) χa (ascCurve C t.val))))
    check filling (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
      {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
      {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
      {C : BPairCertificate B first second χd χa ud vd ua va}
      {G₀ : ActualGerms C false} {G₁ : ActualGerms C true} {δ : ℝ}
      (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F : C(Lens,T.N i 7))
      (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁) (V : OriginalRooms C δ),
      letI := (T.Nsmooth i 7).charts
      (BoundaryComparison χ ∧
        (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
          physicalCircle C.pair (retainedWhitneyCircleRead z)) ∧
        (∀ z : Lens, F z = D (χ z)) ∧
        (∀ t : unitInterval, F (lensDiam t) = B.d C.pair.k (C.pair.dArc t)) ∧
        (∀ t : unitInterval, F (lensUpper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t)))) →
      CornerAlignment N₀ N₁ δ →
      DiskAdmission (sheetRead (B.d k) χd) V.rd →
      DiskAdmission (sheetRead (B.a j) χa) V.ra →
      ∃ (F' : C(Lens,T.N i 7)) (O : Set Plane) (H : F.Homotopy F'),
        IsOpen O ∧ frontier lens ⊆ O ∧
        (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
        (∀ z : Lens, z.val ∈ O → F' z = F z) ∧
        (∀ t : unitInterval, F' (lensDiam t) = B.d C.pair.k (C.pair.dArc t)) ∧
        (∀ t : unitInterval, F' (lensUpper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))) ∧
        (∀ t : unitInterval, ∀ z : Lens, z.val ∈ O → H (t,z) = F z)))

  let mut roots : Array Name := #[]
  for module in #[`H3OriginalInteriorLensFillingRaw, `H3OriginalInteriorLensFilling] do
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

#print axioms originalLensBoundary_interior
#print axioms originalInteriorLensFilling_holds

end Poincare4D.H3.OriginalSheetPair
