import H3PastedSelectedSheetReads
import Lean

open Lean Meta Elab Command
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates

namespace Poincare4D.H3.OriginalNativeLens

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Expected official Lean 4.35.0"
  let main := ``original_h3_pasted_collar_selected_sheet_reads
  let contract := ``four_patch_disk_contact
  let env := (← getEnv).setExporting false
  for (n, module) in #[
      (main, `H3PastedSelectedSheetReads),
      (contract, `H3PastedSelectedSheetReads),
      (``original_corner_pair_with_upper_disk, `H3PastedSelectedSheetReads),
      (``native_corner_lens_sheet_read, `H3PastedContactGeometry),
      (``native_shoulder_lens_sheet_read, `H3PastedContactGeometry),
      (``four_patch_agrees_with_chosen_filling, `H3NativeCollarFillingRead),
      (``FourPatchCollar, `H3NativeFourPatch),
      (``nativeWhitneyLensSeamCoordinatesTarget_holds, `NativeWhitneyLensSeamCoordinatesCore),
      (``OriginalPairEdgeJetRead.target_and_sheet, `NativeWhitneyOriginalPairCollarJetsTarget),
      (``OriginalPairEdgeJetRead.left_pure, `NativeWhitneyOriginalPairCollarJetsTarget),
      (``OriginalPairEdgeJetRead.right_pure, `NativeWhitneyOriginalPairCollarJetsTarget),
      (``original_native_corner_pair, `H3NativeLensCornerPair),
      (``TubePair.domains_disjoint, `H3OriginalMiddleTubes),
      (``OriginalRooms.d_off, `H3OriginalMiddleEdges),
      (``OriginalRooms.a_off, `H3OriginalMiddleEdges)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let found := env.header.moduleNames[ix.toNat]!
    unless found == module do throwError "Wrong owner for {n}: expected {module}, got {found}"
    logInfo m!"SUPPLIER_PASS {module} {n}"
  for (n, dependencies) in #[
      (main, #[contract, ``four_patch_agrees_with_chosen_filling,
        ``SheetRoom.outside_compact,
        ``Poincare4D.CollarFillingInsertion.lens_frontier_iff]),
      (contract, #[``native_corner_lens_sheet_read, ``native_shoulder_lens_sheet_read,
        ``OriginalPairEdgeJetRead.target_and_sheet, ``OriginalPairEdgeJetRead.left_pure,
        ``OriginalPairEdgeJetRead.right_pure, ``OriginalRooms.d_off, ``OriginalRooms.a_off]),
      (``native_shoulder_lens_sheet_read, #[``nativeWhitneyLensSeamCoordinatesTarget_holds]),
      (``original_corner_pair_with_upper_disk, #[``original_native_corner_pair, ``disk_radius])] do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    for dep in dependencies do
      unless info.value.getUsedConstants.contains dep do throwError "{n} does not use {dep}"
    logInfo m!"DIRECT_USES_PASS {n}"

  liftTermElabM do
    let stx ← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
      {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
      {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
      {C : BPairCertificate B first second χd χa ud vd ua va}
      {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
      {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
      (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7),
      FourPatchCollar Q Tubes H →
      ascCurve C '' trim 0 ⊆ Metric.ball (0 : ℂ) Q.rooms.ra →
      ∀ {χ : Lens ≃ₜ ClosedDisk} {D : C(ClosedDisk,T.N i 7)} {F F' : C(Lens,T.N i 7)},
      ChosenOriginalLensFilling C χ D F →
      ∀ {O : Set Plane}, frontier lens ⊆ O →
      (∀ z : Lens, z.val ∈ O → F' z = F z) →
      letI := (T.Nsmooth i 7).charts
      ∃ W : Set Plane, IsOpen W ∧ frontier lens ⊆ W ∧
        IsEmbedding (fun z : W => H z.val) ∧ ContMDiffOn planeModel JFour ∞ H W ∧
        (∀ z ∈ W, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
        (∀ z ∈ W, (H z ∈ range (B.d k) ↔ z.2 = 0) ∧
          (H z ∈ range (B.a j) ↔ z.2 = z.1*(1-z.1))) ∧
        (∀ z ∈ W ∩ lens, H z ∈ range (B.d k) ∪ range (B.a j) ↔ z ∈ frontier lens) ∧
        EqOn (H ∘ Subtype.val) F' (Subtype.val ⁻¹' frontier lens))
    let expected ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    let actual ← inferType (← mkConstWithFreshMVarLevels main)
    unless !expected.hasMVar && (← isDefEq actual expected) do throwError "Exact type mismatch at {main}"
    logInfo m!"EXACT_TYPE_PASS {main}"

  let mut roots : Array Name := #[]
  for module in #[`H3PastedContactGeometry, `H3PastedSelectedSheetReads] do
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

#print axioms native_corner_lens_sheet_read
#print axioms four_patch_disk_contact
#print axioms original_h3_pasted_collar_selected_sheet_reads

end Poincare4D.H3.OriginalNativeLens
