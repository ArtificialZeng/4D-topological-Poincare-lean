import A9XStageWindow
import A9XAnnulusWindow
import A9XFoldMarks
import A9XReduction
import Lean

noncomputable section
set_option autoImplicit false
open Set Topology Lean Elab Command
open scoped ContDiff Manifold
open Poincare4D Poincare4D.A9X Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.PlacementContractR3 Poincare4D.Row4Design
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)

section ExactTypes

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
  (a : PortIndex Q 1)

example : ((R.compression a.1 a.2).sphere).HomotopyRel (foldRepaired R a)
    (TorusCompression.piece true) := foldFromOriginal R a

example : (baseRounded R a).HomotopyRel (foldRepaired R a) foldExterior :=
  foldHomotopy R a

example (t : unitInterval) (p : CylinderSphere) (h : sourceRadius p = 7 / 8) :
    foldTrack R a (t,p) = baseRounded R a p := foldTrack_fixedCutoff R a t h

example (b : Bool) (z : ℂ) (h : z ∈ foldWindow) :
    (foldRepaired R a (capCartesian b z)).val.val =
      strictNativeChart a (capModel (R.compression a.1 a.2).phase z) :=
  foldWindow_native_eval R a b h

example (b : Bool) (z : ℂ) (h : z ∈ foldWindow) :
    ContDiffAt ℝ ∞ (fun w : ℂ =>
      (strictNativeChart a).symm (foldRepaired R a (capCartesian b w)).val.val) z ∧
    Function.Injective (fderiv ℝ (fun w : ℂ =>
      (strictNativeChart a).symm (foldRepaired R a (capCartesian b w)).val.val) z) :=
  foldNativeRead_regular R a b h

example (b : Bool) (z : ℂ) (h : (3 : ℝ) / 4 < ‖z‖ ∧ ‖z‖ < 16 / 17) :
    ContDiffAt ℝ ∞ (fun w : ℂ =>
      (strictNativeChart a).symm (foldRepaired R a (capCartesian b w)).val.val) z ∧
    Function.Injective (fderiv ℝ (fun w : ℂ =>
      (strictNativeChart a).symm (foldRepaired R a (capCartesian b w)).val.val) z) :=
  collarWindow_native_regular R a b h

example (S : SmoothStage Q 2) (b : Bool) (z : ℂ) (h : z ∈ foldWindow) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 4) ∞ (fun w => (foldRepaired R a (capCartesian b w)).val) z ∧
    Function.Injective (mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4)
      (fun w => (foldRepaired R a (capCartesian b w)).val) z) :=
  foldStageRead_regular R a S b h

example : nativeCoreTorusTarget → torusTransverseOnceTarget :=
  torusTransverseOnceTarget_of_native

example : roundedAtlasTarget → commonPairedPositionTarget → torusCompressionBridgeTarget :=
  torusCompressionBridgeTarget_of_rounding

example {E : Row3Geometry Q} :
    Row3AlgebraicDualOutput R E → Row3WhitneyDual R E := whitneyDualOfOutput

example : compatibleNativeCoreTorusTarget → torusCompressionBridgeTarget → a9Target :=
  a9Target_of_compressionBridge

example : familyPreparationTarget → nativeFamilyProblemTarget :=
  nativeFamilyProblemTarget_of_preparation

example : roundedAtlasTarget → nativeFamilyCoefficientTarget → torusCompressionBridgeTarget :=
  torusCompressionBridgeTarget_of_nativeFamily

example : compatibleNativeCoreTorusTarget → roundedAtlasTarget → nativeFamilyCoefficientTarget → a9Target :=
  a9Target_of_nativeFamily

end ExactTypes

open Lean in
run_cmd do
  let env ← getEnv
  let ns := `Poincare4D.A9X
  let old := `Poincare4D.Thm51Rows34
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`A9XCapRead, `A9XFoldProfile, `A9XNativeChart, `A9XCapChart,
    `A9XCartesianModel, `A9XFoldHomotopy, `A9XFoldWindow, `A9XFoldMarks,
    `A9XNativeStage, `A9XStageWindow, `A9XFiniteAtlas, `A9XFiniteMatching,
    `A9XWhitneyNormalization, `A9XGeometryReduction, `A9XBridge, `A9XAssembly,
    `A9XFamilyCharts, `A9XFamilyIntersections, `A9XFamilyPosition, `A9XFamilyWindows, `A9XReduction,
    `A9XAnnulusProfile, `A9XAnnulusRead, `A9XAnnulusWindow]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
  for (n,m) in #[
      (old ++ `row3InwardRoundedFromOriginal,`GPLRow3InwardRounding),
      (old ++ `row3InwardStripMap,`GPLOriginalInwardTorusStrip),
      (old ++ `R2.torusTransverseOnceTarget,`R34Row3R2),
      (old ++ `R2.torusCompressionBridgeTarget,`R34Row3R2),
      (`Poincare4D.Row4Design.a9Target,`R4DStatements),
      (`Poincare4D.GPL.Global.globalDiskTransversality_holds,`GPLGlobalResult),
      (ns ++ `foldFromOriginal,`A9XFoldHomotopy),
      (ns ++ `foldNativeRead_regular,`A9XFoldWindow),
      (ns ++ `foldStageRead_regular,`A9XStageWindow),
      (ns ++ `collarWindow_native_regular,`A9XAnnulusWindow),
      (ns ++ `a9Target_of_compressionBridge,`A9XAssembly),
      (ns ++ `foldFamilyCorePosition,`A9XFamilyPosition),
      (ns ++ `a9Target_of_nativeFamily,`A9XReduction)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong source module for {n}"
  for root in #[`foldFromOriginal,`foldTrack_fixedCutoff,`foldWindow_native_eval,
      `foldNativeRead_regular,`foldStageRead_regular,`foldRootRead_regular,
      `terminalProfile_regular,`collarWindow_native_regular,
      `immersionOfFiniteReads,`foldSingleCorePosition,`whitneyDualOfOutput,
      `torusTransverseOnceTarget_of_native,`torusCompressionBridgeTarget_of_rounding,
      `a9Target_of_compressionBridge,`foldFamilyCorePosition,`familyProblem_of_preparation,
      `torusCompressionBridgeTarget_of_nativeFamily,`a9Target_of_nativeFamily] do
    let n := ns ++ root
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "Unexpected axioms for {n}: {axs}"
    logInfo m!"A9X_ROOT {n} {axs}"
  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
  let forbidden := #[old ++ `CompressionNormalTube, old ++ `roundedCompression,
    old ++ `row3CollaredNormalTube_of_extension]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown declaration in closure: {n}"
    if forbidden.contains n then throwError "Two-sided rounding dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration in closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in closure: {n}"
      axioms := axioms.push n
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms}"
  logInfo m!"A9X_AUDIT_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
