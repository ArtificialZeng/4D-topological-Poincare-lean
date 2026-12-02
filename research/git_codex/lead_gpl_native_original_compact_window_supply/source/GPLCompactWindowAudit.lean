import GPLRow4CompressionWindows
import Lean

open Set Lean Elab Command
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.GPL.Global
open Poincare4D.Row4Design
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
set_option autoImplicit false

example {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {M : IntersectionAmbient X} {f : C(A, X)} (S : ImmersedSurface M f) (D : Geometry M)
    (K : Set A) (hK : IsCompact K) (hr : K ⊆ S.source.regular) :
    ∃ W : Window D S, W.window = K :=
  compactWindow_holds S D K hK hr

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (E : Row3Geometry Q) (D : Geometry (coreAmbient E)) (a b : PortIndex Q 1)
    (S : ImmersedSurface (coreAmbient E) (R.compression a.1 a.2).sphere)
    (hS : S.source.regular = univ) (L : Set (Complement Q)) (hL : IsCompact L) :
    ∃ (W : Window D S) (V : Window D (E.core_immersion b)),
      W.window = (univ : Set CylinderSphere) ∧ V.window = E.core b ⁻¹' L :=
  compressionCoreWindows_holds R E D a b S hS L hL

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (E : Row3Geometry Q) (D : Geometry (coreAmbient E)) (a b : PortIndex Q 1)
    (S : ImmersedSurface (coreAmbient E) (R.compression a.1 a.2).sphere)
    (hS : S.source.regular = univ) (P : Problem D S (E.core_immersion b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : Result P ε, ∃ W : Window D J.immersion,
      W.window = (univ : Set CylinderSphere) ∧
      (R.compression a.1 a.2).sphere.Homotopic
        (moved (J.lift 1) (R.compression a.1 a.2).sphere) :=
  timeOneCompressionWindow_holds R E D a b S hS P ε hε

run_cmd do
  let gpl := `Poincare4D.GPL.Global
  let row := `Poincare4D.Row4Design
  let env := (← getEnv).setExporting false
  let mut owned : Array Name := #[]
  for m in #[`GPLCompactWindowSupply, `GPLRow4CompressionWindows] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"WINDOW_MODULE {m} OWNED {names.size}"
  for (n, m) in #[
      (gpl ++ `Geometry, `GPLGlobalStatements),
      (gpl ++ `Window, `GPLGlobalStatements),
      (gpl ++ `Piece, `GPLGlobalStatements),
      (gpl ++ `extend_near_compact, `GPLUpdate),
      (gpl ++ `transition_smooth_at, `GPLPaste),
      (gpl ++ `globalDiskTransversality_holds, `GPLGlobalResult),
      (gpl ++ `Result.immersion, `GPLGlobalStatements),
      (row ++ `Row3WhitneyDual, `R4DStatements),
      (row ++ `a9Target, `R4DStatements),
      (`Poincare4D.Thm51Rows34.CylS_compactSpace, `CylSHomeo),
      (`Poincare4D.Thm51Rows34.R2.Row3Geometry.core_proper, `R34Row3R2)] do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"

  let ownedNames : Std.HashSet Name := owned.foldl (fun acc n => acc.insert n) {}
  let checkUses (start : Name) (required : Array Name) : CommandElabM Unit := do
    let mut reached : Std.HashSet Name := {}
    let mut pending := #[start]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if reached.contains n then continue
      reached := reached.insert n
      if ownedNames.contains n then
        let some ci := env.find? n | throwError "Unknown dependency {n}"
        if let some v := ci.value? (allowOpaque := true) then
          let projections : Array Name := Id.run <| v.foldlM (m := Id) (fun acc e => do
            if let .proj struct index _ := e then
              if let some info := getStructureInfo? env struct then
                if let some field := info.fieldNames[index]? then
                  if let some proj := getProjFnForField? env struct field then
                    return acc.push proj
            return acc) #[]
          pending := pending ++ v.getUsedConstants ++ projections
    for n in required do
      unless reached.contains n do throwError "{start} does not use {n}"
    logInfo m!"WINDOW_USES {start} {required}"

  let generic := gpl ++ `compactWindow_holds
  let core := row ++ `compressionCoreWindows_holds
  let terminal := row ++ `timeOneCompressionWindow_holds
  checkUses generic #[
    gpl ++ `literalPieceRead_smooth, gpl ++ `pieceAtRegular, gpl ++ `FiniteAtlas.cover,
    gpl ++ `extend_near_compact, gpl ++ `transition_smooth_at,
    `Poincare4D.Thm51Rows34.R2.OrientedCharts.smooth_transition,
    `Poincare4D.Thm51Rows34.R2.ImmersedSurface.smooth,
    `OpenPartialHomeomorph.left_inv, `OpenPartialHomeomorph.right_inv,
    `IsCompact.elim_finite_subcover, `Fintype.equivFin]
  checkUses core #[generic, `Poincare4D.Thm51Rows34.CylS_compactSpace,
    `Poincare4D.Thm51Rows34.R2.Row3Geometry.core_proper, `IsProperMap.isCompact_preimage]
  checkUses terminal #[generic, gpl ++ `globalDiskTransversality_holds,
    gpl ++ `Result.immersion, gpl ++ `Result.same_source, gpl ++ `Result.lift_joint,
    gpl ++ `Result.lift_initial]

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[generic, core, terminal] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"WINDOW_STD3 {n} {axioms}"
  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned constant {n}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown constant in closure: {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant in closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in closure: {n}"
      axs := axs.push n
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"GPL_COMPACT_WINDOW_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
