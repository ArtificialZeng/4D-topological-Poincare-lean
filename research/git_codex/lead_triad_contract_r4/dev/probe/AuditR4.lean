import Instances4
import CornerSanity4
import Section10AdapterTarget
import Lean

open scoped ContDiff

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR4.OneTriad4
      Poincare4D.TriadContractR3.NoHandles.X Poincare4D.TriadContractR3.NoHandles.X
      Poincare4D.TriadContractR3.NoHandles.X Poincare4D.Sphere4 Poincare4D.Sphere4)) none
    let info ← getConstInfo `Poincare4D.TriadContractR4.noHandles4
    unless ← Meta.isDefEq info.type expected do throwError "noHandles4 exact type mismatch"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR4.noHandles4.boundary = 0)) none
    let info ← getConstInfo `Poincare4D.TriadContractR4.noHandles4_boundary_zero
    unless ← Meta.isDefEq info.type expected do throwError "zero boundary exact type mismatch"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR4.LocalOffCornerTangent
      Poincare4D.TriadContractR3.OnePair.CornerObstruction.cornerMap)) none
    let info ← getConstInfo `Poincare4D.TriadContractR4.cornerMap_off_corner_tangent
    unless ← Meta.isDefEq info.type expected do throwError "corner tangent exact type mismatch"
    let expected ← Term.elabTerm (← `(∃ G : Poincare4D.TriadContractR3.OnePair.CornerObstruction.E →
        Poincare4D.TriadContractR3.OnePair.CornerObstruction.E,
      ContDiff ℝ ∞ G ∧ Poincare4D.TriadContractR4.LocalOffCornerTangent G ∧
      ¬ Function.Injective (fderiv ℝ G 0))) none
    let info ← getConstInfo `Poincare4D.TriadContractR4.off_corner_does_not_force_corner_tangent
    unless ← Meta.isDefEq info.type expected do throwError "corner countermodel exact type mismatch"
    let expected ← Term.elabTerm (← `(∀ {A B X L U : Type}
        [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
        [TopologicalSpace L] [TopologicalSpace U]
        [ChartedSpace Poincare4D.TriadContractR3.H X]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
        (T : Poincare4D.TriadContractR4.OneTriad4 A B X L U)
        (j : Fin T.filtration.two),
        letI := (T.twoSmooth j).charts
        ∀ q : Poincare4D.CompactTriadInterface.Handle 2,
          q ∉ Poincare4D.TriadContractR4.Corner 2 → Function.Injective
            (mfderiv Poincare4D.CompactTriadInterface.triadModel
              Poincare4D.TriadContractR3.Model
              (fun r : Poincare4D.CompactTriadInterface.Handle 2 => T.filtration.threeLayer.inclusion (T.filtration.twoLayer.cells (j,r))) q))) none
    let info ← getConstInfo `Poincare4D.TriadContractR4.OneTriad4.two_cells_tangent
    unless ← Meta.isDefEq info.type expected do throwError "two tangent projection exact type mismatch"
    let expected ← Term.elabTerm (← `(∀ {A B X L U : Type}
        [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
        [TopologicalSpace L] [TopologicalSpace U]
        [ChartedSpace Poincare4D.TriadContractR3.H X]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
        (T : Poincare4D.TriadContractR4.OneTriad4 A B X L U)
        (j : Fin T.filtration.three),
        letI := (T.threeSmooth j).charts
        ∀ q : Poincare4D.CompactTriadInterface.Handle 3,
          q ∉ Poincare4D.TriadContractR4.Corner 3 → Function.Injective
            (mfderiv Poincare4D.CompactTriadInterface.triadModel
              Poincare4D.TriadContractR3.Model
              (fun r : Poincare4D.CompactTriadInterface.Handle 3 => T.filtration.threeLayer.cells (j,r)) q))) none
    let info ← getConstInfo `Poincare4D.TriadContractR4.OneTriad4.three_cells_tangent
    unless ← Meta.isDefEq info.type expected do throwError "three tangent projection exact type mismatch"
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`TriadContractR4Target,`Instances4,`CornerSanity4,`Section10AdapterTarget]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let expectedFields : Array Name := #[`compact,`hausdorff,`manifold,`lower_manifold,`upper_manifold,`faces,`boundary_eq,`lowerCollar,`upperCollar,`resident,`filtration,`homology,`classes,`marks,`regular,`twoSmooth,`threeSmooth,`two_cells_smooth,`three_cells_smooth,`two_cells_tangent,`three_cells_tangent,`two_attach_smooth,`three_attach_smooth,`two_foot_smooth,`two_free_smooth,`three_foot_smooth,`three_free_smooth]
  unless getStructureFields env `Poincare4D.TriadContractR4.OneTriad4 == expectedFields do
    throwError "R4 field inventory changed"
  for n in #[`Poincare4D.TriadContractR4.toSection10Export,
      `Poincare4D.TriadContractR4.Section10Adapter.toSection10Export,
      `Poincare4D.TriadContractR4.OneTriad4.three_corner_tangent,
      `Poincare4D.TriadContractR4.OneTriad4.two_corner_tangent] do
    if (env.find? n).isSome then throwError "Unexpected adapter/corner declaration: {n}"

  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Owned axioms rejected: {n}: {axs}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"OWNED {m} {n} {axs}"
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println s!"AUDIT_MODULE_CONSTANTS {counts.getD env.mainModule 0}"
  -- Multi-root DFS. The cache contains only constants whose lookup succeeded.
  -- Every root is visited, including private/generated declarations.
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    let start := seen.size
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown constant in closure of {root}: {name}"
      unless seen.contains name do
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()
    liftIO <| IO.println s!"ROOT_CLOSURE {root} new={seen.size-start} PASS"
  for n in #[`Poincare4D.TriadContractR4.OneTriad4.boundary,
      `Poincare4D.TriadContractR4.OneTriad4.threeTrace,
      `Poincare4D.TriadContractR4.OneTriad4.handleToRelativeHomology] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived map became a record field: {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Missing derived definition: {n}"
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"
