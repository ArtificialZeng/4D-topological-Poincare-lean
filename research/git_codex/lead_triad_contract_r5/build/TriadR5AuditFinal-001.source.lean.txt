import TriadR5Instances
import TriadR5Adapter
import TriadR5Audit
import Lean

open scoped ContDiff
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR5.OneTriad5
      Poincare4D.TriadContractR5.Cylinder.X Poincare4D.TriadContractR5.Cylinder.X
      Poincare4D.TriadContractR5.Cylinder.X Poincare4D.TriadContractR5.Cylinder.P
      Poincare4D.TriadContractR5.Cylinder.P)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR5.Cylinder.noHandles5
    unless ← Meta.isDefEq ci.type expected do throwError "Concrete product instance type changed"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR5.Cylinder.noHandles5.boundary = 0)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR5.Cylinder.noHandles5_boundary_zero
    unless ← Meta.isDefEq ci.type expected do throwError "Derived zero boundary type changed"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR5.Cylinder.noHandles5.sides.side.Nonempty)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR5.Cylinder.noHandles5_side_nonempty
    unless ← Meta.isDefEq ci.type expected do throwError "Actual product side nonemptiness changed"
    let expected ← Term.elabTerm (← `(∀ {A B X L U : Type}
        [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
        [TopologicalSpace L] [TopologicalSpace U]
        [ChartedSpace Poincare4D.CompactTriadInterface.Corner5 X]
        [ChartedSpace (EuclideanHalfSpace 4) L]
        [ChartedSpace (EuclideanHalfSpace 4) U]
        (T : Poincare4D.TriadContractR5.OneTriad5 A B X L U)
        (j : Fin T.filtration.two),
        letI := (T.twoSmooth j).charts
        ∀ q : Poincare4D.CompactTriadInterface.Handle 2,
          q ∉ Poincare4D.TriadContractR4.Corner 2 → Function.Injective
            (mfderiv Poincare4D.CompactTriadInterface.triadModel
              Poincare4D.CompactTriadInterface.triadModel
              (fun r : Poincare4D.CompactTriadInterface.Handle 2 => T.filtration.threeLayer.inclusion (T.filtration.twoLayer.cells (j,r))) q))) none
    let info ← getConstInfo `Poincare4D.TriadContractR5.OneTriad5.two_cells_tangent
    unless ← Meta.isDefEq info.type expected do throwError "two tangent projection exact type mismatch"
    let expected ← Term.elabTerm (← `(∀ {A B X L U : Type}
        [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
        [TopologicalSpace L] [TopologicalSpace U]
        [ChartedSpace Poincare4D.CompactTriadInterface.Corner5 X]
        [ChartedSpace (EuclideanHalfSpace 4) L]
        [ChartedSpace (EuclideanHalfSpace 4) U]
        (T : Poincare4D.TriadContractR5.OneTriad5 A B X L U)
        (j : Fin T.filtration.three),
        letI := (T.threeSmooth j).charts
        ∀ q : Poincare4D.CompactTriadInterface.Handle 3,
          q ∉ Poincare4D.TriadContractR4.Corner 3 → Function.Injective
            (mfderiv Poincare4D.CompactTriadInterface.triadModel
              Poincare4D.CompactTriadInterface.triadModel
              (fun r : Poincare4D.CompactTriadInterface.Handle 3 => T.filtration.threeLayer.cells (j,r)) q))) none
    let info ← getConstInfo `Poincare4D.TriadContractR5.OneTriad5.three_cells_tangent
    unless ← Meta.isDefEq info.type expected do throwError "three tangent projection exact type mismatch"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TriadContractR5Target,`TriadR5Adapter,`TriadR5Audit,`TriadR5CylinderCharts,`TriadR5CylinderCollar,`TriadR5CylinderSide,`TriadR5Instances,`TriadR5ModelTransfer,`TriadR5NormalForm,`TriadR5ProductSides,`TriadR5ProductSmooth,`TriadR5ProductTopology,`TriadR5Sanity,`TriadR5SideObstruction,`TriadR5TwoEndCollar]
  let fields : Array Name := #[`compact,`hausdorff,`manifold,`lower_manifold,`upper_manifold,`faces,`lowerCollar,`upperCollar,`resident,`filtration,`sides,`boundary_eq,`face_normal_form,`sideCollar,`sideCollars,`lower_edge,`upper_edge,`homology,`classes,`marks,`regular,`horizontal,`twoSmooth,`threeSmooth,`two_cells_smooth,`three_cells_smooth,`two_cells_tangent,`three_cells_tangent,`two_attach_smooth,`three_attach_smooth,`two_foot_smooth,`two_free_smooth,`three_foot_smooth,`three_free_smooth]
  unless getStructureFields env `Poincare4D.TriadContractR5.OneTriad5 == fields do
    throwError "OneTriad5 field inventory changed"
  let horizontal : Array Name := #[`initial_side,`middle_side,`initial_horizontal,`middle_horizontal,
    `initial_transport_side,`middle_transport_side,`initial_transport_horizontal,`middle_transport_horizontal]
  unless getStructureFields env `Poincare4D.TriadContractR5.Horizontal == horizontal do
    throwError "D2' Horizontal inventory changed"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration: {n}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in owned do
    if m != `TriadR5Audit && counts.getD m 0 == 0 then
      throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      let some ci := env.find? n | throwError "Unknown closure constant: {n}"
      unless seen.contains n do
        seen := seen.insert n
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
          unless allowed.contains n do throwError "Rejected closure axiom: {n}"
          axioms := axioms.insert n
        | _ => pure ()
  for n in #[`Poincare4D.TriadContractR5.OneTriad5.boundary,
      `Poincare4D.TriadContractR5.OneTriad5.handleToRelativeHomology] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived map became an input: {n}"
  liftIO <| IO.println "EXACT_TYPES PASS; D2_PRIME_INVENTORY PASS; NO_POINTWISE_SIDE_FIXATION_FIELD"
  liftIO <| IO.println s!"OWNED_CONSTANTS {roots.size}; CLOSURE_CONSTANTS {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "THROWING_AUDIT_ALL_R5_MODULES PASS"
