import TriadR51Instances
import TriadR51Lemmas
import TriadR5Adapter
import RevT5Checks
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR51.Audit
open CompactTriadInterface TriadContractR3
variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
  [ChartedSpace (EuclideanHalfSpace 4) U]

/-- A literal consumer of M1 on every lower-edge point. -/
theorem bottom_normalized {FX : Faces X} {D : Filtration (A := A) (B := B) FX}
    (S : Sides D) (x : (S.side ∩ FX.lower : Set X)) :
    S.product ⟨x.val,x.property.1⟩ = (x,0) := S.product_bottom x

/-- Independent R5 review facts remain applicable after forgetting M1. -/
theorem review_facts (T : OneTriad51 A B X L U) :
    T.faces.lower ∩ T.faces.upper = ∅ ∧
    ((𝓡∂ 4).boundary L).Nonempty ∧ ((𝓡∂ 4).boundary U).Nonempty :=
  ⟨RevT5.faces_never_meet T.toOneTriad5,
    RevT5.lower_edge_nonempty T.toOneTriad5, RevT5.upper_edge_nonempty T.toOneTriad5⟩

theorem cylinder_forgets_to_R5 :
    Cylinder.noHandles51.toOneTriad5 = TriadContractR5.Cylinder.noHandles5 := rfl

end Poincare4D.TriadContractR51.Audit

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR51.OneTriad51
      Poincare4D.TriadContractR5.Cylinder.X Poincare4D.TriadContractR5.Cylinder.X
      Poincare4D.TriadContractR5.Cylinder.X Poincare4D.TriadContractR5.Cylinder.P
      Poincare4D.TriadContractR5.Cylinder.P)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR51.Cylinder.noHandles51
    unless ← Meta.isDefEq ci.type expected do throwError "Concrete R5.1 instance type changed"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR51.Cylinder.noHandles51.boundary = 0)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR51.Cylinder.noHandles51_boundary_zero
    unless ← Meta.isDefEq ci.type expected do throwError "Zero boundary type changed"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR51.Cylinder.noHandles51.sides.side.Nonempty)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR51.Cylinder.noHandles51_side_nonempty
    unless ← Meta.isDefEq ci.type expected do throwError "Nonempty side type changed"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TriadContractR51Target,`TriadR51Instances,`TriadR51Lemmas,`TriadR51Audit]
  let fields := getStructureFields env `Poincare4D.TriadContractR5.OneTriad5
  unless getStructureFields env `Poincare4D.TriadContractR51.OneTriad51 == fields do
    throwError "R5 field inventory not retained"
  unless getStructureFields env `Poincare4D.TriadContractR51.Sides == #[`toSides,`product_bottom] do
    throwError "New side fields differ from parent R5 sides plus M1"
  for n in #[`Poincare4D.TriadContractR51.Sides.product_bottom,
      `Poincare4D.TriadContractR51.OneTriad51.sideCollars,
      `Poincare4D.TriadContractR51.OneTriad51.horizontal] do
    unless (env.getProjectionFnInfo? n).isSome do throwError "Missing contract projection: {n}"
  for n in #[`Poincare4D.TriadContractR51.Sides.initial_mem_iff_filtration_base,
      `Poincare4D.TriadContractR51.Sides.initialProduct_base_eq,
      `Poincare4D.TriadContractR51.Sides.initialSide_inter_lower_eq,
      `Poincare4D.TriadContractR51.Cylinder.noHandles51_initialSide_eq] do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing proved M2 lemma: {n}"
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
    if counts.getD m 0 == 0 then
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
  for n in #[`Poincare4D.TriadContractR51.OneTriad51.boundary,
      `Poincare4D.TriadContractR51.OneTriad51.handleToRelativeHomology,
      `Poincare4D.TriadContractR51.OneTriad51.toOneTriad5] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived map became an input: {n}"
  liftIO <| IO.println "EXACT_INSTANCE_TYPES PASS; R5_FIELD_INVENTORY PASS; M1_NORMALIZATION PASS; M2_LEMMAS PASS"
  liftIO <| IO.println s!"OWNED_CONSTANTS {roots.size}; CLOSURE_CONSTANTS {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "THROWING_AUDIT_ALL_R51_MODULES PASS"
