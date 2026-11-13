import SBaseBlockChartsCross
import SBaseBlockChartsFamily
import SBaseChildTransitions
import SBaseBlockChartsPortPlumbing
import SBaseBlockChartsPlumbingCompat
import SBaseBlockChartsRimFaces
import SBaseBlockChartsPlumbing
import Lean

/-! Throwing audit of exact frozen A4/A1 statements and every owned proof constant.
The raw-block obligations do not assert Stage assembly or the Poincare theorem. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBaseAuditExact
open Poincare4D.SBase
open GlobalSelfPlumbing (normalRadius)
open ThreeStageSmoothAtlas (collarRadius1 collarRadius2 collarRadialInv)
theorem full_block : A1 := a1_holds
theorem block_family : A1BlockFamily := a1_block_family
theorem plumbing_charts : A1Plumbing := a1_plumbing
theorem port_charts : A1Port := a1_port
theorem root_rim : A1RootRim := a1_root_rim
theorem root_outer : A1RootOuter := a1_root_outer
theorem outside_normal : A1OutsideNormal := a1_outside_normal
theorem full_child : A4 := a4_holds
theorem closed_coordinates : A4ClosedCoordinates := a4_closed_coordinates
theorem closed_geometry : A4ClosedGeometry := a4_closed_geometry
theorem child_topology (n : ℕ) (sign : Fin n → Bool) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 16 ∧ ∃ Γ : GlobalSelfPlumbing.Ambient → Block sign,
      ChildCoordinates sign δ ε Γ ∧
      (∀ τ, Topology.IsOpenEmbedding (fun q : childPositive δ ε τ => Γ q)) ∧
      ChildTrace sign δ ε Γ ∧ ChildBoundary sign δ ε Γ :=
  a4_child_topology n sign δ hδ
theorem radial_inverse (D σ : ℝ) :
    collarRadialInv (collarRadius1 D σ) (collarRadius2 D σ) = (σ, D) :=
  plumbing_radial_inverse D σ
theorem boundary_read (D σ : ℝ) (hD : 0 ≤ D) :
    ((collarRadius1 D σ = normalRadius ∧ normalRadius ≤ collarRadius2 D σ) ∨
      (collarRadius2 D σ = normalRadius ∧ normalRadius ≤ collarRadius1 D σ)) ↔ D = 0 :=
  plumbing_boundary_iff D σ hD
end Poincare4D.SBaseAuditExact

open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_stage_base_blocks"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "/STATEMENT_FREEZE.sha256"], cwd := some root }
  unless check.exitCode == 0 do throwError "Statement freeze changed: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`SBaseStatements, `SBaseChild, `SBaseChildOpen, `SBaseChildChart, `SBaseChildCompat, `SBaseChildTransitions, `SBaseBlockChartsNormal, `SBaseBlockChartsOuter, `SBaseBlockChartsRim, `SBaseBlockChartsRimCompat, `SBaseBlockChartsRimFaces, `SBaseBlockChartsPorts, `SBaseBlockChartsPlumbingChart, `SBaseBlockChartsCross, `SBaseBlockChartsFamily, `SBaseBlockChartsPortPlumbing, `SBaseBlockChartsPlumbingCompat, `SBaseBlockChartsPlumbing]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
    unless found do throwError "Missing owned module {m}"
  for (n, _) in env.constants.toList do
    if (`Poincare4D.SBaseAuditExact).isPrefixOf n then owned := owned.push n
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "Expected standard three axioms, found {axioms}"
  let ns := `Poincare4D.SBase
  for (thm, target) in #[(ns ++ `a1_holds, ns ++ `A1), (ns ++ `a1_block_family, ns ++ `A1BlockFamily),
      (ns ++ `a4_closed_coordinates, ns ++ `A4ClosedCoordinates),
      (ns ++ `a4_closed_geometry, ns ++ `A4ClosedGeometry), (ns ++ `a4_holds, ns ++ `A4), (ns ++ `a1_outside_normal, ns ++ `A1OutsideNormal), (ns ++ `a1_root_outer, ns ++ `A1RootOuter), (ns ++ `a1_root_rim, ns ++ `A1RootRim), (ns ++ `a1_port, ns ++ `A1Port), (ns ++ `a1_plumbing, ns ++ `A1Plumbing)] do
    match env.find? thm with
    | some (.thmInfo v) =>
      unless v.type == mkConst target do throwError "Exact type mismatch: {thm}"
    | _ => throwError "Missing theorem {thm}"
  let targets : Array Name := #[`A1, `A1BlockFamily, `A4, `A1OutsideNormal,
    `A1Plumbing, `A1RootOuter, `A1RootRim, `A1Port]
  for short in targets do
    let target := ns ++ short
    match env.find? target with
    | some (.defnInfo v) => unless v.type.isProp do throwError "Not a named Prop: {target}"
    | _ => throwError "Missing target definition {target}"
  logInfo m!"PASS: {owned.size} owned constants; {theorems} theorems; closure {seen.size}; axioms {axioms}. A4 and A1 PROVED; stageBaseTarget remains OPEN."
