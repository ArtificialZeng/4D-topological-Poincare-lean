import SSRimRounding
import Lean
noncomputable section
set_option autoImplicit false
open Set Topology
open Lean Elab Command
namespace Poincare4D.SSRimAudit
open SmoothStageLead SSRimCharts SSRimCompat SSRimBase SSRimRounding
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

def chart_contract (C : SeamCollar B s) (τ θ : ℝ) : OpenPartialHomeomorph (Stage T m) H4 := rimChart C τ θ

theorem source_contract (C : SeamCollar B s) (τ θ : ℝ) :
    (rimChart C τ θ).source = C.Γ '' rimSrc C τ θ := rimChart_source C τ θ

theorem target_contract (C : SeamCollar B s) (τ θ : ℝ) :
    (rimChart C τ θ).target = rimTarget C τ θ := rimChart_target C τ θ

theorem rim_compat_contract (C : SeamCollar B s) (τ θ υ φ : ℝ) :
    Compat (rimChart C τ θ) (rimChart C υ φ) := rim_compat C τ θ υ φ

theorem crossing_compat_contract (C : SeamCollar B s) (τ υ θ : ℝ) :
    Compat (SSLeafCrossing.crossingPatch C τ).half (rimChart C υ θ) := crossing_rim_compat C τ υ θ

theorem axis_contract (C : SeamCollar B s) (τ : ℝ) :
    Compat (SSLeafCrossing.crossingPatch C τ).half (canonChart T m (s.d + 1) s.hd s.w none) :=
  crossing_canon_compat C τ

theorem boundary_contract (C : SeamCollar B s) (τ θ : ℝ) :
    ReadsBoundary T m (rimChart C τ θ) := rim_reads C τ θ

def rounding_contract (C : SeamCollar B s) : RoundedSeam B s := SSRimRounding.roundedSeam C

theorem frozen_target_contract : singleSeamRoundingTarget := singleSeamRoundingTarget_holds
end Poincare4D.SSRimAudit

run_cmd do
  if Lean.versionString != "4.35.0" then
    throwError "Unexpected Lean version {Lean.versionString}"
  let env ← getEnv
  let targetName := `Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds
  let some targetInfo := env.checked.get.find? targetName | throwError "Missing frozen-target proof"
  if targetInfo.type != mkConst `Poincare4D.SmoothStageLead.singleSeamRoundingTarget then
    throwError "The final declaration has extra parameters or a changed target type"
  logInfo "FROZEN_TARGET_EXACT_TYPE_PASS"
  let modules := #[`SSRimCharts, `SSRimCompat, `SSRimBase, `SSRimRounding]
  let importedModules := env.header.moduleNames
  let mut roots : List Name := []
  let mut counts : Array Nat := #[0, 0, 0, 0, 0]
  for (n, ci) in env.constants.toList do
    let mut owner : Option Nat := none
    if let some idx := env.getModuleIdxFor? n then
      if let some j := modules.findIdx? (fun mod => mod == importedModules[idx]!) then
        owner := some j
    if (`Poincare4D.SSRimAudit).isPrefixOf n || n.toString.startsWith "_private.SSRimAudit." then
      owner := some 4
    if let some j := owner then
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial owned constant {n}"
      roots := n :: roots
      counts := counts.modify j (· + 1)
  for j in [:5] do
    if counts[j]! == 0 then
      throwError "No owned constants for module index {j}"
    logInfo m!"OWNED_SAFE index={j} count={counts[j]!}"
  let mut todo := roots
  let mut seen : NameSet := {}
  for n in roots do
    seen := seen.insert n
  let mut axioms : NameSet := {}
  for _ in [:1000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      let some ci := env.checked.get.find? n | throwError "Unknown constant in closure {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial closure constant {n}"
      let mut dependencies := ci.type.getUsedConstants.toList
      match ci with
      | .axiomInfo _ =>
        if !([`propext, `Classical.choice, `Quot.sound] : List Name).contains n then
          throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      | .inductInfo v => dependencies := v.ctors ++ dependencies
      | _ => pure ()
      if let some value := ci.value? true then
        dependencies := value.getUsedConstants.toList ++ dependencies
      for dependency in dependencies do
        if !seen.contains dependency then
          seen := seen.insert dependency
          todo := dependency :: todo
  if !todo.isEmpty then
    throwError "Closure walk exceeded the explicit bound"
  logInfo m!"CLOSURE_PASS constants={seen.toList.length} axioms={axioms.toList}"
  logInfo "EXACT_TYPES_SAFE_STD3_PASS Lean 4.35.0"
