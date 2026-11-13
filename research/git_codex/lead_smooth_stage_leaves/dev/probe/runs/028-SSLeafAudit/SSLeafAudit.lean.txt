import SSLeafPow
import SSLeafCrossing
import SSLeafCarrier
import SSLeafFields
import Lean

/- Exact public contracts and definitional branch choices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Topology
open scoped ContDiff
namespace Poincare4D.SSLeafAudit
open SmoothStageLead SSLeafCrossing SSLeafFields
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)

example : SSLeafPow.sector = {u : ℂ | u = 0 ∨ |u.arg| ≤ 3 * Real.pi / 4} := rfl
example : SSLeafPow.halfPlane = {w : ℂ | 0 ≤ w.re} := rfl
example (u : SSLeafPow.sector) :
    (SSLeafPow.sectorHomeomorph u : ℂ) = (u : ℂ) ^ (2 / 3 : ℂ) := rfl
example (w : SSLeafPow.halfPlane) :
    (SSLeafPow.sectorHomeomorph.symm w : ℂ) = (w : ℂ) ^ (3 / 2 : ℂ) := rfl
example {u : ℂ} (h : |u.arg| = 3 * Real.pi / 4) :
    |(SSLeafPow.pow23 u).arg| = Real.pi / 2 := SSLeafPow.endpoint h
example : ContDiffOn ℝ ∞ SSLeafPow.pow23 (Complex.slitPlane ∩ {u | u ≠ 0}) := SSLeafPow.contDiffOn_pow23
example : ContDiffOn ℝ ∞ SSLeafPow.pow32 (Complex.slitPlane ∩ {u | u ≠ 0}) := SSLeafPow.contDiffOn_pow32

variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}
example (C : SeamCollar B s) (τ : ℝ) : AmbientPatch (Stage T m) := SSLeafCrossing.crossingPatch C τ
example (C : SeamCollar B s) (τ : ℝ) :
    (SSLeafCrossing.crossingPatch C τ).half.source = C.Γ '' SSLeafCrossing.crossingSrc C τ :=
  SSLeafCrossing.crossing_source C τ
example (C : SeamCollar B s) (τ υ : ℝ) :
    Compat (SSLeafCrossing.crossingPatch C τ).half (SSLeafCrossing.crossingPatch C υ).half :=
  SSLeafCrossing.crossing_compat C τ υ
example (t : SeamIndex T m) (h : s ≠ t) : Disjoint (closedSeam T m s) (closedSeam T m t) :=
  SSLeafCarrier.disjoint_closedSeam T m s t h
example : IsClosed (seamLocus T m) := SSLeafCarrier.isClosed_seamLocus T m
example (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    SSLeafCarrier.offSeamImage T m d hd v = range (blockIn T m d hd v) ∩ (seamLocus T m)ᶜ := rfl
example (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : IsOpen (SSLeafCarrier.offSeamImage T m d hd v) :=
  SSLeafCarrier.isOpen_offSeamImage T m d hd v
example (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : IsOpenEmbedding (SSLeafCarrier.offSeamMap T m d hd v) :=
  SSLeafCarrier.isOpenEmbedding_offSeamMap T m d hd v

example {R : Type} (C : SeamCollar B s)
    (rim : R → OpenPartialHomeomorph (Stage T m) H4) (rimSrc : R → Set Ambient)
    (hmodel : ∀ r, rimSrc r ⊆ seamModel s.delta C.ε)
    (hsource : ∀ r, (rim r).source = C.Γ '' rimSrc r)
    (hcover : ∀ q ∈ seamModel s.delta C.ε, q.1.im = 0 → ‖q.2‖ = s.delta → ∃ r, q ∈ rimSrc r)
    (hheight : ∀ r q, q ∈ rimSrc r → (q ∈ seamModelBoundary s.delta ↔ ((rim r) (C.Γ q)).val 0 = 0))
    (hrr : ∀ r r', Compat (rim r) (rim r'))
    (hcr : ∀ τ r, Compat (crossingPatch C τ).half (rim r))
    (hparent : ∀ i τ, Compat (seamCharts C rim i) (C.parentChart τ))
    (hchild : ∀ i τ θ, Compat (seamCharts C rim i) (C.childChart τ θ))
    (hcanon : ∀ i, Compat (seamCharts C rim i) (canonChart T m (s.d+1) s.hd s.w none)) : RoundedSeam B s :=
  SSLeafFields.roundedSeam_of_charts C rim rimSrc hmodel hsource hcover hheight hrr hcr hparent hchild hcanon
end Poincare4D.SSLeafAudit

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  logInfo "CONTRACTS_PASS Lean 4.35.0"
  let env ← getEnv
  let modules := #[`SSLeafPow, `SSLeafCrossing, `SSLeafCarrier, `SSLeafFields]
  -- This header accessor computes an array. Cache it before scanning the constants.
  let importedModules := env.header.moduleNames
  let mut roots : List Name := []
  let mut counts : Array Nat := #[0,0,0,0]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if let some j := modules.findIdx? (fun mod => mod == importedModules[idx]!) then
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial owned constant {n}"
        roots := n :: roots
        counts := counts.modify j (· + 1)
  for j in [:modules.size] do
    if counts[j]! == 0 then
      throwError "No owned constants found for {modules[j]!}"
    logInfo m!"OWNED_SAFE {modules[j]!} count={counts[j]!}"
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
  unless todo.isEmpty do
    throwError "Constant closure exceeded the explicit walk bound"
  logInfo m!"CLOSURE_PASS roots={roots.length} constants={seen.size} axioms={axioms.toList}"
