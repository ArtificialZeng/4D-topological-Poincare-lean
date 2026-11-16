import CLRRemaining
import Lean

noncomputable section
open Poincare4D.ParentCollarLead Poincare4D.ThreeStageSmoothAtlas Set
namespace CLRCheck

def expectedTarget : Prop :=
  ∀ (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀), PCA2.ConeLocalRemainingCase (PCA2.chosenTube hJ sign k ε₀ hε₀) N

example : expectedTarget := @coneLocalRemainingCase_holds
example {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (N : ℕ) : PCA2.ConeLocalRemainingCase T N :=
  CLR.remaining_case_prepared T N
example {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (N : ℕ) : PCA2.ConeLocalRemainingCase T N =
  (∀ (j : Bool) (q q' : ℂ × ℂ), PCA2.ParentCond T q → PCA2.ParentCond T q' →
    ¬PCA2.CoreCond sign k q → ¬PCA2.CoreCond sign k q' → PCA2.ConeCond T j q → PCA2.LocalCond T q' →
    (sign k = true ∨ jWeightR j T.coordinates.lam q ≠ 0) →
    PCA2.pieceMap T.coordinates N q ≠ PCA2.pieceMap T.coordinates N q') := rfl
end CLRCheck

open Lean Elab Command
run_cmd do
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_a2_cone_local/INPUTS.sha256"],
    cwd := some "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_a2_cone_local" }
  unless check.exitCode == 0 do throwError "SOURCE_OBJECT_RECEIPT_BINDING_FAILURE"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CLRGeometry, `CLRRadius, `CLRPositiveOrder, `CLRPositiveCase,
    `CLRNegativeBase, `CLRNegativeOrder, `CLRActiveCase, `CLRPolarInverse, `CLRInverseBounds,
    `CLRLowering, `CLRRemaining]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let claim := `Poincare4D.ParentCollarLead.coneLocalRemainingCase_holds
  unless owned.contains claim do throwError "CLAIM_NOT_OWNED"
  let some ci := env.find? claim | throwError "UNKNOWN_CLAIM"
  unless ci.isTheorem do throwError "CLAIM_NOT_THEOREM"
  let some ei := env.find? `CLRCheck.expectedTarget | throwError "UNKNOWN_EXPECTED_TYPE"
  let some expected := ei.value? (allowOpaque := true) | throwError "EXPECTED_TYPE_NO_VALUE"
  unless ci.type == expected do throwError "CLAIM_NOT_EXACT_REQUESTED_TYPE"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some info := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if info.isAxiom || info.isUnsafe || info.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
    if info.isTheorem then theorems := theorems + 1
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut ax : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_CLOSURE_CONSTANT {n}"
      if info.isAxiom then
        unless allowed.contains n do throwError "NONSTANDARD_CLOSURE_AXIOM {n}"
        ax := ax.push n
      pending := pending ++ info.type.getUsedConstants
      if let some v := info.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match info with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless ax.size == 3 do throwError "EXPECTED_EXACTLY_STD3 {ax}"
  logInfo m!"CLR_AUDIT_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={ax}"
  logInfo "EXACT_CHOSEN_TUBE_CONE_LOCAL_REMAINING_CASE_PROVED; ALL_SIGNS_AND_WEIGHTS; ORIGINAL_POINCARE_INCOMPLETE"
