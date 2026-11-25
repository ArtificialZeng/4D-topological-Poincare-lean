import H2NFlowHelpersR2
import H2NChamberFlowStayR2
import H2NChamberBandsR2
import H2NChamberSideCollarR2
import H2NA3R2
import Lean

/-! Complete gate audit for scope `lead_r18_h2_a3_n`:
1. Simultaneous import of all 5 owned modules.
2. Exact type checks for gate roots T1, T2, T3.
3. `#print axioms` for T1, T2, T3.
4. Full constant + closure walk over all 5 owned modules (private constants included):
   zero `_unsafe_rec`, zero `isUnsafe`, zero `isPartial`, zero `implemented_by`,
   zero worker axioms, and only `[propext, Classical.choice, Quot.sound]` in the closure. -/

section ExactTypeChecks
open Poincare4D Poincare4D.H2N Poincare4D.H2F Poincare4D.H2K Poincare4D.B2S
open Poincare4D.Section10Skeleton Poincare4D.OriginalCountableMorseDecomposition
open TopologicalSpace
open scoped Manifold ContDiff

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

example (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (yChamber O i)) :=
  Poincare4D.H2N.yChamber_collarData_exists O i

example (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (qChamber O i)) :=
  Poincare4D.H2N.qChamber_collarData_exists O i

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ A : JointMarkSupply (jointLayoutR2 O B X),
      A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
        (A.Y i).seed ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \
          closure (jointYInputFrom A i).boundaryData.N) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
        (A.Q i).seed ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \
          closure (jointQInputFrom A i).boundaryData.N) :=
  Poincare4D.H2N.a3_on_jointR2 O B X
end ExactTypeChecks

#print axioms Poincare4D.H2N.yChamber_collarData_exists
#print axioms Poincare4D.H2N.qChamber_collarData_exists
#print axioms Poincare4D.H2N.a3_on_jointR2

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2NFlowHelpersR2, `H2NChamberFlowStayR2, `H2NChamberBandsR2,
    `H2NChamberSideCollarR2, `H2NA3R2]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing worker module {m}"
    let decls := env.header.moduleData[i]!.constNames
    if decls.isEmpty then throwError "No declarations found for {m}"
    owned := owned ++ decls
  for n in owned do
    if n.toString.endsWith "_unsafe_rec" then
      throwError "Forbidden _unsafe_rec worker declaration {n}"
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe, partial or implementedBy worker declaration {n}"
  let mut done : Std.HashSet Name := {}
  let mut todo := owned
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown constant in closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in closure: {n}"
      axioms := axioms.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for root in #[`Poincare4D.H2N.yChamber_collarData_exists,
      `Poincare4D.H2N.qChamber_collarData_exists, `Poincare4D.H2N.a3_on_jointR2] do
    let rootAxioms ← collectAxioms root
    unless rootAxioms.all allowed.contains do throwError "{root} uses {rootAxioms}"
  IO.println s!"AUDIT_OK modules={modules.size} owned={owned.size} closure={done.size} axioms={axioms}"
