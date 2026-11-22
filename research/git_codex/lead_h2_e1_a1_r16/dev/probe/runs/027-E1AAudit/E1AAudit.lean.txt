import E1AAssembly
import Lean

set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5

open Lean Elab Command Meta in
elab "e1a_check_type " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo decl
    let actual := (← getConstInfo name).type
    let target ← Term.elabType expected
    Term.synthesizeSyntheticMVarsNoPostponing
    let target ← instantiateMVars target
    if target.hasMVar then
      throwError "Audit type of {name} has unresolved metavariables"
    unless ← isDefEq actual target do
      throwError "Wrong type for {name}: {actual}, expected {target}"

e1a_check_type e1a_selection_holds :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed), E1SelectionR2 (e1aWindows O)

e1a_check_type e1a_a1 :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed), A1Target (e1aWindows O)

e1a_check_type e1a_between_iff_core_escape :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {w : Windows O}, E1SelectionR2 w →
    ∀ {B X : ℕ → RelTriad U} (b : ∀ i, CoreData (B i)) (x : ∀ i, CoreData (X i)),
    (∃ v : Windows O, v.select = w.select ∧ v.middle = w.middle ∧ v.finish = w.finish ∧
      E1SelectionR2 v ∧ ∀ i, E1Between v i (b i) (x i)) ↔
    EscapesRawTails O (fun i => (b i).canonical.carrier ∪ (x i).canonical.carrier)

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`E1ASelection, `E1AShell, `E1AAtlas, `E1ARestrict, `E1ANativeChart,
    `E1ACoordinates, `E1ARank, `E1AActiveChart, `E1AAssembly]
  let origin (name moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong origin for {name}, expected {moduleName}"
  origin `Poincare4D.H2F.E1SelectionR2 `H2FStatementsR2
  origin `Poincare4D.H2F.E1Between `H2FStatements
  origin `Poincare4D.H2F.A1Target `H2FStatements
  origin `Poincare4D.H2F.e1a_selection_holds `E1ASelection
  origin `Poincare4D.H2F.e1a_between_iff_core_escape `E1ASelection
  origin `Poincare4D.H2F.e1a_between_of_support `E1ASelection
  origin `Poincare4D.H2F.e1a_shell `E1AAssembly
  origin `Poincare4D.H2F.e1a_a1 `E1AAssembly
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "No declarations in {m}"
    owned := owned ++ names
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do
      throwError "{n} depends on disallowed axioms {axioms}"
  logInfo m!"E1A AUDIT PASS, {owned.size} declarations with allowed axioms only"

end Poincare4D.H2F
