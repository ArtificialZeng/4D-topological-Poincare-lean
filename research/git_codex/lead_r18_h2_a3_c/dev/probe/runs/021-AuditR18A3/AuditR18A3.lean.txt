import H2NChamberFlowHelpersR2
import H2NChamberFlowStayR2
import H2NChamberBandsR2
import H2NChamberSideCollarR2
import H2NA3R2

/-! Final gate audit probe for `LEAD-R18-B`:
1. Exact `Meta.isDefEq` check of frozen gate roots T1, T2, T3.
2. Direct + transitive constant & axiom audit of all 5 owned modules in `source/`.
3. Compiled non-vacuity checks across all indices `i : ℕ` (including `i = 0` on `Q⁺`).
4. `#print axioms` on T1, T2, T3. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S

/-- Non-vacuity witness across every index `i : ℕ` (index `0` included): both pushed
raw chambers `yChamber O i` and `qChamber O i` have nonempty `carrier`, `lower`, `upper`,
and `side`, and `jointMarkSupplyR2 O B X` supplies interior off-collar seeds at `i = 0`
on both `Yplus 0` and `Qplus 0`. -/
theorem chambers_and_a3_nonvacuous_all_i
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    (∀ i : ℕ,
      (yChamber O i).carrier.Nonempty ∧ (yChamber O i).lower.Nonempty ∧
      (yChamber O i).upper.Nonempty ∧ (yChamber O i).side.Nonempty ∧
      (qChamber O i).carrier.Nonempty ∧ (qChamber O i).lower.Nonempty ∧
      (qChamber O i).upper.Nonempty ∧ (qChamber O i).side.Nonempty) ∧
    ((qChamber O 0).side \ ((qChamber O 0).lower ∪ (qChamber O 0).upper)).Nonempty ∧
    ((jointMarkSupplyR2 O B X).Y 0).seed ∈
      interior ((jointLayoutR2 O B X).Yplus 0).carrier \
        closure (jointYInputFrom (jointMarkSupplyR2 O B X) 0).boundaryData.N ∧
    ((jointMarkSupplyR2 O B X).Q 0).seed ∈
      interior ((jointLayoutR2 O B X).Qplus 0).carrier \
        closure (jointQInputFrom (jointMarkSupplyR2 O B X) 0).boundaryData.N := by
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · have hYS := chamber_side_nonempty O i (ySpec O i) (ySpec_upperCut_pos O i)
    have hQS := chamber_side_nonempty O i (qSpec O i) (qSpec_upperCut_pos O i)
    obtain ⟨hYL,hYU⟩ := a3_marked_residents hYS
    obtain ⟨hQL,hQU⟩ := a3_marked_residents hQS
    exact ⟨hYS.mono (yChamber O i).side_in,hYL,hYU,hYS,hQS.mono (qChamber O i).side_in,hQL,hQU,hQS⟩
  · obtain ⟨x,hx,_⟩ := (qChamber_zero_bevel_nonempty O).2.2; exact ⟨x,hx⟩
  · exact ((a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)).2.1 0).2
  · exact ((a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)).2.2 0).2

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- 1. Exact frozen type checks for T1, T2, T3
  liftTermElabM do
    let check (n : Name) (t : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm t none
      let actual := (← getConstInfo n).type
      unless ← Meta.isDefEq actual expected do
        throwError "Exact type mismatch for {n}:\nactual: {actual}\nexpected: {expected}"
    check `Poincare4D.H2N.yChamber_collarData_exists (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (i : ℕ),
        Nonempty (ComponentCollarData (yChamber O i))))
    check `Poincare4D.H2N.qChamber_collarData_exists (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (i : ℕ),
        Nonempty (ComponentCollarData (qChamber O i))))
    check `Poincare4D.H2N.a3_on_jointR2 (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
        ∃ A : JointMarkSupply (jointLayoutR2 O B X),
          A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A) ∧
          (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
            (A.Y i).seed ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \
              closure (jointYInputFrom A i).boundaryData.N) ∧
          (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
            (A.Q i).seed ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \
              closure (jointQInputFrom A i).boundaryData.N)))
  -- 2. Direct + transitive constant audit of all 5 owned modules
  let ownedMods : Array Name := #[
    `H2NChamberFlowHelpersR2, `H2NChamberFlowStayR2, `H2NChamberBandsR2,
    `H2NChamberSideCollarR2, `H2NA3R2]
  let allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for m in ownedMods do
    let some idx := env.getModuleIdx? m
      | throwError "Owned module {m} not found in environment!"
    let cnames := env.header.moduleData[idx]!.constNames
    for n in cnames do
      roots := roots.push n
      let some ci := env.find? n | throwError "Missing ConstantInfo for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome || n.toString.endsWith "_unsafe_rec" then
        throwError "Forbidden owned constant in {m}: {n}"
  let mut visited : Lean.NameSet := {}
  let mut stack : Array Name := roots
  while h : 0 < stack.size do
    let n := stack.back
    stack := stack.pop
    if !visited.contains n then
      visited := visited.insert n
      if let some ci := env.find? n then
        if ci.isAxiom && !allowedAxioms.contains n then
          throwError "Disallowed axiom in transitive closure: {n}"
        if ci.isUnsafe then
          throwError "Disallowed unsafe constant in transitive closure: {n}"
        for dep in ci.getUsedConstantsAsSet do
          if !visited.contains dep then
            stack := stack.push dep
  logInfo m!"AUDIT PASS: T1/T2/T3 exact types verified; {roots.size} owned constants, {visited.size} transitive constants clean."

#print axioms Poincare4D.H2N.yChamber_collarData_exists
#print axioms Poincare4D.H2N.qChamber_collarData_exists
#print axioms Poincare4D.H2N.a3_on_jointR2

end Poincare4D.H2N
