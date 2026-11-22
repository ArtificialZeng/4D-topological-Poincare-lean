import H2NWallReadR2
import H2KRoundedAdapter
import Lean

set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K

#print CompactTriadInterface.CollaredFace
#print Poincare4D.B2S.BoundaryData
#print Poincare4D.B2S.AdmissibleInput

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command Meta in
elab "h2n_check_type " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo decl
    let actual := (← getConstInfo name).type
    let t ← Term.elabType expected
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    if t.hasMVar then
      throwError "Unresolved metavariables in expected type of {name}"
    unless ← isDefEq actual t do
      throwError "Wrong type for {name}: {actual}, expected {t}"

h2n_check_type a2_on_jointR2 :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
    A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X)

h2n_check_type designedFitR2_zero_no_extra :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed),
    (designedFitR2 O 0).bottomExtra = none

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2NFitR2, `H2NLayoutOf, `H2NA2R2, `H2NChartsR2, `H2NSlabChartsR2, `H2NWallReadR2]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    for n in ns do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome ||
          (n.toString.splitOn "_unsafe_rec").length != 1 then
        throwError "Forbidden declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "{n} uses disallowed axioms {axs}"
      count := count + 1
  logInfo m!"PARENT AUDIT PASS, {count} declarations with allowed axioms only"

end Poincare4D.H2N
