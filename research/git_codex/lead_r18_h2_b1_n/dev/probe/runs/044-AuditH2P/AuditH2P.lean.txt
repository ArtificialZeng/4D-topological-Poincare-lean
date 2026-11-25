import H2PReduction
import H2PCornerRetract
import H2PFaceMaps
import H2PRadialRetract
import H2PGridAvoid
import H2PSphereSC
import H2PPunchBall
import H2PPunchNeat
import Lean

/-! Full audit probe for all 8 officially built `H2P*` modules in `source/`:
exact types of reported theorems, `#print axioms`, and constant-closure check
(only `propext`, `Classical.choice`, `Quot.sound`; zero `sorryAx`, `unsafe`,
`partial`, `implemented_by`, or `_unsafe_rec`). -/

open Lean

section TypeChecks
open Poincare4D Poincare4D.Section10Skeleton Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.ProperCobordism Poincare4D.H2F Poincare4D.H2N Poincare4D.B2S
open TopologicalSpace
open scoped Manifold ContDiff

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) :=
  faceMaps_on_jointR2 O B X i

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))
    (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
    (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I :=
  b1_on_jointR2_of O B X hf hy hq

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
    (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I :=
  b1_on_jointR2_of O B X (faceMaps_on_jointR2 O B X) hy hq
end TypeChecks

#print axioms Poincare4D.H2N.b1_on_jointR2_of
#print axioms Poincare4D.H2N.faceMaps_on_jointR2
#print axioms Poincare4D.H2N.ShellChartBall.exists_in_open
#print axioms Poincare4D.H2N.ShellChartBall.frontier_sdiff_openBall
#print axioms Poincare4D.H2N.ShellChartBall.neatPuncture
#print axioms Poincare4D.H2N.exists_grid_approx_avoid
#print axioms Poincare4D.H2N.unitSphereE5_simplyConnected

#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ({} : Std.HashSet Name)
    |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let mods : List Name := [
    `H2PReduction, `H2PCornerRetract, `H2PFaceMaps,
    `H2PRadialRetract, `H2PGridAvoid, `H2PSphereSC,
    `H2PPunchBall, `H2PPunchNeat
  ]
  let mut totalConsts := 0
  let mut bad : Array String := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throwError s!"Missing module in environment: {m}"
    let mdata := env.header.moduleData[idx.toNat]!
    for n in mdata.constNames do
      totalConsts := totalConsts + 1
      let s := n.toString
      if s.endsWith "_unsafe_rec" then
        bad := bad.push s!"{m}: unsafe_rec constant {n}"
      if let some ci := env.find? n then
        if ci.isUnsafe then
          bad := bad.push s!"{m}: unsafe constant {n}"
        match ci with
        | .defnInfo v =>
          if v.safety != .safe then
            bad := bad.push s!"{m}: non-safe defn {n}"
        | _ => pure ()
        if (Lean.Compiler.getImplementedBy? env n).isSome then
          bad := bad.push s!"{m}: implemented_by constant {n}"
        let axs ← Lean.collectAxioms n
        for ax in axs do
          if !allowed.contains ax then
            bad := bad.push s!"{m}: constant {n} uses disallowed axiom {ax}"
  if bad.size > 0 then
    throwError s!"AUDIT FAILED ({bad.size} issues):\n" ++ String.intercalate "\n" bad.toList
  IO.println s!"AUDIT PASSED: {mods.length} modules, {totalConsts} constants checked, 0 issues."
