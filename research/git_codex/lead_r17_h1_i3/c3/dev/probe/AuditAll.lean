import Lean
import I3WCocoreRetract
import I3WTraceRetract
import I3WAttackPatch
import I3WAttackR2
import I3WReductionR3
import I3WCarrierCap
import I3WIsolatedHalf
import I3WContourObstacles
import I3WOuterSideAux
import I3WOuterSide
import I3WSharpMove1
import I3WShiftArith
import I3WCoreRetract
import I3WShiftedDisk
import I3WMove2Circle
import I3WCollarNull
import I3WSignedRadial
import I3WSignedCollar
import I3WSignedSite
import I3WArcCancel
import I3WMove2Exchange
import I3WPatchCont
import I3WPostMove2Patch
import I3WConclusion

open scoped Manifold ContDiff

-- Exact frozen gate-root type checks (zero added hypotheses beyond R):
example {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ P]
    {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U) :
    Poincare4D.H1.Handle.I3W.LinkedHalfCutUpdateLeafR3 R :=
  Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds R

example {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Poincare4D.Euclidean4 P] [IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ P]
    {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U) :
    Poincare4D.H1.Handle.i3GeometryW R :=
  Poincare4D.H1.Handle.I3W.i3GeometryW_holds R

#check @Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds
#check @Poincare4D.H1.Handle.I3W.i3GeometryW_holds

#print axioms Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds
#print axioms Poincare4D.H1.Handle.I3W.i3GeometryW_holds

-- Walk EVERY constant owned by ANY `I3W*` module (rule 2 & §7 gate check):
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut ownedIdxs : Std.HashSet Nat := {}
  let mut ownedNames : Array Name := #[]
  for i in [:mods.size] do
    let m := mods[i]!
    if m.toString.startsWith "I3W" then
      ownedIdxs := ownedIdxs.insert i
      ownedNames := ownedNames.push m
  let mut total : Nat := 0
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if ownedIdxs.contains idx.toNat then
        total := total + 1
        let s := n.toString
        if s.endsWith "_unsafe_rec" then
          bad := bad.push s!"UNSAFE_REC:{s}"
        if ci.isUnsafe then
          bad := bad.push s!"IS_UNSAFE:{s}"
        if ci.isPartial then
          bad := bad.push s!"IS_PARTIAL:{s}"
        if (Compiler.getImplementedBy? env n).isSome then
          bad := bad.push s!"IMPL_BY:{s}"
  let allowed : Std.HashSet Name := ({} : Std.HashSet Name)
    |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  for root in [``Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds,
               ``Poincare4D.H1.Handle.I3W.i3GeometryW_holds] do
    let axs ← Lean.collectAxioms root
    for ax in axs do
      if !allowed.contains ax then
        bad := bad.push s!"BAD_AXIOM:{root}:{ax}"
  IO.println s!"OWNED_MODULES={ownedNames.size} OWNED_CONSTANTS={total} BAD={bad.size}"
  if bad.size > 0 then
    throwError s!"AUDIT_FAILED: {bad}"
