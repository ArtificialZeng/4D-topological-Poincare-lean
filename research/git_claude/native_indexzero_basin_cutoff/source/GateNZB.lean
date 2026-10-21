import NativeIndexZeroBasinCutoff
import ClaudeBasinCutoffTarget
import Lean

/-! Strict ALL-owned gate (CL-NATIVE-INDEXZERO-BASIN-CUTOFF, dispatch `fa71df4e9`). It THROWS on a nonstandard axiom
dependency, an owned axiom, or an unsafe/partial/implementedBy declaration in the owned module. It then prints the
exact terminal type and its axioms. A final `example` proves Codex's mechanically typed target
`ClaudeBasinCutoffTarget.nativeBasinCutoffTarget` (`native_single_target_lowering/source/ClaudeBasinCutoffTarget.lean`)
directly from the terminal theorem. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeIndexZeroBasinCutoff]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.exists_native_basinCutoff
#print axioms Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.exists_native_basinCutoff
#check @Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.mem_nativeBottomAt_or_exists_indexZeroBasin
#check @Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.disjoint_indexZeroBasin
#check @Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.disjoint_nativeBottomAt_indexZeroBasin
#check @Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.isOpen_nativeBottomAt
#check @Poincare4D.NativeRelativeCriticalSwap.ClaudeBasinCutoffTarget.nativeBasinCutoffTarget

/-! Exact-type check against Codex's target proposition. -/
noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))} :
    ClaudeBasinCutoffTarget.nativeBasinCutoffTarget
      (P := P) (U := U) (g := g) (a := a) (b := b) (crit := crit) := by
  unfold ClaudeBasinCutoffTarget.nativeBasinCutoffTarget
  intro D F hg hint a₁ b₁ ha₁ hb₁ hsep hidx0 p hp hpI
  exact BasinCutoff.exists_native_basinCutoff F hg hint ha₁ hb₁ hsep hidx0 hp hpI
end Poincare4D.NativeRelativeCriticalSwap

end
