import NativeMoveValueBands
import Lean

/-! Strict own-declaration gate (CL-NATIVE-MOVE-VALUE-BANDS, dispatch `e9fc45849`). It THROWS on a nonstandard axiom
dependency, an owned axiom, or an unsafe/partial/implementedBy declaration in `NativeMoveValueBands` (own) or `Target`
(root's byte-copied specification, audited for safety only). It then prints the exact terminal types and axioms. The
final `example`s re-prove all three `NextIsolationTargets` propositions independently, for arbitrary
`P`/`U`/`g`/`a`/`b`/`crit`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeMoveValueBands, `Target]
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
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.exists_native_value_levels
#print axioms Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.exists_native_value_levels
#check @Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.native_lowering_band
#print axioms Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.native_lowering_band
#check @Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.native_post_lowering_zero_band
#print axioms Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.native_post_lowering_zero_band
#check @Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.nativeValueLevelsTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.nativeValueLevelsTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.nativeLoweringBandTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.nativeLoweringBandTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.nativePostLoweringZeroBandTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.MoveValueBands.nativePostLoweringZeroBandTarget_holds

/-! Independent exact-target checks. -/
noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
  {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

example : NextIsolationTargets.nativeValueLevelsTarget (P := P) (U := U) (g := g) (a := a) (b := b)
    (crit := crit) := by
  unfold NextIsolationTargets.nativeValueLevelsTarget
  intro D hidx G hG hgap hab p q hp hq hkp hkq
  exact MoveValueBands.exists_native_value_levels D hidx hG hgap hab hp hq hkp hkq

example : NextIsolationTargets.nativeLoweringBandTarget (P := P) (U := U) (g := g) (a := a) (b := b)
    (crit := crit) := by
  unfold NextIsolationTargets.nativeLoweringBandTarget
  intro D G ε v₀ w₂ hG hε hεG hR hav₀ hw₂b hv₀ hv₀u hw₂a hw₂b' q hq hkq
  exact MoveValueBands.native_lowering_band D hG hε hεG hR hav₀ hw₂b hv₀ hv₀u hw₂a hw₂b' hq hkq

example : NextIsolationTargets.nativePostLoweringZeroBandTarget (P := P) (U := U) (g := g) (a := a)
    (b := b) (crit := crit) := by
  unfold NextIsolationTargets.nativePostLoweringZeroBandTarget
  intro D G v₀ hG hv₀b hR hlo hhi p hp hkp
  exact MoveValueBands.native_post_lowering_zero_band D hG hv₀b hR hlo hhi hp hkp

end Poincare4D.NativeRelativeCriticalSwap

end
