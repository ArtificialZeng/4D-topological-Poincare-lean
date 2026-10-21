import NativeOtherArmEscape
import Lean

/-! Strict all-owned gate (CL-NATIVE-OTHERARM-ROBUST-ESCAPE, packet `613d5c1ec`). It audits ALL declarations, including
private and generated ones, in the own module `NativeOtherArmEscape` and in `NativeOtherArmEscapeTarget` (root's
byte-identical specification, audited for safety only). It THROWS on a nonstandard axiom dependency, an owned
axiom, or an unsafe/partial/implementedBy declaration. It then prints the exact terminal type and axioms, with no
pp.explicit dump. The final `example`s re-prove the three targets independently, with the target's explicit Hausdorff
binder. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeOtherArmEscape, `NativeOtherArmEscapeTarget]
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

#check @Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape.nativeOtherArmIndexAlignmentTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape.nativeOtherArmFiniteEscapeTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape.nativeOtherArmRobustEscapeTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape.nativeOtherArmIndexAlignmentTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape.nativeOtherArmFiniteEscapeTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape.nativeOtherArmRobustEscapeTarget_holds

/-! Independent exact-target checks (the targets' section `[T2Space P]`). -/
noncomputable section
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} {p q : CappedCylinder (U:Set P)} :
    NativeOtherArmEscapeTargets.nativeOtherArmIndexAlignmentTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (p := p) (q := q) :=
  OtherArmEscape.nativeOtherArmIndexAlignmentTarget_holds
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} {p q : CappedCylinder (U:Set P)} :
    NativeOtherArmEscapeTargets.nativeOtherArmFiniteEscapeTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (p := p) (q := q) :=
  OtherArmEscape.nativeOtherArmFiniteEscapeTarget_holds
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : TopologicalSpace.Opens P}
    {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ} {p q : CappedCylinder (U:Set P)} :
    NativeOtherArmEscapeTargets.nativeOtherArmRobustEscapeTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (p := p) (q := q) :=
  OtherArmEscape.nativeOtherArmRobustEscapeTarget_holds
end Poincare4D.NativeRelativeCriticalSwap

end
