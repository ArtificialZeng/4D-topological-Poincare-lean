import NativeRescaledStripEnds
import Lean

/-! Strict ALL-owned gate (CL-NATIVE-RESCALED-STRIP, dispatch `9f2eb6537`, amendment `90fe2a21c`). It THROWS on a
nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration in either owned
module. It then prints the exact terminal types and their axioms. A final `example` restates the packet's literal
input/output type, with the exact numeric `hRn`/`hrmn` and the raw `hconst`, and derives it from the kernel. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeRescaledStrip, `NativeRescaledStripEnds]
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

#check @Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip
#print axioms Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip
#check @Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip_ends
#print axioms Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip_ends
#check @Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.rescaled_V_eq_on_ends
#print axioms Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.rescaled_V_eq_on_ends
#check @Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.tangentToEnds_of_V_eq_on_ends
#print axioms Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.tangentToEnds_of_V_eq_on_ends

/-! Packet-literal type check: the exact inputs, and the output in the packet's order, with the smooth `φ` and the
amendment `90fe2a21c` scalar formula appended. -/
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open Poincare4D Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance gateFiveIsManifold {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
    {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    (D : GradientLikeStrip fiveModel g a b crit) (μ : CappedCylinder (U:Set P) → ℝ)
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ, ℝ) ∞ μ (g ⁻¹' Ioo a' b')) (hμ01 : ∀ x, μ x ∈ Icc 0 1)
    (hμV : ∀ x ∈ g ⁻¹' Ioo a' b', (mfderiv fiveModel 𝓘(ℝ, ℝ) μ x) (D.V x) = 0)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, 0 < deriv σ t) {a₃ b₃ : ℝ}
    (hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t) (h₃ : a' < a₃ ∧ b₃ < b') (Rn rmn : ∀ p ∈ crit, ℝ)
    (hRn : ∀ p hp, 4 * (D.chart p hp).r₀ < Rn p hp ∧ Rn p hp ≤ (D.chart p hp).R)
    (hrmn : ∀ p hp, 2 * (D.chart p hp).r₀ < rmn p hp ∧ rmn p hp ≤ D.rm p hp ∧ rmn p hp ≤ Rn p hp)
    (hconst : ∀ p hp, ∀ y, morseNorm 5 y ≤ Rn p hp →
      μ ((D.chart p hp).χ y) * (σ (g ((D.chart p hp).χ y)) - g ((D.chart p hp).χ y)) =
        μ p * (σ (g p) - g p) ∧
      μ ((D.chart p hp).χ y) * (deriv σ (g ((D.chart p hp).χ y)) - 1) = 0) :
    ∃ D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit,
      (∀ p hp, (D₂.chart p hp).χ = (D.chart p hp).χ ∧ (D₂.chart p hp).k = (D.chart p hp).k ∧
        (D₂.chart p hp).r₀ = (D.chart p hp).r₀ ∧ (D₂.chart p hp).R' = (D.chart p hp).R' ∧
        (D₂.chart p hp).R = Rn p hp) ∧
      (∀ p hp, D₂.rm p hp = rmn p hp) ∧
      ∃ φ : CappedCylinder (U:Set P) → ℝ, Continuous φ ∧
        (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧ (∀ x, D₂.V x = φ x • D.V x) ∧
        ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ φ ∧ ∀ x, φ x = (1 + μ x * (deriv σ (g x) - 1))⁻¹ :=
  RescaledStrip.exists_native_rescaled_strip hg ha hab' hb D μ hμ hμ01 hμV σ hσ hσ' hσid h₃ Rn rmn hRn hrmn
    hconst

end
