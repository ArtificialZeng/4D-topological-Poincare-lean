import RadialBand
import Lean

/-! Strict all-owned gate for CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY L4 (contract `7028a9838`, frozen target `9fe2c4756`).
It audits ALL declarations, including private and generated ones, in the owned modules. It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration.

The final examples are expanded raw consumers. The ORIGINAL-data consumer starts from `A₀`, the actual joint family,
the ACTUAL index-two point and the raw adjacent gap. It produces ONE genuine band transport `B` of the SAME `g` whose
actual flow carries every radial corridor point at a low regular height `h₀` EXACTLY onto the literal original `D₂`
belt-tube point `beltTubeMap D₂ (n, y)` at the dome level, with the same normal parameter and direction. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RadialBand, `RadialBandTarget]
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

#check @Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.exists_radial_slab_field
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.chartRadialField_rate
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.hasMFDerivAt_chartRadialCurve

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.RegularLevelSmoothTransport
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualMorseLevelSpheres Poincare4D.ActualCommonLevelPair
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualTubeCorrection Poincare4D.ActualFreeFaceLevelIsotopy

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    radialBandTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  radialBandTarget_holds

/-- From ORIGINAL data and the raw adjacent gap: ONE genuine band transport of the SAME `g` carries the radial
corridor at height `h₀` onto the literal original `D₂` belt tube at the dome level, for every normal parameter of norm
at most `κ` and every positive direction. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (c : ℝ) {c₃ : ℝ} (G : AdjacentGap U g f₀ f₁ c c₃) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hk2 : F.interior.k p.val = 2) (lo hi h₀ κ : ℝ) (hclo : c < lo) (hloh₀ : lo < h₀)
    (hh₀s : h₀ ≤ c + (handleRadius (indexTwoChart F p hk2))^2/2)
    (hshi : c + (handleRadius (indexTwoChart F p hk2))^2/2 < hi) (hhi : hi < c₃)
    (hκ : 0 < κ) (hκR : κ < handleRadius (indexTwoChart F p hk2)) :
    ∃ (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R),
      ∀ w : BeltTubeDomain (indexTwoChart F p hk2), ‖w.1.val‖ ≤ κ →
        B.dynamics.flow (radialBandPoint (indexTwoChart F p hk2) w.1.val w.2.val h₀)
            (h₀ - (c + (handleRadius (indexTwoChart F p hk2))^2/2)) =
          (beltTubeMap (indexTwoChart F p hk2) w).val := by
  have hsub : Icc lo hi ⊆ Ioo c c₃ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ x, g x ∈ Icc lo hi → ¬IsCriticalPointAt nativeModel g x := fun x hx => G.native x (hsub hx)
  have hB : ∀ x : P, f₀ x ∈ Icc lo hi → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x :=
    fun x hx => G.bottomEnd x (hsub hx)
  have hT : ∀ x : U, f₁ x ∈ Icc lo hi → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x :=
    fun x hx => G.topEnd x (hsub hx)
  obtain ⟨B, hB'⟩ := radialBandTarget_holds A₀ F c p hk2 lo hi h₀ κ hreg hB hT hclo hloh₀ hh₀s hshi hκ hκR
  refine ⟨_, B, fun w hw => ?_⟩
  rw [hB' w.1.val w.2.val hw w.2.property h₀ (h₀ - (c + (handleRadius (indexTwoChart F p hk2))^2/2))
    ⟨le_rfl, hh₀s⟩ (by rw [sub_sub_cancel]; exact ⟨hh₀s, le_rfl⟩)]
  show (indexTwoChart F p hk2).χ (recombine two_le_five w.1.val
      (Real.sqrt (‖w.1.val‖^2 + 2*((h₀ - (h₀ - (c + (handleRadius (indexTwoChart F p hk2))^2/2))) - c)) • w.2.val)) =
    (indexTwoChart F p hk2).χ (recombine two_le_five w.1.val
      (Real.sqrt ((handleRadius (indexTwoChart F p hk2))^2 + ‖w.1.val‖^2) • w.2.val))
  rw [show ‖w.1.val‖^2 + 2*((h₀ - (h₀ - (c + (handleRadius (indexTwoChart F p hk2))^2/2))) - c) =
    (handleRadius (indexTwoChart F p hk2))^2 + ‖w.1.val‖^2 by ring]
