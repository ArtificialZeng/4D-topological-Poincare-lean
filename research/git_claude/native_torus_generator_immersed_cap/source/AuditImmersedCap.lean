import ImmersedCap
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.NativeImmersedCap.immersedCapTarget, `ImmersedCapTarget),
    (`Poincare4D.NativeImmersedCap.annulus, `ImmersedCapTarget),
    (`Poincare4D.NativeImmersedCap.cutLoop, `ImmersedCapTarget),
    (`Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer, `ManifoldCompletionConsumer),
    (`Poincare4D.ManifoldRelativeCompletion.rawTarget_holds, `ManifoldRelativeFinal),
    (`Poincare4D.ManifoldRelativeCompletion.rawTarget, `ManifoldCompletionTarget),
    (`Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget, `ManifoldRelativeTarget),
    (`Poincare4D.ManifoldRelativeImmersion.IPlane, `ManifoldRelativeTarget),
    (`Poincare4D.ManifoldRelativeImmersion.JFour, `ManifoldRelativeTarget),
    (`Poincare4D.ManifoldRelativeImmersion.ICoord, `ManifoldRelativeTarget),
    (`DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic,
      `DifferentialGeometry.Topology.Homotopy.SphereFilling)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  -- the supplier is the original relative-immersion theorem, and the cap proof consumes it
  let used : ConstantInfo → Array Name := fun ci => match ci with
    | .thmInfo v => v.value.getUsedConstants
    | .defnInfo v => v.value.getUsedConstants
    | _ => #[]
  let some raw := env.find? `Poincare4D.ManifoldRelativeCompletion.rawTarget | throwError "Missing rawTarget"
  unless (match raw with
      | .defnInfo v => v.value == mkConst `Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget
      | _ => false) do
    throwError "rawTarget is not the original manifoldRelativeImmersionTarget"
  let some rawp := env.find? `Poincare4D.ManifoldRelativeCompletion.rawTarget_holds | throwError "Missing rawTarget_holds"
  unless rawp.type == mkConst `Poincare4D.ManifoldRelativeCompletion.rawTarget do
    throwError "rawTarget_holds does not prove rawTarget"
  let some cons := env.find? `Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer
    | throwError "Missing supplier consumer"
  unless (used cons).contains `Poincare4D.ManifoldRelativeCompletion.rawTarget_holds do
    throwError "Supplier consumer does not use rawTarget_holds"
  let some capp := env.find? `Poincare4D.NativeImmersedCap.immersedCap_holds | throwError "Missing cap proof"
  unless (used capp).contains `Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer do
    throwError "immersedCap_holds does not consume the Codex2 relative completion"
  liftIO <| IO.println "SUPPLIER_ORIGINAL_RELATIVE_COMPLETION_CONSUMED"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ImmersedCapTarget, `CapCollarify, `ImmersedCap]
  let required : Array Name := #[`Poincare4D.NativeImmersedCap.exists_cap,
    `Poincare4D.NativeImmersedCap.radial_eq_self, `Poincare4D.NativeImmersedCap.radial_near,
    `Poincare4D.NativeImmersedCap.radial_half, `Poincare4D.NativeImmersedCap.collarCap_seam,
    `Poincare4D.NativeImmersedCap.continuous_collarCap, `Poincare4D.NativeImmersedCap.collarCap_smooth,
    `Poincare4D.NativeImmersedCap.chartLine_injective, `Poincare4D.NativeImmersedCap.collarCap_collar,
    `Poincare4D.NativeImmersedCap.collarCap_immersion, `Poincare4D.NativeImmersedCap.collarCap_mem,
    `Poincare4D.NativeImmersedCap.immersedCap_holds]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
  for n in required do
    unless env.contains n do throwError "Missing required proof: {n}"
  let some ci := env.find? `Poincare4D.NativeImmersedCap.immersedCap_holds | throwError "Missing proof"
  unless ci.type == mkConst `Poincare4D.NativeImmersedCap.immersedCapTarget do
    throwError "immersedCap_holds does not have the frozen target type"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IMMERSED_CAP_PROVED_EXACT_FROZEN_TYPE_VIA_ORIGINAL_RELATIVE_COMPLETION"
  liftIO <| IO.println "IMMERSED_CAP_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.NativeImmersedCapAudit

open Set Metric Function TopologicalSpace
open scoped Manifold ContDiff

/-- Exact expanded raw consumer. All inputs are raw: a native smooth 4-manifold with boundary `X`, a working
open `Y` of interior points, a smooth chart `c` from `ℂ × ℂ` defined on and landing in `Y` over the raw
annulus product, a cut angle `β`, and a raw null homotopy `G` in `Y` of the literal cut circle `u ↦ c(u, β)`.
The output is a smooth `d : ℂ → X` with injective differential at every point of the closed unit disk, equal
to the literal chart line `c(z, β)` on a collar `|‖z‖ − 1| < ε'` with `0 < ε' < ε`, and a homotopy fixed on
that collar from a map sending the closed unit disk into `Y` to `d`. -/
theorem exact_expanded_immersed_cap {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (Y : Opens X) (hY : ∀ x ∈ Y, (𝓡∂ 4).IsInteriorPoint x)
    (c : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (ℂ × ℂ) X ∞) (ε : ℝ) (hε : 0 < ε)
    (hsrc : ∀ p : ℂ × ℂ, |‖p.1‖ - 1| < ε → |‖p.2‖ - 1| < ε → p ∈ c.source)
    (himg : ∀ p : ℂ × ℂ, |‖p.1‖ - 1| < ε → |‖p.2‖ - 1| < ε → c.toPartialEquiv p ∈ Y)
    (β : Circle) (G : C(unitInterval × Circle, X))
    (hG0 : ∀ u : Circle, G (0, u) = c.toPartialEquiv ((u : ℂ), (β : ℂ)))
    (hGY : ∀ p, G p ∈ Y) (x : X) (hG1 : ∀ u, G (1, u) = x) :
    ∃ d : ℂ → X, ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ d ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) d z)) ∧
      ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧
        (∀ z : ℂ, |‖z‖ - 1| < ε' → d z = c.toPartialEquiv (z, (β : ℂ))) ∧
        ∃ H : C(unitInterval × ℂ, X), (∀ z, H (1, z) = d z) ∧
          (∀ z : ℂ, ‖z‖ ≤ 1 → H (0, z) ∈ Y) ∧
          ∀ t z, |‖z‖ - 1| < ε' → H (t, z) = c.toPartialEquiv (z, (β : ℂ)) := by
  have hsrc' : Poincare4D.NativeImmersedCap.annulus ε ⊆ c.source := fun p hp => hsrc p hp.1 hp.2
  have himg' : ∀ p ∈ Poincare4D.NativeImmersedCap.annulus ε, c.toPartialEquiv p ∈ Y :=
    fun p hp => himg p hp.1 hp.2
  have hx : x ∈ Y := by rw [← hG1 1]; exact hGY (1, 1)
  let G' : ContinuousMap.Homotopy (Poincare4D.NativeImmersedCap.cutLoop Y c hε hsrc' himg' β)
      (ContinuousMap.const Circle (⟨x, hx⟩ : Y)) :=
    { toFun := fun p => ⟨G p, hGY p⟩
      continuous_toFun := G.continuous.subtype_mk _
      map_zero_left := fun u => Subtype.ext (hG0 u)
      map_one_left := fun u => Subtype.ext (hG1 u) }
  obtain ⟨d, hd, himm, ε', h0, h1, hcol, H, hH1, hH0, hfix⟩ :=
    Poincare4D.NativeImmersedCap.immersedCap_holds X Y hY c ε hε hsrc' himg' β ⟨⟨x, hx⟩, ⟨G'⟩⟩
  exact ⟨d, hd, fun z hz => himm z (mem_closedBall_zero_iff.mpr hz), ε', h0, h1, hcol, H, hH1,
    fun z hz => hH0 z (mem_closedBall_zero_iff.mpr hz), hfix⟩

end Poincare4D.NativeImmersedCapAudit

#print axioms Poincare4D.NativeImmersedCap.immersedCap_holds
#print axioms Poincare4D.NativeImmersedCapAudit.exact_expanded_immersed_cap
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.NativeImmersedCapAudit.exact_expanded_immersed_cap
  let some ci := env.find? n | throwError "Missing exact expanded consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact expanded consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "IMMERSED_CAP_EXACT_EXPANDED_RAW_CONSUMER_PASS"
