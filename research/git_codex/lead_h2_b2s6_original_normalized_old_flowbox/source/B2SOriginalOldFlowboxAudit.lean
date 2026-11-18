import B2SOriginalOldChamberSupplier
import B2SOriginalOldFlowboxSlice
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IE" => 𝓘(ℝ,E5)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z}

#check @exists_originalOldLocalFlow
#check @exists_originalOldFlowbox
#check @OriginalOldFlowbox.vertical
#check @OriginalOldFlowbox.slice_rank
#check @exists_originalOldFlowbox_birth_chamber
#check @exists_native_born_old_marked_exit
#print axioms exists_originalOldLocalFlow
#print axioms exists_originalOldFlowbox
#print axioms OriginalOldFlowbox.vertical
#print axioms OriginalOldFlowbox.slice_rank
#print axioms exists_originalOldFlowbox_birth_chamber

/-- Consume the newly supplied chamber on the same original chart and birth
in the accepted marked-exit theorem. -/
theorem original_old_flowbox_marked_exit_literal (S : MorseState D) (p : W U) (hint : nativeModel.IsInteriorPoint p)
    (hclear : p ∈ (interior Z.carrier \ closure D.N) \ oldMorseChartRegions S)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (Q : OriginalOldFlowbox S p) (R : ℝ) (B : NativeBirthHeight S Q.chart a (S.f p) b),
      0 < R ∧ B.δ = R ∧
      ∃ (F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))) (ε : ℝ),
        0 < ε ∧ √(2*ε) < F.low.r₀ ∧
        ∃ G : NativeBornTubeFlow F (bornOldTube B ε (-R/2) (R/2) (R/2)),
          let L := B.f (Q.chart (axis B.localBirth.r))-ε-(S.f p+(-R/2))
          0 < L ∧
          (∀ z : Circle, G.flow (bornAttachingCircle F ε z) 0 = bornAttachingCircle F ε z) ∧
          (∀ t ∈ Icc 0 L, ∀ z : Circle,
            B.f (G.flow (bornAttachingCircle F ε z) t) = B.f (Q.chart (axis B.localBirth.r))-ε-t) ∧
          ContMDiff (𝓡 1) IE ∞ (fun z : Circle => Q.chart.symm (G.flow (bornAttachingCircle F ε z) L)) ∧
          ∀ z : Circle,
            let x := G.flow (bornAttachingCircle F ε z) L
            (Q.chart.symm x) 0 = -R/2 ∧ S.f x = S.f p + (-R/2) ∧ x ∉ F.K ∧
            x ∈ (interior Z.carrier \ closure D.N) := by
  obtain ⟨Q,R,B,hR,hδ,F,C⟩ := exists_originalOldFlowbox_birth_chamber S p hint hclear hreg ha hab hb
  let ε := F.low.r₀ ^ 2 / 8
  have hε : 0 < ε := div_pos (sq_pos_of_pos F.low.hr₀) (by norm_num)
  have hr : √(2*ε) < F.low.r₀ := by
    apply (Real.sqrt_lt' F.low.hr₀).mpr
    dsimp only [ε]
    nlinarith [sq_pos_of_pos F.low.hr₀]
  obtain ⟨G,hL,hstart,_,hheight,_,hread,hmark⟩ := exists_native_born_old_marked_exit C hε hr
  refine ⟨Q,R,B,hR,hδ,F,ε,hε,hr,G,hL,hstart,hheight,hread,fun z => ?_⟩
  obtain ⟨hoff,hface,_,hlevel,hwhere,_⟩ := hmark z
  exact ⟨hface.2,hlevel,hoff,hwhere⟩

#print axioms original_old_flowbox_marked_exit_literal

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let motion := `B2SOriginalOldLocalFlow
  let box := `B2SOriginalOldFlowbox
  let slice := `B2SOriginalOldFlowboxSlice
  let chamber := `B2SOriginalOldChamberSupplier
  let makeMotion := ns ++ `exists_originalOldLocalFlow
  let makeBox := ns ++ `exists_originalOldFlowbox
  let vertical := ns ++ `OriginalOldFlowbox.vertical
  let rank := ns ++ `OriginalOldFlowbox.slice_rank
  let selectBirth := ns ++ `OriginalOldFlowbox.exists_birth_chamber
  let terminal := ns ++ `exists_originalOldFlowbox_birth_chamber
  let literal := ns ++ `original_old_flowbox_marked_exit_literal
  let oldOutlet := ns ++ `exists_native_born_old_marked_exit
  let makeHeight := ns ++ `exists_native_birth_height
  let makeField := ns ++ `exists_native_birth_field_in
  let oldSlice := ns ++ `exists_native_regular_height_chart
  let complete := `Poincare4D.NativeBoundaryFlow.exists_capped_complete_solution_family
  let smooth := `Poincare4D.RegularLevelSmoothTransport.exists_smooth_native_complete_family
  let rate := `DifferentialGeometry.Analysis.ODE.f_eq_sub_of_integralCurve_on_set
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `MorseState,`B2SData), (ns ++ `NativeBirthHeight,`B2SNativeBirthHeight),
    (ns ++ `NativeBirthField,`B2SNativeBirthField), (ns ++ `Circle,`B2SLocalStatements),
    (ns ++ `oldMorseChartRegions,`B2SNativeBirthState),
    (oldSlice,`B2SNativeBirthAtRegularPoint), (makeHeight,`B2SNativeBirthHeight),
    (makeField,`B2SNativeBirthField), (complete,`CappedNativeCompleteness),
    (smooth,`NativeSmoothRegularFlow),
    (rate,`DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport),
    (ns ++ `NativeBornOldChamber,`B2SBornOldChamber),
    (ns ++ `exists_native_born_old_marked_exit,`B2SBornOldOutlet),
    (ns ++ `bornFlowCylinder_to_old_slice,`B2SNativeBornRegularCylinder),
    (makeMotion,motion), (makeBox,box), (vertical,box), (rank,slice), (selectBirth,chamber),
    (terminal,chamber)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do
      throwError "Incorrect declaration origin {name} expected {mod}, got {ownerOf name}"
  let root ← liftIO IO.currentDir
  for mod in #[`B2SData,`B2SNativeBirthHeight,`B2SNativeBirthField,`B2SBornOldChamber,
      `B2SBornOldOutlet,`B2SNativeBornRegularCylinder] do
    let path ← liftIO (findOLean mod)
    unless path == root / "objects/imports" / (mod.toString ++ ".olean") do
      throwError "Incorrect original object provider {mod} {path}"
  logInfo m!"ORIGINAL_OWNERS_PASS count={transfers.size}"
  for (name, deps) in #[
      (makeMotion, #[complete,smooth,ns ++ `oldBirthRate_smooth]),
      (ns ++ `OriginalOldLocalFlow.level, #[rate,ns ++ `originalOldUnit_rate]),
      (makeBox, #[makeMotion,oldSlice,ns ++ `OriginalOldLocalFlow.level]),
      (vertical, #[ns ++ `OriginalOldFlowbox.line,ns ++ `OriginalOldLocalFlow.integral]),
      (rank, #[ns ++ `OriginalOldFlowbox.height_differential]),
      (selectBirth, #[makeHeight,makeField,vertical]),
      (terminal, #[makeBox,selectBirth]),
      (literal, #[terminal,oldOutlet])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    for dep in deps do
      unless ci.value.getUsedConstants.contains dep do
        throwError "Missing direct proof dependency {name} → {dep}"
    logInfo m!"DIRECT_USE_PASS {name} {deps}"
  let some literalInfo := env.find? literal | throwError "Missing literal target"
  if literalInfo.isAxiom || literalInfo.isUnsafe || literalInfo.isPartial ||
      (Lean.Compiler.getImplementedBy? env literal).isSome then
    throwError "Unaccepted literal declaration"
  let mut owned := #[literal]
  for mod in #[motion,box,slice,chamber] do
    let some i := env.getModuleIdx? mod | throwError "Missing owned module {mod}"
    let names := env.header.moduleData[i.toNat]!.constNames
    unless !names.isEmpty do throwError "Empty owned module {mod}"
    for name in names do
      let some ci := env.find? name | throwError "Missing owned declaration {name}"
      if ownerOf name != some mod || ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned declaration {name}"
    owned := owned ++ names
    logInfo m!"OWNED_PASS {mod} count={names.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      let some ci := env.find? name | throwError "Missing closure constant {name}"
      if ci.isUnsafe || ci.isPartial then throwError "Unaccepted closure declaration {name}"
      if (Lean.Compiler.getImplementedBy? env name).isSome then overrides := overrides.push name
      if ci.isAxiom then
        unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless visited.contains dependency do pending := pending.push dependency
      for expression in values.push ci.type do
        for dependency in expression.getUsedConstants do
          unless visited.contains dependency do pending := pending.push dependency
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"ORIGINAL_OLD_FLOWBOX_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
