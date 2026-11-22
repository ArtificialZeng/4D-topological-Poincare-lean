import B2SBornDeeperSlice
import B2SOriginalOldChamberSupplier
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

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}

#check @bornDeeperSlice_of_markedExit
#check @bornDeeperExtension_uniform_germ
#check @bornDeeperExtension_rank
#print axioms bornDeeperSlice_of_markedExit
#print axioms bornDeeperExtension_uniform_germ
#print axioms bornDeeperExtension_rank

/-- Exact read on a fixed incoming G, keeping both the original time-zero
attachment and the marked time L before continuing to a supplied c. -/
theorem original_born_deeper_slice_literal (G : BornDeeperIncomingFlow (ε := ε) F)
    (H : BornDeeperOutlet G) (hR : B.δ = R) (hε : 0 < ε)
    (hr : √(2*ε) < F.low.r₀) {c : ℝ} (hc : c ∈ Icc (-5*R/8) (-R/2)) :
    let L := B.f (Q.chart (axis B.localBirth.r))-ε-(S.f p+(-R/2))
    let T := L+(-R/2-c)
    IsClosedEmbedding (fun q : (Icc 0 T ×ˢ (univ : Set Circle)) => bornDeeperJoined G q.val) ∧
    (∀ z : Circle, bornDeeperJoined G (0,z) = bornAttachingCircle F ε z ∧
      bornDeeperJoined G (L,z) = G.flow (bornAttachingCircle F ε z) L) ∧
    ∀ z : Circle,
      let x := bornDeeperJoined G (T,z)
      x = Q.chart (Q.chart.symm (G.flow (bornAttachingCircle F ε z) L) - (-R/2-c) • axis 1) ∧
      (Q.chart.symm x) 0 = c ∧ S.f x = S.f p+c ∧ x ∉ F.K := by
  have E := bornDeeperSlice_of_markedExit G H hR hε hr hc
  refine ⟨E.joined_embedding,fun z => ?_,fun z => ?_⟩
  · exact ⟨(E.incoming 0 H.time_pos.le z).trans (G.zero _), E.incoming _ le_rfl z⟩
  · have he := E.outgoing (bornDeeperTime R c) ⟨E.time.1,le_rfl⟩ z
    obtain ⟨hcoord,hheight,_,_,hoff⟩ := E.end_mark z
    exact ⟨he,hcoord,hheight,hoff⟩

/-- The admitted chart and accepted marked exit supply the fixed witness
to which every deeper slice result applies. -/
theorem exists_original_born_deeper_slices (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p)
    (hclear : p ∈ (interior Z.carrier \ closure D.N) \ oldMorseChartRegions S)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (Q : OriginalOldFlowbox S p) (R : ℝ) (B : NativeBirthHeight S Q.chart a (S.f p) b),
      0 < R ∧ B.δ = R ∧
      ∃ (F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))) (ε : ℝ),
        0 < ε ∧ √(2*ε) < F.low.r₀ ∧
        ∃ G : BornDeeperIncomingFlow (ε := ε) F, BornDeeperOutlet G ∧
          ∀ c ∈ Icc (-5*R/8) (-R/2), BornDeeperSlice G c := by
  obtain ⟨Q,R,B,hR,hδ,F,C⟩ := exists_originalOldFlowbox_birth_chamber S p hint hclear hreg ha hab hb
  let ε := F.low.r₀ ^ 2 / 8
  have hε : 0 < ε := div_pos (sq_pos_of_pos F.low.hr₀) (by norm_num)
  have hr : √(2*ε) < F.low.r₀ := (Real.sqrt_lt' F.low.hr₀).mpr (by
    dsimp only [ε]
    nlinarith [sq_pos_of_pos F.low.hr₀])
  obtain ⟨G,hL,_,hstays,hheight,_,_,hmark⟩ := exists_native_born_old_marked_exit C hε hr
  have H : BornDeeperOutlet G :=
    ⟨hL,hstays,hheight,fun z => (hmark z).2.1,fun z => (hmark z).2.2.1⟩
  exact ⟨Q,R,B,hR,hδ,F,ε,hε,hr,G,H,fun _ hc => bornDeeperSlice_of_markedExit G H hδ hε hr hc⟩

#print axioms original_born_deeper_slice_literal
#print axioms exists_original_born_deeper_slices

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let strip := `B2SBornDeeperStrip
  let continuation := `B2SBornDeeperContinuation
  let rank := `B2SBornDeeperRank
  let slice := `B2SBornDeeperSlice
  let chart := ns ++ `OriginalOldFlowbox
  let motionLine := ns ++ `OriginalOldFlowbox.line
  let chamber := ns ++ `exists_originalOldFlowbox_birth_chamber
  let outlet := ns ++ `exists_native_born_old_marked_exit
  let oldGerm := ns ++ `NativeBornTubeFlow.germ_old
  let oldRate := ns ++ `originalOldUnit_rate
  let uniq := `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
  let originalRank := ns ++ `bornAttachingCircle_rank
  let geometry := ns ++ `bornDeeperCoord_clear
  let equation := ns ++ `bornDeeperExtension_integral
  let germ := ns ++ `bornDeeperExtension_uniform_germ
  let outgoingRank := ns ++ `bornDeeperExtension_rank
  let terminal := ns ++ `bornDeeperSlice_of_markedExit
  let literal := ns ++ `original_born_deeper_slice_literal
  let applied := ns ++ `exists_original_born_deeper_slices
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `MorseState,`B2SData), (ns ++ `Circle,`B2SLocalStatements),
    (ns ++ `NativeBirthHeight,`B2SNativeBirthHeight), (ns ++ `NativeBirthField,`B2SNativeBirthField),
    (ns ++ `bornAttachingCircle,`B2SNativeBornAttachingCircle),
    (originalRank,`B2SNativeBornAttachingCircle),
    (chart,`B2SOriginalOldFlowbox), (motionLine,`B2SOriginalOldFlowbox),
    (chamber,`B2SOriginalOldChamberSupplier), (outlet,`B2SBornOldOutlet),
    (oldGerm,`B2SNativeBornRegularCylinder), (oldRate,`B2SOriginalOldLocalFlow),
    (uniq,`Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique),
    (geometry,strip), (equation,strip), (germ,continuation), (outgoingRank,rank), (terminal,slice)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do
      throwError "Incorrect declaration origin {name} expected {mod}, got {ownerOf name}"
  let root ← liftIO IO.currentDir
  for mod in #[`B2SData,`B2SNativeBirthHeight,`B2SNativeBirthField,`B2SBornOldOutlet,
      `B2SOriginalOldFlowbox,`B2SOriginalOldChamberSupplier] do
    let path ← liftIO (findOLean mod)
    unless path == root / "objects/imports" / (mod.toString ++ ".olean") do
      throwError "Incorrect original object provider {mod} {path}"
  logInfo m!"ORIGINAL_OWNERS_PASS count={transfers.size}"
  for (name, deps) in #[
      (ns ++ `bornDeeperStrip_fields, #[ns ++ `NativeBirthHeight.germ_off,
        ns ++ `NativeBirthField.eq_off, ns ++ `bornUnitField_germ_off]),
      (equation, #[motionLine,ns ++ `OriginalOldLocalFlow.integral]),
      (germ, #[uniq,equation,oldGerm]),
      (outgoingRank, #[ns ++ `bornDeeperExitCoord_rank,ns ++ `bornDeeperCoord_axis]),
      (terminal, #[geometry,germ,oldRate,outgoingRank,ns ++ `bornDeeperJoined_closedEmbedding]),
      (literal, #[terminal]),
      (applied, #[chamber,outlet,terminal])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    for dep in deps do
      unless ci.value.getUsedConstants.contains dep do
        throwError "Missing direct proof dependency {name} → {dep}"
    logInfo m!"DIRECT_USE_PASS {name} {deps}"
  let some literalInfo := env.find? literal | throwError "Missing literal target"
  if literalInfo.isAxiom || literalInfo.isUnsafe || literalInfo.isPartial ||
      (Lean.Compiler.getImplementedBy? env literal).isSome then
    throwError "Unaccepted literal declaration"
  let some appliedInfo := env.find? applied | throwError "Missing integrated application"
  if appliedInfo.isAxiom || appliedInfo.isUnsafe || appliedInfo.isPartial ||
      (Lean.Compiler.getImplementedBy? env applied).isSome then
    throwError "Unaccepted integrated application"
  let mut owned := #[literal,applied]
  for mod in #[strip,continuation,rank,slice] do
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
  logInfo m!"BORN_DEEPER_SLICE_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
