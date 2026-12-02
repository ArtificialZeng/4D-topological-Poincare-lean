import B2SOriginalMarkedNonlocalTerminal
import B2SOriginalMarkedLocalStrip
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => (𝓡 1)
local notation "IC" => (ModelWithCorners.prod IR IS)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε lo hi : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}

#check @OriginalOldStrip.confine
#check @originalNonlocal_initial_germ
#check @exists_originalMarkedNonlocalExit
#check @exists_originalMarkedLocalStrip
#print axioms exists_originalMarkedNonlocalExit
#print axioms OriginalOldStrip.confine
#print axioms originalNonlocal_initial_germ

/-- Read the original start, the actual old marked outlet, and the prescribed
out-of-chart endpoint in the same exact parameterization. -/
theorem original_marked_nonlocal_literal (G : BornDeeperIncomingFlow (ε := ε) F)
    (H : BornDeeperOutlet G) (hR : B.δ = R) (hε : 0 < ε)
    (hr : √(2*ε) < F.low.r₀)
    {C : OriginalOldStrip F lo hi} (A : OriginalMarkedStripAdmission G C)
    (hOutside : C.K ∩ S.f ⁻¹' ({lo}:Set ℝ) ⊆ Q.chart.targetᶜ) :
    ∃ N : NativeBornTubeFlow F C.K,
      let L := B.f (Q.chart (axis B.localBirth.r))-ε-(S.f p+(-R/2))
      let T := S.f p+(-R/2)-lo
      let J := originalNonlocalJoined G N
      ContMDiff IC nativeModel ∞ J ∧
      IsClosedEmbedding (fun q : (Icc 0 (L+T) ×ˢ (univ : Set Circle)) => J q.val) ∧
      (∀ z : Circle, J (0,z) = bornAttachingCircle F ε z ∧
        J (L,z) = G.flow (bornAttachingCircle F ε z) L) ∧
      ∀ z : Circle, S.f (J (L+T,z)) = lo ∧ B.f (J (L+T,z)) = lo ∧
        J (L+T,z) ∉ Q.chart.target ∧
        Injective (mfderiv IS nativeModel (fun w : Circle => J (L+T,w)) z) := by
  obtain ⟨N,E,hout⟩ := exists_originalMarkedNonlocalExit G A H hR hε hr hOutside
  refine ⟨N,E.joined_smooth,E.joined_embedded,fun z => ?_,fun z => ?_⟩
  · exact ⟨(E.exact_incoming 0 H.time_pos.le z).trans (G.zero _),E.exact_incoming _ le_rfl z⟩
  · exact ⟨(E.end_mark z).2.1,(E.end_mark z).2.2.1,hout z,E.end_mark_rank z⟩

/-- The same admitted trace runs strictly past the previous low chart mark
in the concrete compact strip that is already available from Q. -/
theorem original_marked_local_segment_actual (G : BornDeeperIncomingFlow (ε := ε) F)
    (H : BornDeeperOutlet G) (hR : B.δ = R) (hε : 0 < ε)
    (hr : √(2*ε) < F.low.r₀) :
    ∃ C : OriginalOldStrip F (S.f p-3*R/4) (S.f p-3*R/8),
      ∃ N : NativeBornTubeFlow F C.K,
        OriginalMarkedStripContinuation G N ∧
        ∀ z : Circle, S.f (originalNonlocalCylinder G N (R/4,z)) = S.f p-3*R/4 := by
  obtain ⟨C,_,A⟩ := exists_originalMarkedLocalStrip G H hR
  obtain ⟨N,E⟩ := exists_originalMarkedStripContinuation G A H hR hε hr
  have hT : S.f p+(-R/2)-(S.f p-3*R/4) = R/4 := by ring
  have hRpos : 0 < R := hR ▸ B.δ_pos
  refine ⟨C,N,E,fun z => ?_⟩
  have h := E.trace (R/4) (by rw [hT]; exact ⟨by positivity,le_rfl⟩) z
  rw [h.2.1]
  ring

#print axioms original_marked_nonlocal_literal
#print axioms original_marked_local_segment_actual

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let strip := `B2SOriginalOldStrip
  let continuation := `B2SOriginalMarkedNonlocal
  let rank := `B2SOriginalNonlocalRank
  let terminal := `B2SOriginalMarkedNonlocalTerminal
  let localStrip := `B2SOriginalMarkedLocalStrip
  let literal := ns ++ `original_marked_nonlocal_literal
  let applied := ns ++ `original_marked_local_segment_actual
  let bornFlow := ns ++ `exists_nativeBornTubeFlow_in
  let oldEq := ns ++ `NativeBornTubeFlow.eq_old_nonlocal
  let lane := ns ++ `OriginalOldStrip.forward_germ
  let confine := ns ++ `OriginalOldStrip.confine
  let seam := ns ++ `originalNonlocal_initial_germ
  let originalSeam := ns ++ `bornDeeperExtension_uniform_germ
  let deeperOde := ns ++ `bornDeeperExtension_integral
  let marked := ns ++ `exists_originalMarkedStripContinuation
  let endOutside := ns ++ `exists_originalMarkedNonlocalExit
  let localProducer := ns ++ `exists_originalMarkedLocalStrip
  let uniq := `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
  let origRank := ns ++ `bornAttachingCircle_rank
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `MorseState,`B2SData), (ns ++ `Circle,`B2SLocalStatements),
    (ns ++ `NativeBirthHeight,`B2SNativeBirthHeight), (ns ++ `NativeBirthField,`B2SNativeBirthField),
    (ns ++ `BornDeeperOutlet,`B2SBornDeeperStrip), (ns ++ `bornDeeperExtension,`B2SBornDeeperStrip),
    (origRank,`B2SNativeBornAttachingCircle), (originalSeam,`B2SBornDeeperContinuation),
    (deeperOde,`B2SBornDeeperStrip), (bornFlow,`B2SNativeBornRegularFlow),
    (ns ++ `exists_native_born_old_marked_exit,`B2SBornOldOutlet),
    (ns ++ `OriginalOldFlowbox.line,`B2SOriginalOldFlowbox),
    (uniq,`Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique),
    (confine,strip), (seam,continuation), (marked,terminal), (endOutside,terminal),
    (localProducer,localStrip)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do
      throwError "Incorrect declaration origin {name} expected {mod}, got {ownerOf name}"
  let root ← liftIO IO.currentDir
  for mod in #[`B2SData,`B2SNativeBornRegularFlow,`B2SBornOldOutlet,`B2SBornDeeperStrip,
      `B2SBornDeeperContinuation,`B2SOriginalOldFlowbox] do
    let path ← liftIO (findOLean mod)
    unless path == root / "objects/imports" / (mod.toString ++ ".olean") do
      throwError "Incorrect original object provider {mod} {path}"
  logInfo m!"ORIGINAL_OWNERS_PASS count={transfers.size}"
  for (name, deps) in #[
      (ns ++ `OriginalOldStrip.exists_flow, #[bornFlow]),
      (lane, #[ns ++ `OriginalOldStrip.side,ns ++ `OriginalOldFlowbox.line,oldEq]),
      (confine, #[lane,ns ++ `NativeBornTubeFlow.level_of_stays]),
      (seam, #[uniq,deeperOde,oldEq]),
      (ns ++ `originalNonlocal_incoming_germ, #[seam,originalSeam]),
      (ns ++ `originalNonlocalMark_rank, #[origRank]),
      (marked, #[seam,ns ++ `originalNonlocalCylinder_rank,ns ++ `originalNonlocalJoined_closedEmbedding]),
      (literal, #[endOutside]),
      (applied, #[localProducer,marked])] do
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
  for mod in #[strip,continuation,rank,terminal,localStrip] do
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
  logInfo m!"ORIGINAL_NONLOCAL_STRIP_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
