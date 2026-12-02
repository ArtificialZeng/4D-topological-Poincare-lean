import B2SBornOldOutlet
import B2SBornFaceRead
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Filter Function Topology TopologicalSpace Bundle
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
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

#check @exists_native_born_core_exit
#check @bornExitFlow_crosses_face
#check @bornExitFlow_original_chart_overlap
#check @exists_native_born_old_box_exit
#check @exists_native_born_old_marked_exit
#check @bornFlowCylinder_to_old_slice
#check @NativeBornTubeFlow.germ_old
#print axioms exists_native_born_core_exit
#print axioms bornExitFlow_crosses_face
#print axioms bornExitFlow_original_chart_overlap
#print axioms exists_native_born_old_box_exit
#print axioms exists_native_born_old_marked_exit

/-- Literal first-face read of the original flow, with its original circle phases. -/
example (F : NativeBirthField B O) {ε : ℝ} (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ G : NativeBornTubeFlow F (bornExitChamberImage F ε), tsupport G.field ⊆ F.K ∧
      ∀ z : Circle,
        let T := (F.low.r₀ / ‖bornExitDirection F z‖)^2/2 - ε
        (∀ t ∈ Icc 0 T, B.f (G.flow (bornAttachingCircle F ε z) t) =
          B.f (e (axis B.localBirth.r))-ε-t) ∧
        ‖F.low.χ.symm (G.flow (bornAttachingCircle F ε z) T)‖ = F.low.r₀ ∧
        (∀ᶠ t : ℝ in 𝓝[>] T, G.flow (bornAttachingCircle F ε z) t ∈ G.region ∧
          F.low.r₀ < ‖F.low.χ.symm (G.flow (bornAttachingCircle F ε z) t)‖) := by
  obtain ⟨G,hK,hPath⟩ := exists_native_born_core_exit F hε hr
  refine ⟨G,hK,fun z => ?_⟩
  obtain ⟨_,_,hLevel,_,hFace⟩ := hPath z
  refine ⟨fun t ht => (hLevel t ht).2.1,hFace,?_⟩
  filter_upwards [bornExitFlow_crosses_face F hε hr G z] with t ht using ⟨ht.1,ht.2.1⟩

/-- Literal outlet read at the old height in the same chart and on the same circle. -/
example (F : NativeBirthField B O) {lo hi width ε : ℝ}
    (Q : NativeBornOldChamber F lo hi width)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ G : NativeBornTubeFlow F (bornOldTube B ε lo hi width),
      let L := B.f (e (axis B.localBirth.r))-ε-(h₀+lo)
      IsEmbedding (fun q : (Icc 0 L ×ˢ (univ : Set Circle)) =>
        G.flow (bornAttachingCircle F ε q.val.2) q.val.1) ∧
      ContMDiff (𝓡 1) IE ∞ (fun z : Circle =>
        e.symm (G.flow (bornAttachingCircle F ε z) L)) ∧
      (∀ z : Circle, G.flow (bornAttachingCircle F ε z) 0 = bornAttachingCircle F ε z) ∧
      ∀ z : Circle,
        let x := G.flow (bornAttachingCircle F ε z) L
        x ∉ F.K ∧ (e.symm x) 0 = lo ∧ e (e.symm x) = x ∧ S.f x = h₀+lo ∧
        x ∈ interior Z.carrier \ closure D.N ∧
        (fun q => (⟨q,G.field q⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 x]
          (fun q => ⟨q,(-dfV fiveModel S.f S.V q)⁻¹ • S.V q⟩) := by
  obtain ⟨G,_,hStart,_,_,hEmb,hRead,hMark⟩ := exists_native_born_old_marked_exit Q hε hr
  refine ⟨G,hEmb,hRead,hStart,fun z => ?_⟩
  obtain ⟨hOut,hFace,hInv,hLevel,hClear,hGerm⟩ := hMark z
  exact ⟨hOut,hFace.2,hInv,hLevel,hClear,hGerm⟩

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let coord := `B2SBornExitCoordinates
  let core := `B2SBornCoreExit
  let face := `B2SBornFaceRead
  let chamber := `B2SBornOldChamber
  let box := `B2SBornOldExit
  let outlet := `B2SBornOldOutlet
  let firstExit := ns ++ `exists_native_born_core_exit
  let cross := ns ++ `bornExitFlow_crosses_face
  let overlap := ns ++ `bornExitFlow_original_chart_overlap
  let boxExit := ns ++ `exists_native_born_old_box_exit
  let outletExit := ns ++ `exists_native_born_old_marked_exit
  let consumer := ns ++ `bornFlowCylinder_to_old_slice
  let attach := ns ++ `bornAttachingCircle
  let germ := ns ++ `NativeBornTubeFlow.germ_old
  let localModel := ns ++ `bornNegativePlane_model_descent
  let makeTube := ns ++ `exists_nativeBornTubeFlow
  let makeTubeIn := ns ++ `exists_nativeBornTubeFlow_in
  let drift := ns ++ `NativeBornTubeFlow.level_of_stays
  let uniq := `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `BoundaryData,`B2SData), (ns ++ `MorseState,`B2SData),
    (ns ++ `Circle,`B2SLocalStatements), (ns ++ `NativeBirthHeight,`B2SNativeBirthHeight),
    (ns ++ `NativeBirthField,`B2SNativeBirthField),
    (attach,`B2SNativeBornAttachingCircle), (localModel,`B2SNativeBornAttachingCircle),
    (ns ++ `NativeBirthField.low_model,`B2SNativeBirthField),
    (ns ++ `bornUnitField_germ_off,`B2SNativeBornCylinderCore),
    (ns ++ `bornCylinder,`B2SNativeBornCylinderCore),
    (germ,`B2SNativeBornRegularCylinder), (makeTube,`B2SNativeBornRegularFlow),
    (makeTubeIn,`B2SNativeBornRegularFlow), (drift,`B2SNativeBornRegularFlow),
    (consumer,`B2SNativeBornRegularCylinder), (uniq,`Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique),
    (ns ++ `bornExitDrop,coord), (firstExit,core), (cross,face), (overlap,face),
    (ns ++ `NativeBornOldChamber,chamber), (boxExit,box), (outletExit,outlet)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do
      throwError "Incorrect declaration origin {name} expected {mod}, got {ownerOf name}"
  let root ← liftIO IO.currentDir
  for mod in #[`B2SLocalStatements,`B2SData,`B2SNativeBirthHeight,`B2SNativeBirthField,
      `B2SNativeBornAttachingCircle,`B2SNativeBornCylinderCore,`B2SNativeBornRegularFlow,
      `B2SNativeBornRegularCylinder] do
    let path ← liftIO (findOLean mod)
    unless path == root / "objects/imports" / (mod.toString ++ ".olean") do
      throwError "Incorrect original object provider {mod} {path}"
  logInfo m!"ORIGINAL_OWNERS_PASS count={transfers.size}"
  for (name, deps) in #[
      (ns ++ `bornAttaching_integral_of_sup_lt, #[localModel]),
      (ns ++ `bornExitFlow_eq, #[uniq,ns ++ `bornCylinder_integral_of_sup_lt]),
      (firstExit, #[makeTubeIn,ns ++ `bornExitFlow_eq]),
      (cross, #[ns ++ `bornExitFlow_eq,ns ++ `bornExitFace_coordinate]),
      (overlap, #[ns ++ `NativeBirthHeight.on_chart]),
      (ns ++ `bornOldVertical_curve, #[germ,ns ++ `NativeBornOldChamber.old_vertical]),
      (boxExit, #[makeTube,drift,ns ++ `bornOldTube_regular,ns ++ `bornAttachingCircle_support]),
      (outletExit, #[boxExit,consumer,germ])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    for d in deps do
      unless ci.value.getUsedConstants.contains d do throwError "Missing direct proof dependency {name} → {d}"
    logInfo m!"DIRECT_USE_PASS {name} {deps}"
  let mut owned := #[]
  for mod in #[coord,core,face,chamber,box,outlet] do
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
  logInfo m!"BORN_EXIT_TRAP_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
