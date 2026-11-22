import A9XNonvacuous
import A9XCoverRepair
import Lean

noncomputable section
set_option autoImplicit false
open Set Topology Lean Elab Command
open scoped ContDiff Manifold
open Poincare4D Poincare4D.A9X Poincare4D.PlacementContractR3 Poincare4D.Row4Design
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)

example : ¬ a9Target := not_a9Target
example : ¬ torusTransverseOnceTarget := not_torusTransverseOnceTarget
example : ¬ nativeCoreTorusTarget := not_nativeCoreTorusTarget
example : ¬ compatibleNativeCoreTorusTarget := not_compatibleNativeCoreTorusTarget
example : GeometricTower linearTree 2 := linearPinnedTower
example : BlockPin linearPinnedTower := linearPinnedTower_pin

example {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (E : Row3Geometry Q) : IsEmpty (PortIndex Q 1) := frozen_bridge_no_ports R E

example {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (C : OrientedCharts FourSpace (Handle Q))
    (f : C(CylinderSphere,Complement Q))
    (h : (R.compression a.1 a.2).sphere.HomotopyRel f (TorusCompression.piece true)) :
    ¬ ∃ S : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f,
      S.source.regular = univ :=
  markedSphere_no_fullRegular R a C h

example (Q : LevelTree) (G : GeometricTower Q 2) (pin : BlockPin G) :
    ∃ R : Row3Output (SpinesR3Assembly.finiteSpines Q 2),
      ∀ a : PortIndex Q 1, Nonempty (MarkedOneSidedCompression G.smoothStage R a) :=
  pinnedOneSidedCompressionTarget_holds Q G pin

example :
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines linearTree 2)) (a : PortIndex linearTree 1),
      Nonempty (MarkedOneSidedCompression linearPinnedTower.smoothStage R a) :=
  linear_markedOneSided_nonempty

example (b : Bool) : (S1 × signedRimDepth) ≃ₜ rimSourceOpen b := rimSourceHomeomorph b

example (b : Bool) (θ : ℝ) :
    (angularRimChart b θ).source = Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ signedRimDepth :=
  angularRimChart_source b θ

example : StripBoundaryModel ≃ₜ row3InwardStrip := stripBoundaryHomeomorph

example (β : S1) (q : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (sideModel β) q ∧ Function.Injective (fderiv ℝ (sideModel β) q) :=
  sideModel_regular β q

example (p : CylinderSphere) (hp : (3 : ℝ) / 4 < sourceRadius p) :
    (∃ (u : S1) (t : unitInterval), p = compressionSidePoint u t) ∨
    (∃ (b : Bool) (z : ℂ), z ∈ collarWindow ∧ p = capCartesian b z) ∨
    (∃ (b : Bool) (θ s : ℝ), |s| < rimWindowWidth ∧ p = angularRimChart b θ (0,s)) :=
  markedCompression_coverage p hp

section ExactRepair
variable {Q : LevelTree} (S : SmoothStage Q 2)
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

example : (markedOneSidedCompression S R a).sphere = foldRepaired R a := rfl

example :
    (R.compression a.1 a.2).sphere.HomotopyRel (foldRepaired R a) (TorusCompression.piece true) :=
  (markedOneSidedCompression S R a).fromOriginal

example :
    (baseRounded R a).HomotopyRel (foldRepaired R a) (foldExterior ∪ sourceRadius ⁻¹' {(7 : ℝ) / 8}) :=
  (markedOneSidedCompression S R a).fromRounded

example (b : Bool) (θ s : ℝ) (h : |s| < 1 / 15) :
    ∃ x : row3InwardStrip,
      x.val = inwardRoundingRead (R.compression a.1 a.2).phase foldWidth b (θ,s) ∧
      foldRepaired R a (compressionMeridian (Circle.exp θ) b s) = row3InwardStripMap Q a x :=
  (markedOneSidedCompression S R a).rim_read b θ s h

example (b : Bool) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (inwardRoundingRead (R.compression a.1 a.2).phase foldWidth b) q) :=
  inwardRoundingRead_rank _ foldWidth_pos b q

example (b : Bool) (z : ℂ) (h : (3 : ℝ) / 4 < ‖z‖ ∧ ‖z‖ < 16 / 17) :
    letI := S.charts
    let f := fun x => (foldRepaired R a (capCartesian b x)).val
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 4) ∞ f z ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) f z) :=
  (markedOneSidedCompression S R a).collar_stage b z h

example (b : Bool) :
    ∃ u : S1, ∃ x : residentDepthSource Q a,
      x.val = markedDepthPoint u (R.compression a.1 a.2).phase ∧
      (residentDepthChart Q a x).val = foldRepaired R a (compressionMeridian u b 0) :=
  markedCompression_resident_rim (markedOneSidedCompression S R a) b

end ExactRepair

private def auditClosure (env : Environment) (roots : Array Name) :
    CommandElabM (Std.HashSet Name × Array Name) := do
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut queue := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms := #[]
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing closure declaration {n}"
    if c.isUnsafe || c.isPartial then throwError "Unsafe or partial closure declaration {n}"
    if c.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom {n}"
      axioms := axioms.push n
    queue := queue ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then queue := queue ++ v.getUsedConstants
    match c with
    | .inductInfo i => queue := queue ++ i.ctors.toArray
    | .recInfo r => for e in r.rules do queue := queue ++ e.rhs.getUsedConstants
    | _ => pure ()
  pure (seen,axioms)

run_cmd do
  let env ← getEnv
  let ns := `Poincare4D.A9X
  let old := `Poincare4D.Thm51Rows34
  let modules := #[`A9XObstruction,`A9XRootRim,`A9XRepairContract,`A9XRimRank,
    `A9XRimWindow,`A9XStageCollar,`A9XRepair,`A9XNonvacuous,
    `A9XMeridianBand,`A9XSideRead,`A9XStripBoundary,`A9XAngularChart,`A9XCoverRepair]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
  for (n,m) in #[
    (`Poincare4D.Row4Design.a9Target,`R4DStatements),
    (old ++ `R2.torusTransverseOnceTarget,`R34Row3R2),
    (old ++ `R2.torusCompressionBridgeTarget,`R34Row3R2),
    (`Poincare4D.Row4Design.B4X.row3Geometry_isEmpty_of_lowNonterminal,`B4XNative),
    (`Poincare4D.ParentCollarLead.smoothStageTarget_holds_nov18,`Nov18SmoothStageClosed),
    (ns ++ `not_a9Target,`A9XObstruction),
    (ns ++ `markedSphere_no_fullRegular,`A9XRootRim),
    (ns ++ `pinnedOneSidedCompressionTarget_holds,`A9XRepair),
    (ns ++ `linear_markedOneSided_nonempty,`A9XNonvacuous),
    (ns ++ `markedCompression_rim_openChart,`A9XAngularChart),
    (ns ++ `markedCompression_coverage,`A9XCoverRepair)] do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"
  for n in owned do
    let some c := env.find? n | throwError "Missing owned declaration {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
  let (all,axs) ← auditClosure env owned
  unless #[`propext,`Classical.choice,`Quot.sound].all axs.contains do
    throwError "Unexpected total axiom set {axs}"
  let (repair,_) ← auditClosure env #[ns ++ `pinnedOneSidedCompressionTarget_holds,
    ns ++ `linear_markedOneSided_nonempty]
  for n in #[old ++ `R2.Row3Geometry, old ++ `CompressionNormalTube, `Poincare4D.Row4Design.a9Target,
      `Poincare4D.Row4Design.B4X.row3Geometry_isEmpty_of_lowNonterminal] do
    if repair.contains n then throwError "Empty-input or two-sided dependency in repaired producer: {n}"
  for n in #[old ++ `R2.r2_row3OutputTarget_holds, old ++ `row3InwardRoundedFromOriginal,
      ns ++ `foldRepaired_wider_rim_read, ns ++ `inwardRoundingRead_rank,
      ns ++ `foldStageCollar_regular, `Poincare4D.ParentCollarLead.smoothStageTarget_holds_nov18] do
    unless repair.contains n do throwError "Repaired aliases bypass actual supplier {n}"
  logInfo m!"A9X_AUDIT2_PASS OWNED {owned.size} CLOSURE {all.size} REPAIR_CLOSURE {repair.size} AXIOMS {axs}"
