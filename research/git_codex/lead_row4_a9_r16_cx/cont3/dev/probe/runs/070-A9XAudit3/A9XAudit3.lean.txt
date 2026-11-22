import A9XNegativeA93
import A9XPinnedAssembly3
import A9XPositiveJets3
import A9XPushedCap3
import A9XInwardPairing3
import Lean

noncomputable section
set_option autoImplicit false
open Set Topology Lean Elab Command
open Poincare4D Poincare4D.A9X Poincare4D.PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)

example : ¬ Poincare4D.Row34R3.CompatibleInwardGeometryTarget := not_compatibleInwardGeometryTarget
example : ¬ Poincare4D.Row34R3.a9Target := not_r3_a9Target

example {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1)
    (h : Q.sign 1 a.1 a.2 = true) :
    ¬ ∃ E : Poincare4D.Row34R3.Row3Geometry Q, RootChartsCompatible S E.charts :=
  negativePort_no_compatible_inward S a h

example : Nonempty {G : GeometricTower negativeUnaryTower 2 // BlockPin G} :=
  Row34R3.pinnedTower_nonempty negativeUnaryTower 2 negativeUnary_low

example : negativeUnaryTower.sign 1 negativeUnaryPort.1 negativeUnaryPort.2 = true := rfl

example (Q : LevelTree) (a : PortIndex Q 1) :
    IsProperMap (actualExtendedCore Q a) ∧
      Subtype.val '' range (actualExtendedCore Q a) = extendedCoreSet Q a :=
  ⟨actualExtendedCore_proper Q a,actualExtendedCore_image Q a⟩

example :
    ∃ (p : S1 × S1) (z : Plane),
      A9A.inwardTorus unaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds unaryPort p =
        actualExtendedCore unaryTower unaryPort z := pinnedInwardTorus_incidence

example : PinnedTorusChartAgreement (nativePortAtlas unaryPort) := by
  intro a p
  exact nativePortAtlas_chart unaryPort
    (Row34R3.inwardTorus_in_nativeChart unaryTower a Row34R3.witnessedRadius
      Row34R3.witnessedRadius_bounds p)

example :
    Function.Injective ((fderiv ℝ pinnedTorusModel 0).coprod
      (fderiv ℝ positiveCoreModel pinnedCoreMeetParameter)) := pinnedLocalJets_transverse

example : unscaleGenerator (positiveCoreModel pinnedCoreMeetParameter) ∈ strictStrip := by
  apply unscaleGenerator_strict
  all_goals norm_num [positiveCoreModel,pinnedCoreMeetParameter,GlobalSelfPlumbing.normalRadius,
    GlobalSelfPlumbing.portRadius,norm_smul,Complex.norm_I,Complex.I_ne_zero]

example (Q : LevelTree) (a₀ a : PortIndex Q 1) (r : ℝ) (hr : 0 < r ∧ r < 1) :
    ∃ S : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1
        (nativePortAtlas a₀)) (A9A.inwardTorus Q r hr a), S.source.regular = univ :=
  ⟨actualInwardTorusImmersion Q a₀ a r hr,actualInwardTorus_regular Q a₀ a r hr⟩

example : ∃ R : Row3Output (SpinesR3Assembly.finiteSpines unaryTower 2),
    ∃ p ∈ unfoldedInnerJoin false,
      ∀ c : OpenPartialHomeomorph (Handle unaryTower) FourSpace,
        (unfoldedAtOneSeventh R unaryPort p).val.val ∉ c.source := by
  obtain ⟨R⟩ := r2_row3OutputTarget_holds unaryTower (Row34R3.unary_low 2)
  exact ⟨R,unfoldedInnerJoin_has_no_open_chart R unaryPort false⟩

example {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (b : Bool) (C : OrientedCharts FourSpace (Handle Q))
    (f : C(CylinderSphere,Complement Q))
    (H : (unfoldedAtOneSeventh R a).HomotopyRel f (unfoldedInnerJoin b)) :
    ¬ ∃ S : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f,
      S.source.regular = univ := unfoldedInnerJoin_no_relative_smoothing R a b C H

example : ∃ R : Row3Output (SpinesR3Assembly.finiteSpines unaryTower 2),
    ∀ p : UnfoldedCollarCircle,
      unfoldedCircleCollarPush R unaryPort false Row34R3.witnessedRadius
          Row34R3.witnessedRadius_bounds (0,p) =
        unfoldedAtOneSeventh R unaryPort (compressionMeridian p.1 false p.2.val) ∧
      (unfoldedCircleCollarPush R unaryPort false Row34R3.witnessedRadius
          Row34R3.witnessedRadius_bounds (1,p)).val.val ∈ (strictNativeChart unaryPort).target := by
  obtain ⟨R⟩ := r2_row3OutputTarget_holds unaryTower (Row34R3.unary_low 2)
  exact ⟨R,fun p => ⟨unfoldedCircleCollarPush_initial R unaryPort false _ _ p,
    unfoldedCircleCollarPush_target R unaryPort false _ _ p⟩⟩

example : Row34R3.ParallelCapWhitneyPairingTarget ↔ inwardFamilyCoefficientTarget :=
  parallelCapWhitneyPairing_iff_coefficients

example (hg : Row34R3.CompatibleInwardGeometryTarget) (hc : Row34R3.CapInteriorSmoothingTarget)
    (hw : Row34R3.ParallelCapWhitneyPairingTarget) : Row34R3.a9Target :=
  Row34R3.a9Target_of_parts hg hc hw

private def checkClosure (env : Environment) (roots : Array Name) :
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
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isUnsafe || c.isPartial then throwError "Unsafe or partial dependency {n}"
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
  let modules := #[`A9XAngleAtlas3,`A9XTorusSource3,`A9XPortAtlas3,`A9XTorusImmersion3,
    `A9XCoreParam3,`A9XCoreSupport3,`A9XActualCore3,`A9XCapJoin3,`A9XPushedCap3,
    `A9XGeneratorRead3,`A9XGeneratorArms3,`A9XGeneratorNative3,`A9XPositiveIncidence3,
    `A9XCylinderContact3,`A9XCornerRank3,`A9XNegativeModel3,`A9XNegativeCorner3,
    `A9XNativeCompatible3,`A9XNegativeA93,`A9XInwardPairing3,`A9XPinnedAssembly3,`A9XPositiveJets3]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
  for (n,m) in #[
    (`Poincare4D.Row34R3.Row3Geometry,`R3CRow3),
    (`Poincare4D.Row34R3.a9Target,`R3CRow3),
    (`Poincare4D.Row34R3.a9Target_of_parts,`R3CAssembly),
    (`Poincare4D.A9A.Row3GeometryInward,`A9AGlobalWindows),
    (`Poincare4D.A9A.CompatibleInwardGeometryTarget,`A9AGlobalWindows),
    (`Poincare4D.A9A.CapInteriorSmoothingTarget,`A9AGlobalWindows),
    (`Poincare4D.A9A.ParallelCapWhitneyPairingTarget,`A9AGlobalWindows),
    (ns ++ `not_r3_a9Target,`A9XNegativeA93),
    (ns ++ `pinnedCoreTorusWitness,`A9XActualCore3),
    (ns ++ `pinnedInwardTorus_incidence,`A9XPositiveIncidence3),
    (ns ++ `pinnedLocalJets_transverse,`A9XPositiveJets3),
    (ns ++ `pinnedGeometry_from_coreWindow,`A9XPinnedAssembly3),
    (ns ++ `unfoldedCollarPush_native_regular,`A9XPushedCap3),
    (ns ++ `unfoldedCircleCollarPush_target,`A9XPushedCap3),
    (ns ++ `parallelCapWhitneyPairing_iff_coefficients,`A9XInwardPairing3)] do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"
  for n in owned do
    let some c := env.find? n | throwError "Missing owned declaration {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
  let (all,axs) ← checkClosure env owned
  unless #[`propext,`Classical.choice,`Quot.sound].all axs.contains do
    throwError "Unexpected total axiom set {axs}"
  let (negative,_) ← checkClosure env #[ns ++ `not_r3_a9Target]
  for name in #[ns ++ `negativeExtendedCore_raw_corner,ns ++ `negativeLeft_flow,
    ns ++ `negativeMiddle_flow,ns ++ `normalize_to_compatible_rank,ns ++ `rawCorner_excludes_rank_two,
    `Poincare4D.VAX.pinnedTower_pin] do
    unless negative.contains name do throwError "Refutation bypasses geometric proof {name}"
  for name in #[`Poincare4D.Thm51Rows34.R2.Row3Geometry,
    `Poincare4D.Row4Design.B4X.row3Geometry_isEmpty_of_lowNonterminal,
    `Poincare4D.Thm51Rows34.R2.CompressionNormalTube] do
    if negative.contains name then throwError "Refutation depends on earlier contract {name}"
  logInfo m!"A9X_AUDIT3_PASS OWNED {owned.size} CLOSURE {all.size} NEGATIVE_CLOSURE {negative.size} AXIOMS {axs}"
