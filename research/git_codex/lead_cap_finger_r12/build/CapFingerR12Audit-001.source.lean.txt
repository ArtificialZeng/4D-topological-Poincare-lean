import PairPreparationOfLabel
import Lean
import JointPreparationTarget
import OriginalWhitneyThickenedAtTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerJointData
open ActualOriginalCapFingerInitialState
open ActualOriginalAccumulatedCapFingerStep
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualCollarImmersionBridge (planeCoordinates)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient)
open CoreReembedding


open ActualOriginalResidualGroupLabels (selectedResidualWhiskerClause)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Poincare4D.ActualOriginalCapFingerJointData.pairPreparation_of_label
  let some (.thmInfo info) := env.find? root | throwError "Missing theorem {root}"
  let expected ← liftTermElabM do
    let expr ← Term.elabType (← `(
∀    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (J : Type) [Fintype J]
    (S : C(CellBoundary 3,ieSet T v))
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (hy0 : (y0 : ℂ) = z₀)
    (oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T v) 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    0 < R → ContMDiff IPlane JFour ∞ g →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (ActualImmersionSelfPairs.doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    (∀ k, mu k = 1 ∨ mu k = -1) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inl k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = -mu k) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inr k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = mu k) →
    selectedResidualWhiskerClause S ⟨fun y : closedBall (0 : ℂ) R => g y.val,hg⟩
      E qUnit y0 hu mu sigmaUnit →
    ActualOriginalWhitneyThickenedFamily.repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit →
    ∀ k : J, ∃ P : PairPreparation (ieSet T v) g R z₀,
      ∃ A : OriginalPairInputs T hT w,
        A.F = F ∧ A.g = g ∧ HEq A.preparation P
    ))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars expr
  unless (← liftTermElabM <| Meta.isDefEq info.type expected) do
    throwError "Changed exact original preparation contract"
  liftIO <| IO.println "EXACT_TYPE pairPreparation_of_label SAME_F_g_PREPARATION"
  for missing in #[`Poincare4D.ActualOriginalCapFingerJointData.iteration_of_emptyResidual,
      `Poincare4D.ActualOriginalCapFingerJointData.originalCapFingerIteration_of_R2] do
    if (env.find? missing).isSome then throwError "Unexpected blocked theorem {missing}"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PairPreparationOfLabel]
  let mut ownedNames : Array Name := #[]
  let mut privateCount := 0
  let mut generatedCount := 0
  for modName in owned do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing owned module data {modName}"
    if data.constNames.isEmpty then throwError "No owned declarations in {modName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map (·.toNat) == some idx.toNat do
        throwError "Changed declaration origin {modName} {name}"
      let some info := env.find? name | throwError "Missing owned declaration {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned declaration {name}"
      let axioms ← collectAxioms name
      unless axioms.all allowed.contains do throwError "Nonstandard owned axioms {name}: {axioms}"
      ownedNames := ownedNames.push name
      if isPrivateName name then privateCount := privateCount + 1
      if name.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT {modName} {name} {axioms}"
  let inheritedCoreRuntime : Array (Name × Name) := #[
    (`Lean.Name.anonymous, `Lean.Name.anonymous._override),
    (`Lean.Name.str, `Lean.Name.str._override),
    (`Lean.Name.num, `Lean.Name.num._override),
    (`Nat.repr, `Nat.reprFast),
    (`List.attachWith, Lean.mkPrivateNameCore `Init.Data.List.Attach `List.attachWithImpl),
    (`Array.foldlM, `Array.foldlMUnsafe)]
  let mut seen : Std.HashSet Name := {}
  let mut closureAxioms : Array Name := #[]
  let mut stack := ownedNames
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Unknown closure declaration {name}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial closure {name}"
      if let some imp := Lean.Compiler.getImplementedBy? env name then
        unless inheritedCoreRuntime.contains (name,imp) do throwError "Replaced closure {name} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {name} {imp}"
      if info.isAxiom then
        unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
        closureAxioms := closureAxioms.push name
      let values : Array Expr := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map (·.rhs)
        | _ => #[]
      let structural : List Name := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map (·.ctor)
        | _ => []
      for dep in structural do
        unless seen.contains dep do stack := stack.push dep
      for expr in values.push info.type do
        for dep in expr.getUsedConstants do
          unless seen.contains dep do stack := stack.push dep
  liftIO <| IO.println s!"ROOT_CLOSURE_PASS ROOTS {ownedNames.size} CONSTANTS {seen.size} UNKNOWN_THROWS"
  unless allowed.all closureAxioms.contains do throwError "Expected standard axioms {closureAxioms}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} EXACT_CONTRACTS 1 EXPLICIT_PREMISES_REMAIN STD3 {allowed}"

end Poincare4D.ActualOriginalCapFingerJointData
