import Poincare4D
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeExtensionProperty,`Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.AmbientHomeomorphRestriction,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.FiniteCellSelection,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AmbientCellSelection,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RelativeFaceOrder,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandlePair,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandleLink,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.BarycentricCoordinates,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DualCellCoordinates,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexTwoFactors,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ConeSplitGeometry,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DualCellRecombination,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DualCellProjection,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualDualProduct,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DualProductInverses,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualProductHomeomorph,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.PositiveCenterGeometry,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OtherCoordinateMaximum,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RadialCoordinates,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualProductTrace,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AllIndexFactors,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AllIndexDerivedPair,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UnboundedFactorMap,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UnboundedFactorInjective,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UnboundedFactorSurjective,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualOpenProduct,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OpenProductHomeomorph,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.FactorRoundParametrizations,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ZeroFactorParametrizations,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AllFactorParametrizations,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.EuclideanProductChart,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ExpandedCarrierSeparation,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualOpenChart,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RadialTubeCompression,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompactProductTubes,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompressedProtectedChart,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RectangularHandleGeometry,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.PhysicalCoordinateSplit,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ProtectedFaceComparison,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.PhysicalProtectedChart,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.EmbeddingCoordinates,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.LocalHandleContract,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UniformRawEntry,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ZeroHandleAdapter,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OneHandleAdapter,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TwoHandleAdapter,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ThreeHandleAdapter,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TopHandleAdapter,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AllLocalHandles,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UniformSourceReparametrization,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ClosedExtensionFamily,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UniformHandleAddition,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualUniformHandleStep,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ProtectedHandleNeighborhood,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ProtectedUniformHandleStep,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.LocalDeformationComposition,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UniformHandleLocalOperator,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.FiniteCompactDeformation,`Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.CompactIsotopyImage,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract,`Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.SourceReparametrization,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.FiniteSourceChange,`Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.OpenSubsetIdentityExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.LocalAmbientExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.LocalAmbientExtensionInOpen,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.ParameterFibers,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.UniformLocalTimeExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.TimeClamp,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.FiniteParameterPasting,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.TimeCoverAssembly,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.NormalizedProductExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.RecenteredLocalAmbientExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.OneParameterAmbientExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.ParametricNormalization,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeProductExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeParameters,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeExtension,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubicalExtensionInput,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.TheoremCAdapter,`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.TheoremC]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
  let endpoint := `LashofCubeExtension.theoremCOpenEuclidean
  let some ci := env.find? endpoint | throwError "Endpoint absent"
  unless ci.levelParams.isEmpty do throwError "Unexpected endpoint universes"
  unless ci.type == mkConst `LashofHandleContract.TheoremCOpenEuclideanInput do
    throwError "Endpoint does not have the exact closed contract type: {ci.type}"
  unless ci.type.hasFVar == false do throwError "Open endpoint type"
  match ci with
  | .thmInfo _ => pure ()
  | _ => throwError "Endpoint is not a proved theorem"
  liftIO <| IO.println "ENDPOINT\tCLOSED_EXACT_THEOREM_C_CONTRACT_NO_BINDERS"
  liftIO <| IO.println ("ENDPOINT_META\t" ++ (Json.mkObj [
    ("name",toJson endpoint.toString),("level_params",toJson (ci.levelParams.map Name.toString)),
    ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true)))]).compress)
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m == `Poincare4D then throwError "Unexpected umbrella declaration {n}"
      if targets.contains m then
        let ib := Lean.Compiler.getImplementedBy? env n
        let ownAxiom := match ci with | .axiomInfo _ => true | _ => false
        if ownAxiom || ci.isUnsafe || ci.isPartial || ib.isSome then
          throwError "Unsafe new declaration {n}"
        let axioms ← collectAxioms n
        unless axioms.all (allowed.contains ·) do
          throwError "Nonstandard axiom in {n}: {axioms}"
        liftIO <| IO.println ("DECL\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
          ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
          ("own_axiom",toJson ownAxiom),("implemented_by",toJson (ib.map Name.toString)),
          ("axioms",toJson (axioms.toList.map Name.toString))]).compress)

set_option pp.universes true in
#print LashofCubeExtension.theoremCOpenEuclidean
set_option pp.universes true in
#print LashofHandleContract.TheoremCOpenEuclideanInput
