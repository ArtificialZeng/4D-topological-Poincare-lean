import H345MasterR4

-- Spot checks verifying dev/master_stmt.tsv and dev/producers.tsv in the master-frame environment.
#check @Poincare4D.H345.poincare_of_all_named_leaves_R4
#print axioms Poincare4D.H345.poincare_of_all_named_leaves_R4

-- From dev/master_stmt.tsv (rows 5-7, 4, 12-13 interfaces)
#check @Poincare4D.FiniteBranchingPlumbingTower.Stage
#check @Poincare4D.FiniteKinkMarkedAttachment.Space
#check @Poincare4D.FramingInvariant.baseCircleLoop
#check @Poincare4D.H345.R4.H4WhitneyFramingLeaf
#check @Poincare4D.H345.R2.CassonExtensionLeaf
#check @Poincare4D.R10F.Corrected.FramedTower
#check @Poincare4D.R11F.RelativePhaseRead

-- From dev/producers.tsv
#check @Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
#print axioms Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition
#check @Poincare4D.OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames
#print axioms Poincare4D.OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames
#check @Poincare4D.Section10H6.cancellationProductTarget_holds
#print axioms Poincare4D.Section10H6.cancellationProductTarget_holds
#check @Poincare4D.TopChainTerminal.ownProduct_of_blockCharts
#print axioms Poincare4D.TopChainTerminal.ownProduct_of_blockCharts
