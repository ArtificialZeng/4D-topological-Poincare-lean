import PositiveConeGauge
open Set Filter Topology
open scoped NNReal
#check NNReal.norm_eq
#check NNReal.isClosedEmbedding_coe
#check IsCompact.exists_isMinOn
#check IsCompact.exists_isMaxOn
#check IsCompact.bddAbove_image
#check squeeze_zero
#check squeeze_zero'
#check tendsto_zero_iff_norm_tendsto_zero

#check Filter.Tendsto.prodMk_nhds
#check ContinuousOn.mono
#check Metric.continuousAt_iff
#check isCompact_closedBall
#check IsCompact.isBounded
#check NNReal.continuous_coe
#check continuous_subtype_val
#check NNReal.continuous_coe
#check continuous_norm
#check Real.continuous_sqrt
#check Prod.norm_def
#check Prod.dist_eq
#check NNReal.norm_coe
#check NNReal.continuous_coe_iff
#check NNReal.tendsto_coe
#synth ProperSpace (Poincare4D.PositiveConeGauge.Cone 3)
#synth Norm ℝ≥0
#check ContinuousAt.congr_of_eventuallyEq
#check ContinuousAt.congr
#check IsOpen.mem_nhds
