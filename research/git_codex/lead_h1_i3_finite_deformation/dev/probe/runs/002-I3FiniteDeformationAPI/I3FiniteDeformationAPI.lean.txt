import H1HandleTargetR2

open Set Topology TopologicalSpace
open scoped ContinuousMap
open Poincare4D

#print ProperEndExhaustion.StepControl
#check @ContinuousMap.HomotopyRel.eq_fst
#check @ContinuousMap.HomotopyWith.continuous
#check @ContinuousMap.HomotopyWith.apply_zero
#check @ContinuousMap.HomotopyWith.apply_one
#check @Continuous.prodMk
#check @isCompact_iUnion
#check @isCompact_range
#check @CompactExhaustion.exists_superset_of_isCompact
