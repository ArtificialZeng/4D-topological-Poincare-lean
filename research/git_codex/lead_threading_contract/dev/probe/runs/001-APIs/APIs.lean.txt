import OriginalRealizationTerminal
import TowerConsumer
import CandidateTargets
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
#check isClosedEmbedding_of_continuous_injective
#check Topology.IsEmbedding.comp
#check Topology.IsClosedEmbedding.comp
#check Topology.IsClosedEmbedding.isEmbedding
#check IsMIntegralCurveOn
#check Poincare4D.NativeComparisonTransport.nativeModel
#check Poincare4D.GlobalSelfPlumbing.normalRadius_pos
#print Poincare4D.GlobalSelfPlumbing.normalRadius
#check ContinuousMap.comp
#check Metric.isCompact_closedBall
#check Poincare4D.CoreCassonTarget.CandidateMarkedStandard
