import Section10SkeletonTargetR3
import RequestBridge
import CompactBlockStageCore
import ProperExhaustionProduct
open Poincare4D Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3 Poincare4D.CompactTriadInterface
open Poincare4D.ProperCobordism TopologicalSpace
open scoped Manifold
#check @Handle
#print Handle
#check @DifferentialGeometry.Topology.Disk
#print DifferentialGeometry.Topology.Disk
#check @Foot
#check @sphereDisk
#print sphereDisk
#check @sphereFoot
#print sphereFoot
#check @zeroDisk
#print Poincare4D.CompactTriadInterface.Sphere2
#check @Poincare4D.Section10RequestBridge.PassNormalization.toLegacy
#check @Poincare4D.Section10RequestBridge.RequestFamily.toLegacy
#check @WhitneyActionR3
#check @Poincare4D.CompactBlockStage.CompactBlockCharts
#check @IccLeftChart
#check @IccRightChart
#check @Topology.IsEmbedding.toHomeomorph
#check @LocallyFinite.finite_nonempty_inter_compact
#check @ChartedSpace.locallyCompactSpace
example {P : Type} [TopologicalSpace P] [T2Space P] (U : Opens P) : T2Space (W U) := inferInstance
#check @TriadProduct
#check @Poincare4D.Sphere4
#check @Poincare4D.Euclidean4
example : ChartedSpace Poincare4D.Euclidean4 Poincare4D.Sphere4 := inferInstance
example : CompactSpace Poincare4D.Sphere4 := inferInstance
#print Poincare4D.CompactBlockStage.stageUnion
