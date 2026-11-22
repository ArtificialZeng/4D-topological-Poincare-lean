import ARCNeatMoveConsumer
import Mathlib.Topology.Subpath
open Set Function Filter Topology
open scoped unitInterval
#check Path.subpath
#check Path.range_subpath
#check Path.symm_apply
#check unitInterval.symm
#check unitInterval.continuous_symm
#check JoinedIn.map
#check IsPathConnected.joinedIn
#check Convex.isPathConnected
#check Convex.preimage
#check LinearMap.snd
#check PiLp.continuous_single
#check Metric.nhds_basis_closedBall
#check Continuous.subtype_mk
