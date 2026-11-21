import H2FB3AfterR3
open Set Function Metric
open Poincare4D.CompactTriadInterface
#synth PathConnectedSpace unitInterval
#check Convex.isPathConnected
#check isPathConnected_iff_pathConnectedSpace
#check isConnected_iff_connectedSpace
#check IsClopen.eq_empty_or_univ
#check IsClopen.preimage
#check Joined.map
#check Joined.trans
#check Joined.refl
#check joined_of_pathConnected
#check (Topology.IsClosedEmbedding.isClosed_range)
#check EuclideanSpace.single
#check PiLp.norm_single
#check EuclideanSpace.isEmpty
#check zeroDisk
#check IsPreconnected.inter_of_isClopen
