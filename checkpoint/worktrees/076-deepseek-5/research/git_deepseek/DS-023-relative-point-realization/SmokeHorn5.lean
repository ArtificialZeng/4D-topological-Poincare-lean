import Poincare4D.Freedman.Smoothing.Microbundle.HornSpatialDeformation
open Set Topology Finset Convexity
#check @Convexity.StdSimplex.isEmbedding_toFun_comp_weights
#check @Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights
#check @Topology.IsEmbedding.t2Space
#check @Topology.IsEmbedding.t2Space_iff
#check @Topology.IsEmbedding.t2Space_iff_of_injective
example : T2Space (Convexity.StdSimplex ℝ (Fin 3)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).t2Space
