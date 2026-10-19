import Poincare4D.Freedman.Smoothing.Microbundle.HornSpatialDeformation
open Set Topology Finset Convexity
#print Convexity.StdSimplex
#synth TopologicalSpace (Convexity.StdSimplex ℝ (Fin 3))
#synth CompactSpace (Convexity.StdSimplex ℝ (Fin 3))
#synth T2Space (Convexity.StdSimplex ℝ (Fin 3))
#check @Convexity.StdSimplex.continuous_weights_apply
#check @Convexity.StdSimplex.instTopologicalSpace
#check @Convexity.StdSimplex.topologicalSpace
