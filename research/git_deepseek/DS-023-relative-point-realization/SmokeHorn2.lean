import Poincare4D.Freedman.Smoothing.Microbundle.HornSpatialDeformation
open Set Topology Finset Convexity
#check @Convexity.StdSimplex
#check @stdSimplex
#check PunctureSmoothing.Microbundle.HornSpatial.Simplex 3
#print PunctureSmoothing.Microbundle.HornSpatial.Simplex
example {m : ℕ} (i : Fin (m+2)) : Set (PunctureSmoothing.Microbundle.HornSpatial.Simplex (m+1)) :=
  PunctureSmoothing.Microbundle.HornSpatial.horn i
example : CompactSpace (PunctureSmoothing.Microbundle.HornSpatial.Simplex 2) := inferInstance
example : T2Space (PunctureSmoothing.Microbundle.HornSpatial.Simplex 2) := inferInstance
example : Nonempty (PunctureSmoothing.Microbundle.HornSpatial.Simplex 2) := inferInstance
