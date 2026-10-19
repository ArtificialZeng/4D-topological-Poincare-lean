import Poincare4D.Freedman.Smoothing.Microbundle.HornSpatialDeformation
#check @PunctureSmoothing.Microbundle.HornSpatial.horn
#check @PunctureSmoothing.Microbundle.HornSpatial.Simplex
example {m : ℕ} (i : Fin (m+2)) : Set (StdSimplex ℝ (Fin (m+2))) :=
  PunctureSmoothing.Microbundle.HornSpatial.horn i
example : CompactSpace (StdSimplex ℝ (Fin 3)) := inferInstance
example : T2Space (StdSimplex ℝ (Fin 3)) := inferInstance
