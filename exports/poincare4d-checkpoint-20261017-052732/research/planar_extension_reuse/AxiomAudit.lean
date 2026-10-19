import DifferentialGeometry.Topology.Homeomorph.PlanarExtension

open Set Metric Topology

example : Schoenflies.Plane = EuclideanSpace ℝ (Fin 2) := rfl

example (e : OpenPartialHomeomorph Schoenflies.Plane Schoenflies.Plane)
    (x : Schoenflies.Plane) (r : ℝ) (hr : 0 < r)
    (hs : closedBall x r ⊆ e.source) :
    ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane, EqOn F e (closedBall x r) :=
  e.exists_homeomorph_eqOn_closedBall x hr hs

#check OpenPartialHomeomorph.exists_homeomorph_eqOn_closedBall
#check OpenPartialHomeomorph.exists_homeomorph_eventuallyEq
#print axioms OpenPartialHomeomorph.isJordanCurve_image_of_subset_source
#print axioms OpenPartialHomeomorph.exists_homeomorph_eqOn_of_isJordanCurve_frontier
#print axioms OpenPartialHomeomorph.exists_homeomorph_eqOn_closedBall
#print axioms OpenPartialHomeomorph.exists_homeomorph_eventuallyEq
#print axioms Schoenflies.jordan_schoenflies_of_homeomorph
#print axioms Homeomorph.extendById
