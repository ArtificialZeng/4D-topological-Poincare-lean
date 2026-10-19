import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Compilation and transitive-axiom probe only. No new dumbbell consumer. -/
noncomputable section
namespace InvarianceDomainReuseProbe
open Set Metric DifferentialGeometry.Topology
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev I3 := modelWithCornersSelf ℝ E3

theorem actualBrouwerInstance : BrouwerFixedPoint E3 := inferInstance
theorem actualDomainInstance : HasInvarianceOfDomain E3 := inferInstance

example : ChartedSpace E3 S3 := inferInstance
example : BoundarylessManifold I3 S3 := inferInstance
example (y : S3) : I3.IsInteriorPoint y :=
  BoundarylessManifold.isInteriorPoint

example {X : Type*} [TopologicalSpace X] {f g : X → S3}
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g) {x : X}
    (hx : f x ∈ interior (Set.range f)) :
    g x ∈ interior (Set.range g) :=
  mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
    I3 hf hg hx BoundarylessManifold.isInteriorPoint

#print axioms actualBrouwerInstance
#print axioms actualDomainInstance
#print axioms DifferentialGeometry.Topology.FixedPoint.not_exists_retraction_closedBall_sphere
#print axioms DifferentialGeometry.Topology.FixedPoint.exists_retraction_closedBall_sphere_of_continuous_of_no_fixedPoint
#print axioms DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous
#print axioms DifferentialGeometry.Topology.invariance_of_domain_interior
#print axioms DifferentialGeometry.Topology.invariance_of_domain_open_map
#print axioms DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective
#print axioms DifferentialGeometry.Topology.mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
#print axioms DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
#print axioms DifferentialGeometry.Topology.isOpenMap_of_continuous_injective

#check @DifferentialGeometry.Topology.mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
#check @DifferentialGeometry.Topology.isOpenMap_of_continuous_injective
#synth BrouwerFixedPoint E3
#synth HasInvarianceOfDomain E3
#synth ChartedSpace E3 S3
#synth BoundarylessManifold I3 S3
end InvarianceDomainReuseProbe
