import DGPI5CollarAssembly
import DGPI5Witness

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I5X
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev K := modelI5CollaredGenerators

private theorem model_fill_interior (i : Fin 1) :
    MapsTo (K.collar i).seed (closedBall 0 1) (univ ∩ interiorStratum witnessU) := by
  intro z hz
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with he | he
  · have hs : z ∈ sphere (0 : Disk 2) 1 := mem_sphere_zero_iff_norm.mpr he
    rw [K.boundary i hs]
    exact ⟨mem_univ _,(K.generator i).in_interior ⟨z,hs,rfl⟩⟩
  · exact (K.collar i).moving (mem_ball_zero_iff.mpr he)

/-- Actual positive input to the separate I5 boundary and filling assembly. -/
def modelI5BoundaryPacket : I5GeneratorBoundaryPacket boundaryWitnessNeat univ 1 where
  generator := K.generator
  generates := K.generates
  radius := fun i => (K.collar i).r
  positive := fun i => (K.collar i).r_pos
  below_one := fun i => (K.collar i).r_lt_one
  germ := fun i => (K.collar i).seed
  germ_smooth := fun i => (K.collar i).collar_smooth
  germ_outside := K.extend_smooth
  germ_inj := fun i => (K.collar i).collar_inj
  germ_rank := fun i => (K.collar i).collar_rank
  germ_regular := fun i => (K.collar i).collar_regular
  germ_radial := K.radial
  germ_map := fun i z hz => model_fill_interior i hz.1
  germ_boundary := K.boundary
  disjoint := K.disjoint
  fill := fun i => (K.collar i).seed
  fill_cont := fun i => (K.collar i).continuous
  fill_map := model_fill_interior
  fill_boundary := K.boundary

theorem modelI5BoundaryPacket_assembles : Nonempty (I5CollaredGenerators boundaryWitnessNeat univ 1) :=
  collaredGenerators_of_boundaryPacket modelI5BoundaryPacket

end Poincare4D.H1.Handle.DGP
