import Poincare4DModern.Core.TwoScaleProp16Interface4D

/-! The old meridian producer's exterior-sphere parameter cannot also be
a geometric dual of any of the disc cores. This is a local typing
obstruction, not a counterexample to the old Pillar 1A conclusion. -/

set_option autoImplicit false
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem exteriorSphere_disjoint_disc_core
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G : CInfFramedSphere M OG.obstacleWExt) (i : ι) :
    Disjoint (Set.range G.core) (Set.range (OG.disc' i).core) := by
  refine G.disjoint_K.mono G.range_core_subset ?_
  exact (Set.subset_iUnion (fun j => Set.range (OG.disc' j).core) i).trans
    (Set.subset_union_right.trans Set.subset_union_left)

#print axioms exteriorSphere_disjoint_disc_core
end Poincare4DModern.Core
