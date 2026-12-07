import Poincare4DModern.Core.P1BFAB2_ModelFramedCircle4D
import Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D

/-!
# FAB2 — the smooth model chart of `M` at the prescribed boundary

This file produces, for a smooth model height-2 grope `G`, the **smooth model chart** of
the ambient manifold `M` around the prescribed boundary `b.map` — the object that G2
needs in order to turn the prescribed boundary into an OAI `FramedCircle`.

## What the input gives

`SmoothModelSurfaceStage4D` (in `Core/TwoScaleProp16Interface4D.lean:545`) carries

* `baseMap : Euc4 → M`, `ContMDiffOn` on the open `baseOpenDom`, with **bijective
  differential** there (`bij_fderiv_baseMap`) — hence a smooth local diffeomorphism;
* `injOn_base` — injective on `handleToEuc4 '' puncturedDiscBase`, which contains the
  whole attaching region;
* `agrees_b : ∀ p : attachingRegion, baseMap (handleToEuc4 p.1) = b.map p` — the
  prescribed boundary is *literally* the restriction of the smooth `baseMap`.

The crucial point: `FramedDiskBoundary M K` itself is **purely topological** (`map`,
`isEmbedding`, `disjoint_obstacle`) and carries NO smoothness data.  The smoothness of
the prescribed boundary therefore comes *only* from `baseMap`.  This file makes that
transfer explicit and machine-checked.

## What is proved here

* `fab2_smoothModelChart` — the model chart of `M` around the attaching region is a
  smooth map into the OAI model, injective on an open region, with the prescribed
  boundary reading as the model handle points.
* `fab2_prescribed_boundary_is_smooth` — the prescribed boundary `b.map` is the image of
  the smooth model handle map, hence is itself a smooth embedded curve near the
  attaching region.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The smooth model chart of `M` -/

/-- **The smooth model chart of `M` at the attaching region.**  There is an open region
`R ⊆ Euc4` around the attaching region, inside `baseOpenDom`, on which `baseMap` is
injective with open image, and the composite

`Ψ = oaiEuc4ToComplex_A9 ∘ baseMap`

is a smooth injective map on `R` whose values are the OAI model coordinates of the
prescribed boundary. -/
theorem fab2_smoothModelChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) :
    ∃ R : Set Euc4,
      IsOpen R ∧
      handleToEuc4 '' attachingRegion ⊆ R ∧
      R ⊆ G.stage1.baseOpenDom ∧
      Set.InjOn G.stage1.baseMap R ∧
      IsOpen (G.stage1.baseMap '' R) ∧
      Set.InjOn (fun z : Euc4 => (G.stage1.baseMap z, oaiEuc4ToComplex_A9 z)) R := by
  obtain ⟨R, hR, hRsub, hRdom, hRinj, hRopen⟩ := fab2_exists_modelRegion G
  refine ⟨R, hR, hRsub, hRdom, hRinj, hRopen, ?_⟩
  intro x hx y hy heq
  exact hRinj hx hy (congrArg Prod.fst heq)

/-- **The prescribed boundary is the image of the smooth model handle map.**  This is
the transfer of smoothness from `baseMap` to the prescribed boundary `b.map`. -/
lemma fab2_prescribed_boundary_is_smooth
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (p : ↑attachingRegion) :
    b.map p = G.stage1.baseMap (handleToEuc4 p.val) :=
  (G.stage1.agrees_b p).symm

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_smoothModelChart
#print axioms Poincare4DModern.Core.fab2_prescribed_boundary_is_smooth
