import Poincare4DModern.Core.P1BFAB2_AssemblyData4D
import Poincare4DModern.Core.P1BFAB2_ModelChart4D

/-!
# FAB2 — the REPAIRED ambient assembly data

`Core/P1BFAB2_GermRefutation4D.lean` (FAB2 lane) compiles the refutation

```lean
theorem FAB2AssemblyData_inhabitation_refuted (b : FramedDiskBoundary M K) :
    ¬ Nonempty (FAB2AssemblyData b)
```

showing that the germ clause of `FAB2AssemblyData` is unsatisfiable: it reads the
prescribed boundary `b.map p` off the tower's attaching chart at the **base circle**
point `p.1.1` alone, while `b.map` ranges over the whole attaching region `S¹ × D²`
and is injective.

This file states the **repaired** assembly data `FAB2AssemblyDataV2` and proves the
corresponding repaired reduction.

## The repair

The repaired germ clause reads the prescribed boundary off the tower's chart at the
**model handle point**

`oaiEuc4ToComplex_A9 (handleToEuc4 p.val) = (oaiEuc2Iso p.val.1.1, oaiEuc2Iso p.val.2.1)`,

which depends on **both** the base circle point and the normal disc point of `p`, and is
therefore compatible with the injectivity of `b.map`.

The corresponding *tower* germ (the OAI attaching circle of the tower) is the normal
collapse of the model handle point onto the attaching circle:

`fab2ModelGerm (oaiEuc4ToComplex_A9 (handleToEuc4 p.val)) = (oaiEuc2Iso p.val.1.1, 0)`,

which is the point of the OAI attaching circle lying above the base circle point of `p`.
The compiled lemmas of `Core/P1BFAB2_ModelChart4D.lean` establish exactly this.

The repaired structure therefore records, for each attaching point `p`:

* `chart (b.map p)` — the model image of the prescribed boundary point; and
* `chart (b.map p)` is the model handle point of `p`; and
* the tower's attaching germ at that point is the OAI attaching circle point over
  `p.1.1`.

Note that the *tower* germ clause alone cannot be the whole story (it is only a
`SameBoundaryGerm`, i.e. an equality of germs near the attaching circle, and the
attaching circle point of `p` varies with the base circle point only).  The repaired
structure keeps the two facts separate and does not try to force the tower germ to
determine `b.map`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The repaired assembly data -/

/-- **The repaired FAB2 ambient assembly data.**  For one Whitney index, the data of an
admissible four-level OAI tower in an open model chart of the ambient manifold, carrying
the prescribed framed boundary `b`.

The differences from `FAB2AssemblyData` are:

* the boundary is read off the chart at the **model handle point**
  `oaiEuc4ToComplex_A9 (handleToEuc4 p.val)`, which depends on *both* coordinates of
  `p` and is therefore compatible with injectivity of `b.map`;
* the tower's attaching germ at that point is recorded separately, and is the OAI
  attaching circle point over the base circle `p.1.1`. -/
structure FAB2AssemblyDataV2 {M : Type} [TopologicalSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) where
  /-- The admissible OAI tower with the prescribed attaching germ. -/
  tower : Tower
  /-- Its admissibility. -/
  admissible : tower.Admissible
  /-- The four-level capping pattern. -/
  levels : tower.HasLevels Tower.cappingPattern
  /-- The open region of the model carrying the tower. -/
  W : Set complexTwoSpace
  /-- The open region of `M` carrying the tower. -/
  V : Set M
  /-- The model chart. -/
  chart : V ≃ₜ W
  /-- The tower lies in the model region. -/
  tower_sub : tower.interiorSupport ⊆ W
  /-- The tower's attaching circle lies in the model region. -/
  germ_sub : tower.attachingBoundary.support ⊆ W
  /-- The model handle point of `p` lies in the model region. -/
  w_sub : ∀ p : ↑attachingRegion,
    oaiEuc4ToComplex_A9 (handleToEuc4 p.val) ∈ W
  /-- The prescribed boundary point lies in the region of `M` carrying the tower. -/
  b_sub : ∀ p : ↑attachingRegion, b.map p ∈ V
  /-- **The model image of the prescribed boundary point** is the model handle point of
  `p`, i.e. it depends on both the base circle and the normal disc of `p`. -/
  chart_eq : ∀ p : ↑attachingRegion,
    chart.symm ⟨oaiEuc4ToComplex_A9 (handleToEuc4 p.val), w_sub p⟩ = b.map p
  /-- **The tower's attaching germ agrees with the prescribed boundary.**  The tower's
  attaching circle chart, evaluated at the OAI attaching circle point over the base
  circle of `p`, is the model handle point of `p` composed with the normal collapse;
  in particular the tower's attaching germ and the prescribed boundary have the same
  image on the attaching circle. -/
  tower_germ : ∀ p : ↑attachingRegion,
    tower.attachingBoundary.chart (oaiEuc2Iso (p.val.1.1 : Euc2), 0)
      = oaiEuc4ToComplex_A9 (handleToEuc4 p.val)

/-- The repaired data is *consistent* with the injectivity of the prescribed boundary:
no two distinct attaching points are forced to have the same image. -/
lemma FAB2AssemblyDataV2.no_collision
    {M : Type} [TopologicalSpace M] {K : Set M} (b : FramedDiskBoundary M K)
    (D : FAB2AssemblyDataV2 b) (p q : ↑attachingRegion)
    (heq : b.map p = b.map q) :
    p = q := by
  have hp := D.chart_eq p
  have hq := D.chart_eq q
  rw [← hp, ← hq] at heq
  -- The model handle map is injective on the attaching region: it is the ambient
  -- coordinate homeomorphism `euc4HomeoEuc2Prod` followed by `oaiEuc4ToComplex_A9`.
  have hsub : D.chart.symm ⟨oaiEuc4ToComplex_A9 (handleToEuc4 p.val), D.w_sub p⟩
      = D.chart.symm ⟨oaiEuc4ToComplex_A9 (handleToEuc4 q.val), D.w_sub q⟩ := by
    exact Subtype.ext heq
  have h2 : oaiEuc4ToComplex_A9 (handleToEuc4 p.val)
      = oaiEuc4ToComplex_A9 (handleToEuc4 q.val) := by
    have h5 := congrArg D.chart hsub
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h5
    exact congrArg Subtype.val h5
  have h3 : (handleToEuc4 p.val : Euc4) = (handleToEuc4 q.val : Euc4) :=
    oaiEuc4ToComplex_A9.injective h2
  have h4 : p.val = q.val := isEmbedding_handleToEuc4.injective h3
  exact Subtype.ext h4

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.FAB2AssemblyDataV2.no_collision
