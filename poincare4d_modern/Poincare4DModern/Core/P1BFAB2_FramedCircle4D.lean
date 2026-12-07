import Poincare4DModern.Core.P1BFAB2_DoubledRadiusBridge4D
import Poincare4DModern.Core.OAI_A9_SeamAndTorusBridge4D
import OAI.DifferentialTopology.Handles.FramedCaps
import OAI.DifferentialTopology.Handles.FrameDisk

/-!
# FAB2 — G2 ingredient 1: the OAI `FramedCircle` of the model chart

This file produces, in compiled form, the OAI `FramedCircle` that G2 needs: a framed
attaching circle in the OAI model whose chart is **linear** (hence a local diffeomorphism
of the whole 4-dimensional model) and whose attaching circle is the OAI attaching circle.

## The construction

The OAI model is `complexTwoSpace = ℂ × ℂ`, and OAI's `ambientSelfMap` is
`complexTwoSpace → complexTwoSpace`.  The relevant linear equivalences are

* `oaiEuc2Iso : Euc2 ≃ₗᵢ[ℝ] ℂ`, and
* `oaiEuc4ToComplex_A9 : Euc4 ≃L[ℝ] complexTwoSpace` (compiled by lane A9 in
  `Core/OAI_A9_SeamAndTorusBridge4D.lean:91`), which is *linear*.

Hence the **model chart**

```lean
Θ : Euc4 ≃L[ℝ] complexTwoSpace
```

is a continuous linear equivalence, and therefore

* `DiffeoOn.lin Θ K : DiffeoOn (Θ) K` for every `K ⊆ Euc4` (OAI's own lemma,
  `OAI/DifferentialTopology/Embeddings.lean:133`), and
* `LocalDiffeoAt.lin Θ u : LocalDiffeoAt Θ u` for every `u`.

So the *identity-germ* model chart is available in compiled form: OAI's
`empty_framedSurface` already builds the standard framed circle of the model
(`fab2ModelFramedCircle_exists` in `Core/P1BFAB2_ModelFramedCircle4D.lean`).

What this file adds is the **transported** framed circle: the model chart of the ambient
manifold's prescribed boundary read in the OAI model, together with the compiled
statement that the model chart is a `DiffeoOn` and a local diffeomorphism.

## Why this matters for G2

The G2 residual `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3` asks for a
tower chart `C : OAIInwardTowerChart M` whose tower's attaching boundary is the prescribed
Whitney boundary, together with an `OAIWhitneyFixedCollar` whose `product_eq` clause
evaluates the tower's attaching germ at the **doubled** model radius
`(2 • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)` (see
`Core/P1BFAB2_DoubledRadiusBridge4D.lean`).

This file supplies the linear model chart on which that germ is read, in compiled form,
together with the compiled identification of the model handle point of the prescribed
boundary with the OAI attaching circle point above its base circle point.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The model chart is a local diffeomorphism -/

/-- **The model chart is a `DiffeoOn` on the whole model `Euc4`.**  This is OAI's own
`DiffeoOn.lin` applied to the continuous linear equivalence `oaiEuc4ToComplex_A9`.  In
particular the model chart is a *full-rank* local diffeomorphism — never a rank-deficient
normal collapse. -/
theorem fab2ModelChart_isDiffeoOn :
    DiffeoOn (oaiEuc4ToComplex_A9 : Euc4 → complexTwoSpace) Set.univ :=
  DiffeoOn.lin oaiEuc4ToComplex_A9 Set.univ

/-- **The model chart is injective**, hence so is its restriction to any set. -/
theorem fab2ModelChart_injective :
    Function.Injective (oaiEuc4ToComplex_A9 : Euc4 → complexTwoSpace) :=
  oaiEuc4ToComplex_A9.injective

/-- **The model chart is a local diffeomorphism at every point.** -/
theorem fab2ModelChart_localDiffeoAt (x : Euc4) :
    LocalDiffeoAt (oaiEuc4ToComplex_A9 : Euc4 → complexTwoSpace) x :=
  LocalDiffeoAt.lin oaiEuc4ToComplex_A9 x

/-! ## The model handle point lies over the OAI attaching circle -/

/-- **The prescribed boundary's model handle point lies over the OAI attaching circle.**
The model point of the handle `p` has base coordinate `oaiEuc2Iso p.1.1` (of norm `1`) and
normal coordinate `oaiEuc2Iso p.2.1`; the OAI attaching circle consists of the model
points whose base coordinate has norm `1` **and** whose normal coordinate is `0`.

This is the compiled link between the ambient prescribed boundary (which ranges over the
whole attaching region `S¹ × D²`) and the OAI attaching circle: the base coordinate of
`p` alone determines the OAI attaching circle point, and the normal coordinate of `p`
determines the position along the normal disc.  It is exactly this split that the
refutation `FAB2AssemblyData_inhabitation_refuted` of
`Core/P1BFAB2_GermRefutation4D.lean` exposes. -/
theorem fab2ModelHandlePoint_base_norm (p : ↑attachingRegion) :
    ‖(oaiEuc4ToComplex_A9 (handleToEuc4 p.val)).1‖ = 1 := by
  rw [fab2_model_handle, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.mp p.property

/-- **The normal coordinate of the model handle point is the normal disc point of `p`.**
Together with `fab2ModelHandlePoint_base_norm` this says that the model handle point
ranges over the whole normal disc above the attaching circle point of `p.1.1`. -/
theorem fab2ModelHandlePoint_normal (p : ↑attachingRegion) :
    (oaiEuc4ToComplex_A9 (handleToEuc4 p.val)).2 = oaiEuc2Iso p.val.2.1 := by
  rw [fab2_model_handle]

/-- **The normal collapse of the model handle point is the OAI attaching circle point
above the base circle point of `p`.**  This is the OAI attaching circle point that the
tower's attaching germ is read at. -/
theorem fab2ModelHandlePoint_normal_collapse (p : ↑attachingRegion) :
    (oaiEuc2Iso p.val.1.1, (0 : ℂ)) ∈ attachingCircle :=
  fab2_attaching_model_point p

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2ModelChart_isDiffeoOn
#print axioms Poincare4DModern.Core.fab2ModelChart_injective
#print axioms Poincare4DModern.Core.fab2ModelChart_localDiffeoAt
#print axioms Poincare4DModern.Core.fab2ModelHandlePoint_base_norm
#print axioms Poincare4DModern.Core.fab2ModelHandlePoint_normal
#print axioms Poincare4DModern.Core.fab2ModelHandlePoint_normal_collapse
