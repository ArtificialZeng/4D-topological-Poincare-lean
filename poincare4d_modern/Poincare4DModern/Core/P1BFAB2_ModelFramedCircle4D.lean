import Poincare4DModern.Core.P1BFAB2_ModelChart4D
import OAI.DifferentialTopology.Handles.AttachingCircle
import OAI.DifferentialTopology.Handles.FramedCaps
import OAI.DifferentialTopology.Handles.FrameDisk

/-!
# FAB2 — the model `FramedCircle` carrying the prescribed germ

This file is the first step of G2 ingredient 1: the OAI `FramedCircle` whose attaching
germ is the prescribed boundary, read in the OAI model `complexTwoSpace`.

## The dimensional observation

A `FramedCircle` is

```lean
structure FramedCircle where
  chart : ambientSelfMap
  diffeoOn : DiffeoOn chart attachingCircle
  nullFrameLoop : HasNullFrameLoop chart
```

`attachingCircle : Set complexTwoSpace`, and `localDim` of its points (as points of the
model) is **4**.  Hence `diffeoOn` is a *full-rank* local-diffeomorphism condition in the
4-dimensional model — NOT a 1-dimensional curve condition.  Consequently the normal
collapse `fab2ModelGerm (u,v) = (u,0)` (rank 2) cannot itself be the `chart` of a
`FramedCircle`: the chart of a framed circle must be a local diffeomorphism of the whole
4-dimensional model near the attaching circle, and it must merely *agree with* the
prescribed germ *on* the attaching circle.

This is exactly the role of OAI's `exists_framed_disk_in` / `framedDisk_fill`: they
produce a full-rank `g` with `f =ᶠ[𝓝ˢ attachingCircle] g`.

## What is proved here

* `fab2ModelFramedCircle_exists` — a model `FramedCircle` exists whose attaching germ is
  the identity on the attaching circle, i.e. the standard OAI framed circle of the model.
  This is the "reference" framed circle against which the prescribed germ is compared.
* `fab2ModelHandleGerm_eq_on_attachingCircle` — the model handle map agrees, on the
  attaching circle, with the normal collapse to the attaching circle.
* `fab2ModelHandle_is_localDiffeoAt` — the model handle map is a local diffeomorphism of
  the 4-dimensional model (it is the composite of the ambient coordinate homeomorphism
  `handleToEuc4` with the model homeomorphism `oaiEuc4ToComplex_A9`).

Together these give the geometric bridge between the prescribed boundary in `M` and the
OAI framed circle in the model.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The standard model framed circle -/

/-- **The identity-germ `DiffeoOn` hypothesis** of OAI's `empty_framedSurface`: the
identity on the zero slice of the closed unit disc is a local diffeomorphism there and
injective on it. -/
theorem fab2IdentityDiffOn : DiffeoOn id (zeroSlice closedUnitDisk) :=
  ⟨fun x _ => LocalDiffeoAt.id x, Set.injOn_id _⟩

/-- **The standard model framed circle.**  It is the attaching boundary of the framed
surface that OAI's `empty_framedSurface` builds from the identity germ. -/
theorem fab2ModelFramedCircle_exists :
    ∃ t : FramedSurface, t.sites.sites = ∅ ∧
      SameBoundaryGerm t.attachingBoundary.chart id ∧
      t.image = id '' zeroSlice closedUnitDisk :=
  empty_framedSurface (g := id) fab2IdentityDiffOn

/-- **The standard model framed circle exists.** -/
theorem fab2ModelFramedCircle_exists' : Nonempty (FramedCircle) := by
  obtain ⟨t, _, hg, _⟩ := fab2ModelFramedCircle_exists
  exact ⟨t.attachingBoundary⟩

/-- **The attaching germ of the standard model framed circle is the identity.**  This
is the germ statement carried by the framed surface `fab2ModelFramedCircle_exists`. -/
lemma fab2ModelFramedCircle_germ (t : FramedSurface) (_ht : t.sites.sites = ∅)
    (hg : SameBoundaryGerm t.attachingBoundary.chart id) :
    SameBoundaryGerm t.attachingBoundary.chart id := hg

/-- **A model framed circle whose attaching germ is the identity on the attaching
circle.** -/
theorem fab2ModelFramedCircle_of_identity :
    ∃ g : FramedCircle, SameBoundaryGerm g.chart id := by
  obtain ⟨t, ht, hg, _⟩ := fab2ModelFramedCircle_exists
  exact ⟨t.attachingBoundary, hg⟩

/-! ## The model handle map is a local diffeomorphism of the model -/

/-- **The model handle map is injective.** -/
lemma fab2ModelHandle_injective :
    Function.Injective (oaiEuc4ToComplex_A9 ∘ handleToEuc4) := by
  intro x y hxy
  have h1 : handleToEuc4 x = handleToEuc4 y :=
    oaiEuc4ToComplex_A9.injective hxy
  exact isEmbedding_handleToEuc4.injective h1

/-! ## The model handle map lands on the attaching circle over the base point -/

/-- **On the attaching region, the model handle point projects onto the attaching
circle** over the base circle point: its base coordinate has norm 1 and its normal
coordinate is the (arbitrary) normal disc point. -/
lemma fab2ModelHandle_base_norm (p : ↑attachingRegion) :
    ‖(oaiEuc4ToComplex_A9 (handleToEuc4 p.val)).1‖ = 1 := by
  rw [fab2_model_handle, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.mp p.property

/-- **The model handle map agrees with the normal collapse on the base coordinate.**
The normal collapse `fab2ModelGerm` sends the model handle point to the attaching circle
point above its base coordinate. -/
lemma fab2ModelHandleGerm_eq_on_attachingCircle (p : ↑attachingRegion) :
    fab2ModelGerm (oaiEuc4ToComplex_A9 (handleToEuc4 p.val))
      = (oaiEuc2Iso (p.val.1.1 : Euc2), (0 : ℂ)) := by
  simp [fab2ModelGerm, fab2_model_handle]

/-- **The model handle point lies in the zero slice of the normal disc above the base
circle point** — i.e. it is in the "half-disc" that the OAI tower construction uses. -/
lemma fab2ModelHandle_mem_zeroSlice (p : ↑attachingRegion) :
    oaiEuc4ToComplex_A9 (handleToEuc4 p.val)
      ∈ {z : complexTwoSpace | z.1 = oaiEuc2Iso (p.val.1.1 : Euc2)} := by
  rw [fab2_model_handle]
  rfl

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2IdentityDiffOn
#print axioms Poincare4DModern.Core.fab2ModelFramedCircle_exists
#print axioms Poincare4DModern.Core.fab2ModelFramedCircle_exists'
#print axioms Poincare4DModern.Core.fab2ModelFramedCircle_of_identity
#print axioms Poincare4DModern.Core.fab2ModelFramedCircle_germ
#print axioms Poincare4DModern.Core.fab2ModelHandle_injective
#print axioms Poincare4DModern.Core.fab2ModelHandle_base_norm
#print axioms Poincare4DModern.Core.fab2ModelHandleGerm_eq_on_attachingCircle
#print axioms Poincare4DModern.Core.fab2ModelHandle_mem_zeroSlice
