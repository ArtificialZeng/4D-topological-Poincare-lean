# Genuine index-three attaching-neighborhood compression

Write scope: this directory only. No Git or edits to frozen old sources or the
parallel geometry directory. Direct consumer: original-germ spatial transport
before actual p3 model-family extension and source restoration.

The geometry interface is fixed with its separate author:

```lean
namespace LashofThreeHandleGeometry
abbrev Side := EuclideanSpace ℝ (Fin 3)
abbrev Free := EuclideanSpace ℝ (Fin 1)
abbrev Space := Side × Free
-- expanded: ‖side‖ < 2 ∧ ‖free‖ < 2
-- core: ‖side‖ ≤ 1 ∧ ‖free‖ ≤ 1
-- attaching: ‖side‖ = 1 ∧ ‖free‖ ≤ 1
-- collar: 1/2 < ‖side‖ ∧ x ∈ expanded
end LashofThreeHandleGeometry
```

In `LashofThreeHandleCompression`, prove the exact physical statement:

```lean
open LashofThreeHandleGeometry
theorem exists_collar_compression
    (V : TopologicalSpace.Opens Space) (hV : attaching ⊆ V) :
    ∃ e : Space ≃ₜ Space,
      e '' core = core ∧
      (∀ x ∈ attaching, e x = x) ∧
      MapsTo e (expanded : Set Space) expanded ∧
      MapsTo e (collar : Set Space) V
```

No supplied e, inverse, compression certificate, collar size, model extension,
or desired output may be an input. In particular V is any actual open
neighborhood of the whole S²×closedD¹ attaching set. The core is preserved
setwise, the attaching set pointwise, expanded by image containment, and the
entire open collar is carried into V. No onto-collar or onto-expanded claim is
needed. Free is exactly EuclideanSpace ℝ (Fin 1), not a separately identified
real-line substitute or p2 Plane object.

Construct the actual joint radial family
`(2/(1+c) • radialStretch (1/2) c side, radialStretch 1 c free)`.
Its c=0 degeneration sends the compact CLOSED collar (side norm 1/2..2,
free norm ≤2, including every rim) into attaching. The tube lemma produces
one positive c≤1 for all those points. Only that positive parameter supplies
the global homeomorphism. Norm identities give both directions of core
membership; actual vector scalar equality gives pointwise attaching fixation.

Nonvacuity: geometry's actual attaching_nonempty point and V=collar with
attaching_subset_collar are literal admissible input data. Include the resulting
compression witness on this real nonempty collar, not merely V=wholeSpace.

Source: Lashof, Aarhus 1970, printed pp.312–317, the attaching-neighborhood
source-coordinate reduction. The exact constructive template is the existing
182-line TwoHandleCollarCompression.lean (SHA256
2275974fc171613cacf83618b01f7ac13bbb61f226f9211564a28874ba26c837),
whose complete norm/tube proof is adapted to the actual Side3/Free1 types.
Its proof mechanism was already independently checked, but its object is not a
p3 prerequisite. Reference radialStretch/Homeomorph remains generic and reused.

Use one flat LashofHandleContract identity, official Lean4.35, whole-source
fresh compile from an empty own prefix without target fallback, native census
of every owned/private/generated declaration with only standard three axioms,
and safety checks. Freeze exact source/object/loader hashes and the geometry
author/peer status actually available. Do not claim a p2 object is a p3 object,
rebuild old proof closures or upgrade pending prerequisite acceptance.
This spatial producer alone is not full p3 lifting, Lashof B, S2 or Poincaré.
