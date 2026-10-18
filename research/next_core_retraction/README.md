# Actual next-core strong deformation retract

`Poincare4D.NextCoreRetraction` proves that the actual two-core adjunction
`d.Next` strongly deforms onto the actual embedded child copy. The public
`strongDeformationRetractChild d` is packaged using the reference
`StrongDeformationRetract (range (childInclusion d))` API.

The retraction is the identity on the child copy. On the old core it uses the
explicit retraction onto its marked circle from `KinkCoreCircle`, changes to
the actual child boundary parameter, and enters the child through its actual
boundary. The circle retraction is an exact left inverse, so the two formulas
agree on the actual attaching relation. They descend through the actual
adjunction quotient to an actual continuous retraction.

The homotopy is constant on the whole child. On the old core it follows the
actual circle strong retraction, viewed through the old inclusion. This
homotopy fixes the attaching circle at every time, so it too respects the
actual attaching relation. Continuity is proved by the actual product
quotient-map API, not assumed as a structure field. Endpoint formulas are
verified on both summands, using quotient coherence at the terminal time.

The resulting public `homotopy` goes from the identity of `d.Next` to
`childInclusion.comp retraction`; `homotopy_child` states exact pointwise
fixing of the child throughout. The reference strong-deformation-retract
package is assembled from these constructed maps and proved identities.

`homotopyEquivChild` is an actual homotopy equivalence with the child core.
Composing with the actual child's circle equivalence gives
`homotopyEquivCircle`; its inverse is proved exactly equal to
`childInclusion.comp d.circleLoop`. Thus the surviving marked circle is the
actual new child's double-point loop.

Lean 4.35.0-rc3 builds the module in 3410 jobs with zero warnings. All ten
public definition/theorem checks report only `propext`, `Classical.choice`,
and `Quot.sound`; source and dependency hashes are in `verification.json`.

These remain singular core spaces and closed inclusions. No closed inclusion
is asserted to be an open embedding, and no open four-manifold Casson tower,
framed thickening, or four-dimensional standardness theorem is obtained by
this module.
