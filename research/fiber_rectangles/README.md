# Fiber rectangles

`Poincare4D.FiberRectangles` proves the product-neighborhood step used in
Freedman's local replacement. For compact sources and continuous base maps,
the image of the closed bad-pair set is closed in the product base. A diagonal
point outside this image therefore has a genuine open product neighborhood.

If one base fiber is regular, fullness and the base identity of the original
relation imply that its entire fiber rectangle is already in that relation.
Thus the neighborhood condition is derived, rather than added as an axiom.

The module does not construct a four-manifold recognition homeomorphism.
Lean 4.35.0-rc3 build output is in `build.log`; the unified project verification
also checks the three declarations in `AxiomAudit.lean`.
