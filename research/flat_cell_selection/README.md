# Flat-cell selection and regular inverse images

`Poincare4D.FlatCellSelection` derives the tiny-cell rectangle condition from
an actual flat-neighborhood input, a full base-compatible relation, and a
regular target-base value. The chosen closed cell avoids a prescribed closed
protected set and lies inside a prescribed open set. The stronger regular-cell
version avoids the **closure** of the target singular values, ensuring that
the entire cell, rather than just its center, is regular.

It also constructs the actual homeomorphism from the inverse image of a closed
regular set to that base set. A prescribed homeomorphism between two such base
sets lifts to their inverse images with forward and inverse base equations.
This supplies the regular boundary lift before applying Alexander extension;
it does not identify a singular inverse-image cell as a disk.

Lean 4.35.0-rc3 build output is in `build.log`; the unified project verification
also checks the five declarations in `AxiomAudit.lean`.
