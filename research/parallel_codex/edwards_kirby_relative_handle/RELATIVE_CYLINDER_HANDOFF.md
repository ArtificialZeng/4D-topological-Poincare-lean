# Actual spatial-side doubling and relative cylinder periodization

This second batch consists only of `SideDoubling.lean` and `RelativeCylinderTorus.lean`. The accepted collar batch is an explicit read-only prerequisite. Both new proof bodies are frozen in `relative-cylinder-source-freeze.json`.

## Original geometric input and constructed output

For arbitrary Hausdorff parameter space `P` and the actual spatial side interval `Side=[-1,1]`, the periodization consumer starts with one jointly continuous actual embedding family

```
h : C(P × ([-4,5] × (Side × T^m)), ℝ × (Side × T^m)),
```

where the input is fibrewise injective, fixes both complete side cylinders pointwise, has the actual proper-boundary preimage condition `|output.side|=1 ↔ |input.side|=1`, and has uniform **height** error at most `δ`, with `0<δ≤1/72`. These are raw cylinder-map conditions. In particular the map may change the side coordinate and mix it with the height or torus coordinates; the side is not a parameter in `P`. No openness, surjectivity, desired inverse, output homeomorphism or preserved-output-side certificate is an input.

`relativeCylinderTorusHomeomorph` constructs the actual same-family homeomorphism on `PeriodCircle × (Side × T^m)`. The exact underlying function is the accepted native `cylinderDescended` of the accepted actual `cylinderPasted`. The output has joint forward **and inverse** continuity, fixes every point of both entire side tori, preserves an original parameter that is inclusion, and has the exact formula on every point of the complete original closed cylinder, including both identified height faces.

This supplies relative E–K periodization from a genuine relative cylinder embedding. It is not yet the production of that embedding from an original `Emb1` point via a new product alpha, and not yet a bounded lift on `Side×ℝ³`. Those remain explicit next geometric constructions, not hypotheses hidden as finished outputs.

## Doubling really produces the missing openness

`SideDoubling.doubleCylinder` is an explicit extension over the full real side coordinate. For `|b|≤1`, apply the original `h` with `b` packaged in `Side`; for `|b|>1`, use the original identity `(height,b,torus)`.

The global definition uses the actual continuous `projIcc` clamp so the inner expression is defined on both closed pieces. On `|b|=1`, the original side-fixing law gives exact coincidence of the two pieces; `Continuous.if_le` proves continuity across the whole seam. Original injection gives injection of the inner piece, while its output side coordinate has absolute value at most one. Every outer output has side absolute value strictly greater than one. Thus the two image pieces are disjoint, and the actual whole double is proved injective. This uses no assumption that the original map preserves the side coordinate in the interior.

The existing boundaryless native manifold invariance-of-domain theorem now applies to this **constructed** map on `ℝ×X`, with genuine product charts. The proof identifies the original relative interior image exactly with the preimage of the double's open interior image under the actual side-subtype inclusion. Hence `isOpen_image_sourceInterior_side` supplies the geometric `hopen` premise rather than assuming it. `isOpen_image_sourceInterior_side_torus` constructs the required native circle/finite-product charts for the actual period-eight tori.

To prove onto for a compact side-torus self-embedding, `isOpen_range_side_selfMap` applies the same constructed double to the map with an additional unchanged cylinder-height coordinate and takes a literal height-zero slice. Its range is therefore open. Compactness makes it closed, and connectedness makes it the whole nonempty target. `surjective_side_torus_selfMap` performs this for the actual tori, with no half-space or desired-atlas input.

## Why the actual periodization retains the sides

The delicate branch is the actual partial inverse used inside the conjugated-image piece of `cylinderPasted`. A side-fixed input has a stretched image on a target side. The original proper-boundary **iff** forces the actual inverse source point onto a source side. Therefore the original map is literally identity at that inverse point and at its PL-stretched source point. The original PL inverse identities then prove `cylinderPasted_fixes_sides` for the same pasted function. This is a spatial statement at every parameter, not just normalization at the inclusion parameter.

The actual quotient descent retains this whole side fixation. After a literal coordinate reordering into `Side×T^(m+1)`, the constructed doubling/surjectivity theorem proves onto. The resulting homeomorphism is built from the actual descended bijection; no second existential witness is chosen. The already proved compact-family inverse supplies the inverse of that same map jointly in the arbitrary parameter space. The whole-cylinder formula and inclusion normalization are proved for that very family.

## Verification scope

`relative-cylinder-evidence/verify.py` compiles the two new frozen sources into an empty directory, excludes their development/author-object fallback, and checks all compiled declarations including private/generated declarations. The earlier collar peer objects and accepted `original-local-independent` E–K objects are explicitly reused, together with native caches; their actual selected source/object paths and hashes are recorded. Only the actually imported earlier modules are reused, not the whole prior cache by mathematical fiat. Neither old proof bodies nor old evidence were edited.

This is author verification. The separate non-author review is not included in that claim. The final run/count/hash record is in `relative-cylinder-evidence/verification.json` and `RELATIVE_CYLINDER_PROGRESS.json`.
