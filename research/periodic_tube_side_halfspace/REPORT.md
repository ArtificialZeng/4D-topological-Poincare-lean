# Actual periodic-tube lateral half-space charts

The complete proof source has an official Lean 4.35.0 direct check with empty diagnostics and is frozen at SHA-256 `f22404e2dccbc3659f096cdd70efb7dddb617461757a5da235278db6ea05fc25`. The fresh author gate is **FINAL PASS**: one fresh complete source with exit 0, empty diagnostics and zero warnings; all **11/11** public declarations use only `Classical.choice`, `Quot.sound`, and `propext`; **4,992** actual import-header sources / **5,029** tracked records are unchanged; no forbidden tokens or unresolved imports. Exact results are recorded in `evidence/verification.json`; independent peer review is separate. Only normal canonical487 dependencies are used. No raw module replacement overlay, canonical edit, reference edit, configuration edit, or previous archive modification was made.

## Actual terminal

`Poincare4D.PeriodicTubeSideHalfSpace.exists_tube_side_halfSpace_chart negative z w` takes arbitrary plumbing sign, arbitrary normalized circle coordinate `z`, and

`w : sphere (0:ℂ) (ExplicitPeriodicTube.radius negative)`.

It constructs an actual

`e : OpenPartialHomeomorph (BoundarySpace negative) ((ℝ×ℝ)×ℝ)`

with the **same literal public tube point** `ExplicitPeriodicTube.tube negative (z,w₀)` in its source and mapped to zero. For **every** `x∈e.source`,

`x∈range(ExplicitPeriodicTube.tube negative) ↔ 0≤(e x).1.2`.

Here `w₀` is just the same sphere point included into the original full closed normal disk. There are no source/domain-center, local-inverse, local-flatness, expected membership, or framing premises. All circle values, normal phases, both signs, and the complete normal-disk edge are retained.

## Why the whole tube, including distant parameters, is controlled

The strengthened canonical `ExplicitPeriodicTube` exports a genuinely open normal neighborhood `N` containing the **entire** public closed disk and a genuine open embedding

`ambientTube : loopCircle×N → BoundarySpace negative`.

Its theorem `ambientTube_restrict` is a full parameterwise equality with the same literal `tube`, for all circle and closed-disk parameters. This source neither selects nor substitutes a smaller radius. The strengthened upstream radius itself was selected from a stronger witness; no equality with the historical weaker choice is asserted here.

The new theorem `ambientTube_mem_range_tube_iff` derives, for every actual ambient parameter `p`,

`ambientTube p ∈ range tube ↔ norm(p.normal) ≤ publicRadius`.

For the forward implication, any witness from the complete tube domain lies in `loopCircle×N` by `closedBall_subset_normalNeighborhood`. The full restriction equality and the genuine **whole ambient extension's injectivity** therefore force its normal parameter to equal the ambient point's normal parameter. The bound follows from the real closed disk. This argument handles all possible distant circle/tube parameters; no local-only uniqueness or geometric picture is used. Conversely the bound reconstructs a real closed-disk parameter, and the exact same restriction equality proves membership.

The open parameter inclusion `loopCircle×N→loopCircle×ℂ` and `ambientTube` are compared by the already proved `OpenCoordinateComparison` construction. The common domain is explicitly nonempty using the actual zero normal parameter, whose membership in `N` is derived from the public closed disk. No nonempty-neighborhood or coordinate inverse is added as a desired field.

The comparison is composed with the canonical `PeriodicCylinderHalfSpace.exists_cylinder_halfSpace_chart` at the same public radius. Partial composition restricts the source to the genuine shared open inverse neighborhood. At the requested tube point, membership in `N` comes from the actual whole closed disk, while the product half-space chart places its exact original circle/complex point in its source and at zero. For a general point of the final source, range membership reconstructs its real ambient parameter; the derived whole-tube predicate and the product chart's whole-source predicate give the claimed equivalence.

## Verification and reproduction

```sh
python3 research/periodic_tube_side_halfspace/verify.py
```

This rebuilds the complete source into a fresh own object, independently scans every public declaration (including abbreviations), and runs every transitive `#print axioms` query. Actual recursive import headers and project/package configurations are hashed before and after. Exact commands, environment, logs, all-public queries, object hashes, and the final pass state are retained in `evidence/`. `source-freeze.json` fixes this proof body and `read-source-hashes.json` records the real canonical APIs read. Development objects are not used by the final fresh gate.

## Scope

This proves true **BoundarySpace** local ambient half-space charts along the lateral closed-disk edge of the literal periodic tube, at every circle position. It does not by itself transfer a chart into the S3 cut-parent model or restrict it away from the cut, nor identify membership in the whole S3 dumbbell there. That transfer uses a separately proved actual off-cut boundary homeomorphism and localization. No global bicollar, ambient isotopy, sphere standardness, preferred/Kirby framing, or completion of the four-dimensional recognition theorem is claimed.
