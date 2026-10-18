# Concrete raw boundary-band nonvacuity

**Author result: PASS.** The single frozen source `Nonvacuity.lean`
constructs actual `PreClearingBandData` with no hypotheses supplied to
the witness. Its SHA-256 is
`8aa5e40d7b1cea5867dcc0e24ff7bfa9c6443d4657ffdf257cfa76b8356e23ca`.
No previous source, reference, canonical file, or shared environment was
modified. This result is separate from the current nine-source exit bundle.

The namespace is `Poincare4D.WhitneyBandNonvacuity`. The concrete maps are

```text
β       = a genuine smooth bump at 0 with inner radius 2 and outer radius 3
ρ(t)    = (1 − β(t)) t²
σ(z)    = (z, 0)
χ(z)    = (Re z, (Im z) · i)
f(z)    = (UpperArc.circle(Re z), Im z + i ρ(Re z)).
```

The real scalar multiplication in the actual `chi` definition equals
`Complex.I * (z.im : ℂ)`, so this is the positive `i` choice.

## Actual endpoints

* `bandData : PreClearingBandData 𝓘(ℝ,ℂ) surface sigma` constructs all
  **18** original structure fields.
* `bandData_nonempty` states the requested nonempty instance explicitly.
* `smooth_surface`, `surface_injective`,
  `surface_derivative_injective`, `proper_surface`, and
  `surface_closedEmbedding` prove global smoothness, full injectivity,
  actual derivative injectivity at every parameter, properness, and a
  closed embedding for this same surface.
* `disk_interior_clean` proves that `sigma '' ball 0 1` is already
  disjoint from the complete surface image.

The witness uses the identity partial diffeomorphism, `S = surface`,
and the actual open interval `J = Ioo (-2) 2`. The plateau proof gives
`rho = 0` there, so the full stationary sharing condition holds on a
genuine neighborhood of the complete closed parameter interval.

## Geometric checks in the source

The actual moving tangent columns are `(1,0)`, `(i,0)`, `(0,i)`.
`surface_I` proves the actual transverse surface derivative to be `(0,1)`
at every real parameter. The source reads the true product basis
`VolumeComplement.fourBasis` and computes the determinant of the columns
`[(0,1), (1,0), (i,0), (0,i)]` to be **+1**. The `volumeCovector` convention
puts its evaluated vector first. Thus both required corner inequalities
hold with the same positive value; no sign is asserted from a diagram or
inserted as an assumption.

The stationary three-column independence uses the actual already-proved
injectivity of `UpperArc.derivative t`. The independent third column is
in the second complex factor. The full-fiber proof uses the global real
injectivity of `UpperArc.circle` and the real part of the second complex
coordinate. It quantifies the entire external source, not just the
identity-chart neighborhood. The open-diameter avoidance follows from
the first-coordinate norm being one for every surface point.

Properness is proved, rather than supplied to the band constructor.
When `|t| ≥ 3`, the bump is zero and `rho t = t²`. The actual coordinates
give the global bound

```lean
surface_norm_control (z : ℂ) : ‖z‖ ≤ 3 + 2 * ‖surface z‖.
```

Every compact target set therefore has a closed bounded preimage in
the finite-dimensional source. The actual compact-preimage criterion
gives `IsProperMap surface`, and hence the closed-map field. No assertion
that an arbitrary immersion is proper or globally fiber-unique is used.

## Verification and limits

`evidence/verification.json` records a fresh complete official Lean
**4.35.0** compilation into an initially empty author output directory,
with zero diagnostics. All **21** public declarations were queried;
their axiom union is exactly `Classical.choice`, `Quot.sound`, `propext`.
All private helpers were included in the complete source compilation.
All **19** explicitly tracked source/object/config/checker/toolchain
hashes are unchanged, with no proof placeholder or new axiom.

`source-freeze.json`, `verify.py`, the exact effective environment,
all public queries, individual logs, and before/after hashes are retained.
The old verified band/filling and historical Mathlib caches are reused;
this is an author source-level gate, not a transitive clean rebuild or
independent peer certification. Geometry's independent review is separate.

This is a real instance of the raw input contract. The disk interior in
this model is already clean, and the surface has no self-double points.
It does **not** test deletion of nonempty interior intersections, derive
the raw band data for an arbitrary Whitney circle, or complete Lemma 3.1,
Casson-handle standardness, recognition, or the original 4D theorem.
