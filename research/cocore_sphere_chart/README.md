# Actual ambient hemisphere charts for the cut co-cores

Author gate: **PASS**, official Lean 4.35.0. Two complete sources have zero
diagnostics; all 51 public declarations use only the standard three axioms.
5,042 recursive import-header sources and 5,079 tracked hashes are unchanged.
No unresolved imports or forbidden proof tokens occur. Independent peer
review is pending. The final proof-source SHA values are in
`source-freeze.json`; evidence is in `evidence/verification.json`.

The dependencies are canonical baseline 442. Later unrelated canonical
modules are not imported. No frozen source or project configuration was
modified. Reproduce with `python3 research/cocore_sphere_chart/verify.py`.
The checker uses new own objects before the canonical dependency baseline,
parses complete actual import headers, excludes hidden package candidates,
and locks sources, configurations, checker and freeze records before and
after compilation and every public axiom query.

`HemisphereCoordinates` constructs a literal whole-space homeomorphism
`R × C ≃ hemisphere b` in `StandardKirbyReference.Sphere`, the actual unit
sphere equation in complex two-space. Put `c_b=1` for `b=true`, and `-1`
otherwise. The physical formula is

```
d_b(y) = (c_b + I*y) / sqrt(1+y^2)
F_b(y,w) = (d_b(y),w) / sqrt(1+norm(w)^2).
```

The target is exactly `c_b*Re(long)>0`. The inverse, for actual physical
coordinates `(long,short)`, is

```
y = c_b*Im(long)/Re(long)
w = short/norm(long).
```

Both inverse identities and global continuity are proved. Neither `y` nor
`w` is restricted to a bounded chart window; the zero normal value is
included.

`CocoreHemisphereChart` applies the original actual `signedSwap negative`
only on the right, and transports through the same canonical
`StandardKirbyReference.sphereHomeomorph` used by `CutParentBall`.
`chartHomeomorph` is an actual homeomorphism from all `R × C` onto its open
hemisphere in the genuine E4 unit S3. `chart` is an open embedding with that
exact range. Its inverse first undoes the actual signed swap, including its
conjugations in the negative case.

`chart_restrict_cocore` identifies the restriction pointwise with the frozen
actual `CutParentCocore.sphereCocore`, for the entire `[-3,3]` factor and
whole closed normal disk. `chart_mem_cocore_iff` and
`chart_image_cocoreBox` identify its complete chart-coordinate subset as
`[-3,3] × closedBall(0,1/8)`. This is literal geometric placement, not a
hypothesis about the desired foot.

No global standard-pair ambient comparison, preferred normal gauge, Kirby
zero framing, ambient isotopy, dumbbell-ball conclusion or Casson-handle
standardness is asserted. The charts provide actual Euclidean ambient
coordinates for each foot; subsequent pair/gauge comparison remains a
separate task.
