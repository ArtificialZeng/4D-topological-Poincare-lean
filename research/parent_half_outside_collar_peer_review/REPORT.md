# Independent review: actual parent half-outside collars

**PASS.** I read all three frozen sources in full, checked their actual
definitions against canonical `Poincare4D.CutParent`, and independently
compiled every complete source into fresh peer-owned objects on official
Lean 4.35.0. All 55 public declarations were independently scanned and
queried. No source modification or mathematical repair is requested.

## Frozen sources

| Source under `research/parent_half_outside_collar/` | Public declarations | SHA-256 |
| --- | ---: | --- |
| `HalfRoofGeometry.lean` | 16 | `157e3062107d2939e807fa80778000a16b23bdf5fd23bb3baa4009e8338fe7ef` |
| `HalfRadialShell.lean` | 21 | `a93c328fdc8430c09df3570e2b34189131f95a50afb50241eed75e6c92029ec8` |
| `HalfOutsideCollar.lean` | 18 | `b3055bac7fa869a8ba4f31c12006255786c9cf37f0640f44da8e3213cbfee317` |

The own sources contain no new public instances; the scanner also recognizes
named public instances. The private parameter-reassociation homeomorphism
is excluded from the public count but checked as part of the entire source.
Canonical 427 modules are dependencies, not new peer-review results here.

## Mathematical contracts checked

### The roof belongs to the actual half-disk

For the same Bool label `b` used in canonical `sideCondition`, the literal
shifted region is

```
closedBall (-center b) 3 ∩ {v | sideCondition b (center b+v)}.
```

For `b=false` this is the right half-disk viewed from center `+1`; for
`b=true` it is the left half-disk viewed from center `-1`. Convexity and
closedness are proved from the actual disk and linear half-space
inequalities. The closed unit disk about the shifted origin lies inside
it, and it lies inside the radius-four disk. Consequently the uses of
the convex Minkowski-functional API are justified for this actual set.
This is not an illicit convexity assertion about the different, nonconvex
closed plumbing cross.

The actual gauge is continuous and positive away from zero. On the entire
original port circle of radius `1/4`, its reciprocal `roof b z` is strictly
greater than one. The exact ray membership equivalence

```
a • z ∈ shiftedHalf b ↔ a ≤ roof b z,   a≥0,
```

is proved from gauge homogeneity and closed-set membership. Thus the roof
is the complete actual endpoint in every port direction, including the
directions that meet the flat cut rather than the outer circle. No radial
extent or collar is assumed as data.

### Every shell point and both inverse coordinates

The shell is the actual shifted half-region with `‖v‖≥portRadius`.
The forward map is

```
(z,t) ↦ (1+t*(roof b z-1)) • z.
```

The scale is between one and the actual roof. The inverse recovers the
original port vector as `portRadius/‖v‖ • v`, the scale as
`‖v‖/portRadius`, and time as

```
(‖v‖/portRadius-1)/(roof b (portRadius/‖v‖ • v)-1).
```

The denominator is genuinely positive. Both full inverse identities are
proved, including the inner and outer endpoints; no angle or time is
selected nonconstructively from an existence claim. The forward map is
jointly continuous, and the actual compact source to T2 equivalence yields
inverse continuity. There is no smoothness or ambient-open-image claim
hidden in this compact homeomorphism.

### Exact compatibility with `CutParent.halfOutside`

Translating the shell back by the same `center b` gives every point of the
actual half-outside region. The half-space inequality proves that the
opposite hole center is at distance at least one, so the other deleted
radius-1/4 disk is genuinely avoided. Conversely, a point in the canonical
outside base is at distance at least `portRadius` from its own center, and
its Bool side condition gives membership in the shifted half-region.
The shell/half-outside functions are actual continuous inverses.

The final homeomorphism is therefore

```
halfCollarHomeomorph b : GlobalSelfPlumbing.Torus × unitInterval
  ≃ₜ ActualParentKirbyBridge.halfOutside b.
```

Its base formula uses only the positive scale of the **same** original
port vector. Its entire normal-disk coordinate is unchanged for every time
and every original port angle. In particular, the zero endpoint is exactly
the canonical `outsidePort b p`. The Sigma endpoint formula
`halfCollarHomeomorph_zero_sigma` preserves the complete `(b,z,w)` parameter
and equals `cutOutsidePorts` pointwise. It does not insert a Bool swap,
complex conjugation, a normal reflection, or a zero-normal-only agreement.
This holds on the complete closed normal disk, including its boundary.
The outer endpoint and the inverse normal, port-vector and time readings
are also actual formulas, not unspecified inverse witnesses.

## Scope

These results give the two real compact collar pieces needed by a subsequent
cut-open quotient absorption. They do not themselves glue the cut-open
parent to an extended cross, identify CutSpace with a four-ball, locate
the full parent generator in an independent Kirby presentation, or prove
its Kirby-zero framing. They are homeomorphisms of the stated compact
pieces; no global smooth collar, ambient isotopy, or entire four-dimensional
recognition theorem is asserted.

## Reproduction and source-path check

Run from the workspace root:

```
python3 research/parent_half_outside_collar_peer_review/verify.py
```

The peer script requires the author result to be an actual PASS with exactly
matching frozen sources, checks the semantic-read hashes, and compiles
Roof → Shell → Collar into this peer directory's `objects/`. Its `LEAN_PATH`
starts with those fresh objects and excludes the author's object directory.
The independent scan includes same-line attributes and leading whitespace,
and all names are checked against the author list.

The final source-resolution search excludes hidden package-cache directories
and resolves Mathlib to the same real package used by the official object
environment. During this extra check, an initial generic checker search was
found to select 898 hidden-cache copies; every copy was verified byte-for-byte
equal to its real Mathlib counterpart. That equivalence record is preserved
in `source-resolution-equivalence.json`. The final fresh run uses and hashes
the actual package paths, so no cache copy substitutes for a source record.
No author checker or proof was changed to make this correction.

Final `evidence/verification.json` records:

- Three complete fresh-source runs: exit zero, empty diagnostics.
- All 55 public axiom queries: only `propext`, `Classical.choice`, `Quot.sound`.
- Actual import-header closure: 4,972 source files.
- Total tracked source/configuration/provenance/checker hashes: 5,012; all unchanged.
- All three frozen source hashes: exact matches.
- Forbidden proof tokens and unresolved imports: zero.

Commands, environment, all-public query source/log, before/after hashes and
fresh-object hashes are preserved under `evidence/`. The complete source
read and final hashes agree; neither author sources nor canonical/reference
sources/configuration were edited.
