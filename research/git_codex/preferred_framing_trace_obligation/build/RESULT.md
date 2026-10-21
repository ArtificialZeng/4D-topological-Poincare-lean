# Actual punctured-boundary detector pieces

This checkpoint succeeds the earlier research note without changing it.
Status: AUTHOR_COMPILED_ALL110_STD3. Independent semantic review PENDING;
human expert NOT_REVIEWED. No global detector, peripheral H1 relation, parent
self-extension obstruction, paper tower recognition, or Freedman completion
is claimed.

Four new mathematical modules compile from this task's `source/` directory
with official Lean 4.35.0. The final mathematical receipts are
`ActualPuncturedBoundary-002`, `ActualOutsideDetector-003`,
`ActualLocalDetector-004`, and `ActualDetectorSeam-002`, all exit 0 with empty
logs. `Audit-001` checks every owned declaration, including generated/private
ones: 31 + 23 + 34 + 22 = 110; only `propext`, `Classical.choice`, `Quot.sound`,
with owned axioms/unsafe/partial/implementedBy rejected. No imported source was
edited or rebuilt. This is one checkpoint audit, not independent acceptance.

`ActualPuncturedBoundary.lean` defines the actual subtype

```
Exterior s = {y : FiniteKinkBoundary.BoundarySpace s //
  y ∉ range (ActualFiniteRawBoundaryFilling.boundaryCore s)}.
```

For EVERY finite n and sign assignment it constructs `longitudeLoop s` and
`meridianLoop s` at one common actual basepoint, with exact formulas after
inclusion in `FiniteKinkPlumbing.Space s`. Core avoidance is derived from
the original quotient's `outerMark` injectivity: an outer marked point belongs
to the deleted core exactly when its complex normal coordinate is zero.
The meridian rotates a positive complex normal parameter at outer base angle
zero; the longitude traverses the actual outer base circle at full positive
normal radius. No winding computation is duplicated.

The same module defines `OutsideExterior s` as the precise preimage of this
actual exterior under the original `outsideInclusion`. It proves that the
normal coordinate is nonzero on the ENTIRE outside preimage, using actual
boundary membership and deletion of the original outer core. It constructs
the continuous `outsideNormalPhase`, with its exact normalized complex formula.
The existential appearing in this preimage definition describes actual
membership; it is not supplied as an independent geometric certificate.

`ActualOutsideDetector.lean` constructs the one-kink outside candidate for
BOTH signs. If sigma is +1 for the positive plumbing and -1 for the negative,
its formula in actual outside coordinates is

```
phase(normal) * (phase(base - 1) * phase(base + 1))^sigma.
```

Both base factors are actual continuous maps on the original punctured
outside base; their nonzero denominators follow from the original deleted
port balls. It also constructs `outsideToExterior` and `outerOutsideLift`
with their actual original-space identities. Normal phase alone is not
silently promoted to a global detector.

`ActualLocalDetector.lean` constructs a continuous circle-valued candidate on
the ENTIRE actual local plumbing boundary for both signs. In physical local
coordinates (z,w), put u=phase(z), v=phase(w), R=1/4, r=1/8, and

```
t = (R - |z| + |w| - r) / (2(R-r)),
B = 2 exp(pi i t) + R((1-t)u + t planeTwist(s,v)).
```

The actual boundary inequalities give t in [0,1]. The main term has norm 2,
the perturbation has norm at most R, and `bridgeValue_ne_zero` proves B is
nowhere zero on that actual space. The local candidate is

```
u^sigma * v * phase(B)^sigma.
```

These bounds and continuity are proved from actual physical realization;
there is no assumed local extension or chosen certificate.

`ActualDetectorSeam.lean` constructs `outsidePortRim s b` and
`localPortRim s b` on the entire actual port torus
`sphere 0 R × sphere 0 r`, and `localToExterior s` on the whole actual local
boundary. The latter avoids the deleted outer core by the original quotient's
proved disjointness of outer marking and local pieces. Its theorem
`actual_port_seam s b p` proves that the two WHOLE port maps have identical
values in the actual punctured boundary. This is geometric seam equality;
it does not assert equality of the two detector values.

The next exact proof is

```
ActualDetectorPortCompatibility s
```

as DEFINED in `ActualDetectorSeam.lean`: for both ports and EVERY point of
the actual port rim,

```
localDetector s (localPortRim s b p) =
  outsideDetector s (outsidePortRim s b p).
```

This numerical phase identity is OPEN. The formulas were chosen so that the
radial clock takes its two endpoint values and the bridge reads respectively
`2 + portBaseCoordinate` and `-2 + portBaseCoordinate`; those endpoint
calculations and phase simplifications have not been proved in this checkpoint.
After compatibility, prove the actual quotient descent target
`ActualWholeDetectorQuestion s`, which outputs a continuous `D` on the SAME
`Exterior (oneSign s)` agreeing with both entire pieces. Merely defining that
Prop has not been counted as a detector theorem. Even a global D must still
be evaluated on the actual meridian before it supplies infinite order.

Read-only inputs include the original finite boundary/quotient/outer-mark
sources, actual finite signed annuli and filling modules, and the actual
DS178 base-path source (commit supplied as
328e3e9e5d553365e6b2dd294f413716e6b553d4). This checkpoint assumes no oriented
manifold recognition, arbitrary-homeomorphism boundary preservation, or
preferred-framing invariant. None is disproved by these constructions.
No Git, global state, UI, model, synced source, or other author's files were
changed. All current-turn writes are in this task's new `source/` and `build/`.
