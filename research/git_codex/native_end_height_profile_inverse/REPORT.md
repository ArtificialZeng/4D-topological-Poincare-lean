# Original end-height profile: global smooth inverse

Status: completed supplemental real-calculus infrastructure. This is NOT a
second counted closure of physical-end requirement R. The parent reported that
C1 independently completed its production scalar recalibration and relative
cancellation while the coordinating Git update could not reach its active
writer. That implementation remains authoritative for its own manifold Final;
this packet is a separate direct verification of the same existing scalar
profile, with explicit globally positive forward/inverse derivatives.
No C1 source is modified or reimplemented further.

## Exact result and API

Namespace: `Poincare4D.NativeEndHeightProfileInverse`.
`nativeEndHeightProfileInverseTarget_holds` proves the frozen target:

For every a,b,h with h>0 and 2h<b−a there exists J : R homeomorphic to R such that:

- J(r) is EXACTLY existing `NativeCancelPhysicalEnds.endHeightProfile a b h r`;
- J is strictly increasing and globally C∞;
- J inverse is globally C∞;
- BOTH real derivatives are strictly positive at EVERY point;
- J and J inverse fix the complement of (a,b);
- both map (a,b) into itself.

The explicit constructor is `profileHomeomorph a b h hh hgap`.
Useful declarations are `profileHomeomorph_apply`,
`profileHomeomorph_contDiff`, `profileHomeomorph_symm_contDiff`,
`profileHomeomorph_symm_hasDerivAt`, `profileHomeomorph_symm_deriv_pos`,
`profileHomeomorph_eqOn`, `profileHomeomorph_symm_eqOn`,
`profileHomeomorph_mapsTo`, and `profileHomeomorph_symm_mapsTo`.
`NativeEndHeightProfileInverseConsumer.exact_raw_profile_inverse` prints the
full exact existential consumer rather than only the named target abbreviation.

## Why the actual profile is invertible

The original profile was not silently replaced by identity or another cutoff.
`profile_eq_global_interpolation` proves globally, including exterior points,
that it equals

    a + Interp.interpolation (b−a) h (b−r) (r−a).

The argument sum is constant b−a>0, so the existing two-variable interpolation
is C∞ along this whole affine line. Existing collar formulas make the profile
identity for r≤a+h/2 and r≥b−h/2. Inside (a,b), both arguments are positive and
at least one is ≥h because their sum is >2h. The exact existing
`interpolationLineDeriv_neg` therefore gives positive derivative in the r
orientation. Exterior/endpoints lie in true identity collars and have derivative1.

Strict monotonicity follows from the positive derivative. Identity tails and
continuity give surjectivity. The resulting genuine order isomorphism is a
homeomorphism. Standard Mathlib `Homeomorph.contDiff_symm_deriv` proves the
inverse C∞; `OpenPartialHomeomorph.hasDerivAt_symm` gives the precise inverse
reciprocal derivative and hence its positivity. Fixing a,b and strict monotonicity
supply interval preservation; inverse identity outside follows by injectivity.
Only h>0 and 2h<b−a are used, exactly the existing SourceData collar bounds.

This 1D result supports postcomposition J inverse after the actual modified
height; it does not assert any new manifold cancellation, DET, proper product,
original Poincare completion or a second R milestone.

## Actual verification and preserved attempts

Build modules in order using environment/build.py:

1. NativeEndHeightProfileInverseTarget (successful attempt002);
2. NativeEndHeightProfileCalculus (successful attempt002);
3. NativeEndHeightProfileInverse (successful attempt002);
4. NativeEndHeightProfileInverseConsumer (successful attempt001);
5. AuditNativeEndHeightProfileInverse (see final receipt).

Official Lean4.35.0, read-only existing dependencies, exact per-attempt source
snapshots/commands/source and object hashes/environment archives/logs/exit codes
are retained under build/. Target001 was a missing scoped-infinity notation;
Calculus001 needed explicit section-proof inclusion and deprecated-name cleanup;
Inverse001 needed parentheses around notation J for dot methods. All failed
attempts are preserved and are not counted as verified results. The frozen
mathematical target itself was not weakened.

ALL-owned kernel/axiom/safety auditing includes every imported owned declaration,
private/generated if any, accepts only propext/Classical.choice/Quot.sound,
rejects axiom/unsafe/partial/implementedBy, prints the raw consumer and checks
that the referenced profile is the ORIGINAL NativeCancelEndProfile declaration.
No old library is rebuilt. Author gate receipt: RECEIPT.json.

Only this scope was written. No Git, models, account changes or other-author
source edits occurred. Parent handles commits and final integration.
