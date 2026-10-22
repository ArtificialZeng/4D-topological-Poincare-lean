# Actual sphere coorientation and regular-arc independence

The frozen algebra, native same-point, and actual transverse normal-tube statements are proved. The actual outward sphere pair fixes the source orientation intrinsically; the ordered second-tube R² normal coordinates fix the coorientation. A global orientation of X is neither assumed nor manufactured.

## Exact mathematical result

For unit x and nonzero v,w perpendicular to x, the actual computed coefficients are

- a = ⟨v,w⟩ / ‖v‖²;
- b = ⟨x×v,w⟩ / ‖v‖².

`SpherePositiveChange.lean:42` proves w = a v + b(x×v). Its raw theorem at line 63 also proves x×w = −b v + a(x×v), the literal matrix determinant of [[a,−b],[b,a]] is a²+b², and this factor is strictly positive. The proof uses genuine cross-product triple identities and unit/radial orthogonality, not a supplied successful change-of-basis matrix.

`NativeSphereCoorientation.lean:41` transfers both equalities to the SAME sphere tangent fibre. It first rewrites the equality γ(s)=η(t) in the actual sphere-inclusion derivatives. The genuine inclusion derivative is injective, and the established `canonicalNativeNormal_inclusion` identifies its normal image with radial cross velocity. Thus both native basis equations are derived from the ambient sphere geometry. No varying native E² coordinates are declared globally oriented or continuous.

For every injective linear reading F into the fixed E² normal plane, the second determinant equals (a²+b²) times the first, both determinants are nonzero, and their integer signs agree. Curves are globally smooth, but rank is required only at the two selected parameter values s,t. No global rank or extra interval restriction is introduced.

`ActualSphereCoorientation.lean:67` supplies the actual reading

F = D(ambientNormal Q S) at normalSlice O T a u composed with D(normalSlice O T a) at u.

Its injectivity follows from the actual first normal killing the first sheet, actual slice derivative injectivity, and transverse disjointness of the two true normal kernels. The raw theorem takes the same original tubes, the actual transverse meeting, and the two same-point regular curves. No desired sign, normal frame, basis comparison or successful index is an input.

`actualCoorientedArcIndex` at line 75 is the integer sign of this literal determinant. The theorem at line 78 proves its independence of a regular-arc presentation at the same sphere point. The expanded consumer additionally proves its value is +1 or −1. The fixed second-tube coorientation remains part of the data; independence under arbitrary orientation-reversing changes of that normal coordinate system is not asserted.

The actual original A/E consumer `original_endpoint_index_independent` at line 107 identifies the index computed from ANY such same-point regular arc with `integerSign (endpointDelta E s)` for s=0 or s=1. The preceding theorem at line 95 proves literal determinant equality for the original selected γL, retaining its canonical cross normalization. Existing original arc velocity and basepoint identities are used, not replacement endpoint data.

## Signature repair without target change

`SphereCoorientationTarget-002` compiled before the first proof. Its source bytes remain unchanged. `AuditSphereCoorientation-001` correctly rejected an extra global `IsManifold` parameter inherited by the initial actual producer, because Lean had dropped that unused section instance from the target definition. The successful bounded repair did NOT modify the target or add a premise. `ActualSphereCoorientation.lean:39` repeats only the existing local paired-normal kernel/disjointness proof with no global IsManifold parameter; all used tube lemmas already support this. `ActualSphereCoorientation-002` proves the exact original target. The original A/E consumer keeps its natural manifold context. The failed gate and diagnostic source/output remain preserved.

## Verification and provenance

Final gate: `AuditSphereCoorientation-002`, exit0, ALL35 across 5 mathematical modules, private0/generated6, zero warnings. All three exact raw target parameter checks PASS. The final machine result and selected source/object/log/receipt hashes are in `VERIFICATION.json`, `SUPPLIER_PINS.json`, and `HANDOFF.md`. The official Lean 4.35.0 compiler checks every owned declaration, including private and generated declarations, against only `propext`, `Classical.choice`, and `Quot.sound`; owned axioms, unsafe/partial declarations, and implementedBy substitutions are rejected. Exact parameterized type equality is checked for all three frozen raw targets. The expanded actual consumer is separately compiled.

Named suppliers are reused from the sealed canonical77, endpoint38 and endpoint-coefficient70 packets. The narrow local paired-normal proof derives from `ActualPairedNormalProjection.lean:139` using its actual normal-kernel theorem. Selected current source and object bytes are pinned; no dependency rebuild or object-bank census is performed. Historical `ActualPairedNormalProjection-011` lacks a contemporaneous object/log hash, and the inherited `CanonicalCellSphere-004` receipt lacks an original object hash. Those limitations remain explicitly recorded; current bytes and subsequent actual closure checks do not retroactively certify the older receipts.

## Limits

This establishes the intrinsic outward-sphere / fixed-tube-coorientation local sign and its regular-arc independence. It does not prove equality of the earlier arbitrary native-chart κ factors across endpoints. It does not identify this cooriented index with a global oriented/group-ring intersection coefficient or establish a cooriented group-ring vanishing theorem. Those remain needed before the appropriate actual DS204 pairing input can be supplied. No whole-boundary zero obstruction, framed embedded disk, Whitney move, DET or full Freedman theorem is claimed. Independent peer review is not performed by this author; original full Freedman semantic certification is NOT_REVIEWED.
