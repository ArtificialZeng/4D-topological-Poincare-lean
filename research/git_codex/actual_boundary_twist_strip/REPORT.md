# Actual local boundary-twist strip: CP1 and sheet-normal CP2

Task `CX-CODEX2-ACTUAL-BOUNDARY-TWIST-STRIP`, dispatch `46457c2427257316f7f7465bb23033ffafd1f2c4` as reported by the user. Exclusive scope `research/git_codex/actual_boundary_twist_strip/`. All mathematical proofs are actual author-compiled Lean proofs. No Git, models, push, accounts, foreign writes or dependency rebuild was performed.

The root-specified local formula is

`f(u,v) = (u, v*sin(2*pi*u), v*cos(2*pi*u), v^2-v*sin(2*pi*u)/2)`

in the literal ordered space `Fin 4 → ℝ`, with actual fixed sheet `{x | x 2=0 ∧ x 3=0}`. This formula is attributed to the root specification, not quoted from literature.

## Actual proved geometry

Namespace `Poincare4D.ActualBoundaryTwistStrip`:

- `strip_smooth`, `strip_hasFDerivAt`, `strip_fderiv`: global smoothness and the complete actual four-coordinate differential, for every point and direction. `actualDerivative` is a real continuous linear map, not a differential certificate supplied by a caller.
- `recover_v`, `strip_injective`: recover v by `sin(theta)*x2+cos(theta)*x3`; together with x1=u this proves GLOBAL injectivity.
- `derivative_recover_v`, `strip_derivative_injective`: the same trigonometric identity cancels the u-direction terms and recovers the second tangent coordinate. The first derivative coordinate recovers the first. Native rank is not assumed.
- `closed_square_incidence`: on the CLOSED unit square, incidence is exactly `v=0 OR (u=1/4 AND v=1/2)`. The actual integer classification of cosine zeros gives u=1/4 or 3/4; the fourth-coordinate equation and v≥0 exclude the latter. No incidence or embedding cover is an input.
- `crossing_value`, `unique_interior_incidence`, `crossing_normal_derivative`, `crossing_normal_bijective`: the unique new interior point is `(1/4,1/2)`, its actual image is `(1/4,1/2,0,0)`, and the actual normal differential is `(-pi*a,b/2)`, hence bijective. This is transversality to the ACTUAL fixed sheet.
- `bottom_value`, `vertical_values`, `bottom_normal_derivative`, `bottom_normal_nonzero`, `vertical_u_derivative`: exact bottom/end values and boundary normal formulas.
- `vertical_no_germ`, `right_vertical_no_germ`: for v≠0 neither vertical side agrees with the baseline as a genuine source germ. The differing actual u-derivative proves this, although the edge VALUES agree. `top_not_fixed` proves the top-edge discrepancy at u=1/4.

`stripRawTarget_holds` proves the full raw CP1 conjunction; `exact_raw_consumer` independently exposes its complete expanded statement. `actual_unique_transverse_parameter` is the exact local transverse consumer. CP1's independently executed gate is `build/AuditStripCP1-001.json`: ALL63 std3/safety PASS.

## Actual sheet-normal winding

`ellipse` is an actual continuous circle-to-punctured-plane loop with complex value `Re(z)-I*Im(z)/2`. `ellipse_parameter` gives the literal cosine/sine parameter formula for every real u. `ellipse_is_actual_normal` identifies it with the ACTUAL ordered normal-to-sheet derivative `(x3,x4)` of f along v=0.

`ellipseHomotopy` explicitly uses `Re(z)-I*((1+t)/2)*Im(z)`. Its scale is positive for all t∈[0,1]; the nonzero proof uses actual real and imaginary parts and the nonzero unit-circle point. Its endpoint is conjugation, proved equal to the real existing `standardTwist (-1)`. `ellipse_winding` consumes the existing `integerWinding_homotopy` and `negative_standard_twist`, so its integer winding is exactly -1. No winding or homotopy certificate is an input. `exact_sheet_winding_consumer` and `actual_boundary_normal_winding` are the compiled expanded/actual-differential consumers.

This integer belongs to the normal plane of the FIXED SHEET. No equality with the original prescribed Whitney normal-to-DISK integer is asserted.

## Freeze correction and preserved history

The first target attempt failed on an import-path precedence issue; prioritizing the exact WindingTwists supplier environment fixed it without rebuilding dependencies. Target002 passed and was initially frozen.

During assembly of CP1 the compiler exposed a transcription precedence error: the unparenthesized `iff` lay outside the closed-square implications. That was not the intended SPEC statement and was not proved. The correction parenthesizes `(sheet incidence ↔ bottom-or-crossing)` AFTER the four closed-square hypotheses. `TARGET_INITIAL_FREEZE.json` and every initial source/log snapshot are retained. Target003 passed and was frozen before the first successful composite raw-target proof; its source remained unchanged thereafter. Component proofs of the intended formulas predate this corrected freeze. This is an explicit procedural deviation from a completely correct initial pre-proof freeze, not an unreported unchanged-target claim or weakening of the original SPEC. The only mathematical contract repair was this precedence correction.

All failed attempts, earlier successful warning logs and environment snapshots are preserved. Final selected module warnings and exact counts appear in `RECEIPT.json`. The actual official compiler is Lean 4.35.0 Release. Each local build used the official bounded wrapper: 240 seconds, 8,000,000 heartbeats, 5 GiB RSS watchdog. Source, output object, command/environment, wrapper, snapshots and logs are hash-bound by receipts. `provenance/WINDING_SUPPLIERS.json` pins the actual C3 sources, objects and passing author receipts, read only.

The old tracked self-pair target process had a finished receipt and no live tracked session. Process-list inspection was sandbox-denied; the current host-held per-worktree lock was taken from the explicit dispatch/task authority. The sealed manifold-completion packet was checked unchanged. The interrupted, UNSEALED self-pair target WIP was preserved and is not represented as a completed proof packet.

## Exact remaining scope

This is a local model with a proved sheet-normal loop. It has no compact support, no fixed top edge and no vertical-side gluing germs. Smooth localization must reprove rank, injectivity and the single new intersection. The same-original-sheet/collar chart and protected-room inclusions must be produced. A localized new disk requires a NEW collar germ; its old whole-boundary `eq_open` cannot simply be retained where derivatives change.

The actual complete prescribed frontier section and corner data must be retained, and its new disk-normal quotient must be compared geometrically, with orientation, to this sheet-normal ellipse BEFORE claiming any change in the canonical Whitney integer. Only then can finite correction and its introduced intersections be handled. No framing-zero, clean embedded disk, DET, Whitney move, geometric cancellation or Poincare conclusion follows here. Optional straightening Psi and reflection were not implemented in this bounded packet. `REMAINING_DAG.json` gives the exact leaves.

Handoff: `HANDOFF.md`. Exact files for host commit: `host_commit_files.json`. Immutable source-bound seals: `RECEIPT.json`, `MANIFEST.json`. Recheck with `environment/verify_delivery.py`.

Final combined evidence: `build/AuditBoundaryTwistStrip-001.json` / `.log`: **ALL84 std3/safety PASS**, nine selected modules, zero selected warnings, 31 generated declarations (zero private present). Nine failed attempts are preserved.
