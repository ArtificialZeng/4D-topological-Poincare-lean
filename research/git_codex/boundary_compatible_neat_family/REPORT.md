# Boundary-compatible actual finite neat family

Status: AUTHOR_COMPILED; frozen after two first-pass official Lean 4.35.0 mathematical builds and one first-pass all-owned audit. No Git/index/Engine operations or dependency rebuilds were performed in this scope. This report records author verification, not independent milestone acceptance.

## Exact result

Namespace `Poincare4D.BoundaryCompatibleNeatFamily`.

`BoundaryCompatibleFamily C g ι` stores a genuine `CollaredFiniteNeatTubeFamily C`, an actual `RetainedHalfspaceChart` for every member, and equality `same_chart` between that halfspace chart and the ambient chart stored by the family. Thus the halfspace conclusions and the family's whole-source/global-correction formula refer to the SAME chart object.

`exists_boundary_compatible_neat_family` takes actual continuous `ι`, the literal baseline `g ∘ ι = f`, smooth `f`, open physical region `D`, the existing actual retained-piece family `C`, and a collared family `Q`. It internally applies the root source-safe halfspace producer separately to each actual piece. Endpoint height equalities, retained anchors and derivative signs come from `C.piece_feet` and `C.piece_derivative_signs`; no desired halfspace/chart premise is added. The result preserves every old protected region, preserves each correction, decreases each radius, and gives actual whole-image inclusion in the previous member. This supplies the previous whole-image disjointness for the new family.

`exists_original_boundary_compatible_neat_family R` internally invokes `exists_original_collared_finite_neat_tube_family R` ONCE, then the generic producer on BOTH original physical ends. It outputs ONE `j,k`, with `j 0 = 0`, strict increase/cofinality and `j n < k n < j (n+1)`. For each finite input family it returns the same selected original arcs, original tubes, transverse data and actual retained-piece data, old collared `Q`, and its new boundary-compatible refinement `F`. No family, chart, correction, germ or halfspace certificate is a final input. Both physical branches preserve the original ambient capped cylinder and original baseline; the bottom manifold is `P` and the top manifold is the literal `U`.

The original finite hypotheses remain explicit: combined endpoint injectivity, deep retained membership of the first endpoints, deep ambient retained-component membership of the second endpoints, and separation in the middle PHYSICAL-end retained component. The result does not prove those separation hypotheses or component injection. Actual whole new foot disks lie in the original ambient `frontier (retainedSet R (k n))`, by the already compiled ANY-`NeatTube` frontier lemmas applied to the NEW tubes and the actual anchors in `C`.

## Exact geometric scope

For every member the actual root halfspace record gives whole closed-tube source coverage, the GLOBAL formula `A z = oldPiece.chart (G z)`, a positive near-foot width, source AND physical-`D` safety for the ENTIRE normal closed foot disk, and the actual retained classifications `t ≤ 0` / `1 ≤ t`. These statements belong to the family's SAME stored chart via `same_chart`.

Whole new closed-tube images remain inside the old protected open regions and remain pairwise disjoint. No statement asserts that an entire ambient chart target lies in a protected region or that different entire chart targets are disjoint. Radius shrinks while correction stays fixed; no undocumented equality of old and new collar widths is claimed. Exact outside-parameter coverage retained in `C` concerns the original selected parent cores, not a cover of the full ambient retained complement.

This closes the finite-family linkage to actual retained halfspace charts. It does not construct the full relative (5,4) 1-handle pair or an exchange, prove physical-end component injection, or establish a global Whitney disk/framing, DET, cancellation, product structure, or the original theorem.

## Pinned direct dependencies

- Root halfspace producer: `06586994ca05a3856f3bd497139dbcbd4a200808`, scope `retained_collar_halfspace`; direct consumer `SourceSafeRetainedHalfspaceChart.lean`.
- Actual original collared finite family: `a53d022535bc7b2a29fe5d278eb6cb0bf64c920f`, scope `original_collared_neat_tube_family`.
- Actual original ANY-neat-tube whole-frontier lemmas: `c985d1bada2f3d3a7e4aed52226d1549b53b7c55`, scope `actual_original_neat_tube`.

`direct-source-bindings.json` records the directly read/imported source and object hashes. Existing objects were consumed without rebuilding prior references. Root's earlier bare finite-charted L2 acceptance `f01b1c62e191e48640b10fdc629c8221a89afcb3` is a separate milestone and does not by itself accept these new collars/halfspaces.

## Verification

| Owned module | Successful receipt | Result |
| --- | --- | --- |
| `BoundaryCompatibleNeatFamily` | `build/BoundaryCompatibleNeatFamily-001.json` | exit 0, empty log |
| `OriginalBoundaryCompatibleNeatFamily` | `build/OriginalBoundaryCompatibleNeatFamily-001.json` | exit 0, empty log |
| `Audit` | `build/Audit-001.json` | exit 0, ALL20/std3/safety |

The automatically enumerated audit covers all owned declarations, including private/internal/generated declarations: generic module 19, original terminal 1. These counts are not independent theorem counts. Every transitive axiom set is contained in `{propext, Classical.choice, Quot.sound}`; owned axioms, unsafe/partial declarations and `implementedBy` are rejected. The original terminal's printed axiom set is exactly those standard three. No `sorry` or new axiom is used.

All three receipt bindings were rechecked against CURRENT mathematical source, environment, raw log and object hashes; source-before/source-after hashes agree and exit codes are zero. Recorded start/finish times are the actual build process UTC times. `successful-receipts.json` records this bounded verification; no unchanged compilation was repeated.

Use `host-files.txt` for the isolated source/evidence commit. Object files stay local and are hash-bound in receipts; `.gitignore` is deliberately excluded from the host list.
