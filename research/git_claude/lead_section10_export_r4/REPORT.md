# REPORT — LEAD-CL-S10-EXPORT-R4

2026-11-13. Author: Claude (Fable 5.2), under the lead. **The original theorem `poincare_4d_topological` is
INCOMPLETE.** This packet freezes statements and proves only elementary or conditional facts. No B/X chunk,
blueprint or nonempty-handle export is constructed.

## 1. Does the corner obstruction transfer to the OLD export?

**Answer: yes as mathematics; compiled only conditionally.**

Compiled in `S10R4OldExportObstruction.lean`:

- `old_free_face_upper`: the whole free face of every old three-cell, corner included, lies in `C.triad.upper`.
- `old_upper_coordinate_zero`: in every chart of the old final triad, upper points have zero upper normal coordinate.
- `old_foot_seam`: on its foot the three-cell is the attaching map into the earlier stage.
- `normal_differential_zero_within`: a one-sided version of the supplier's local obstruction. The cell germ is
  differentiable only on the closed quadrant, as in a handle chart at a corner; the target is any normed space.
- `old_export_corner_germ_false : CornerGerm C j q → False`, for every old `CanonicalPresentationR3`. The
  contradiction is with the old field `cells_tangent` at the corner point, reached through `mfderiv`, the old
  `cells_smooth`, and the charts the record itself supplies.

Not compiled: `CornerGerm` from the bare old record of a cancelling pair. Its fields are the facts the record
does not contain:

1. **Adapted handle chart.** `StandardHandleSmooth` has no normal form for its charts at a corner. Nothing says
   which chart directions are the foot and the free face there (`frame`, `quadrant`).
2. **A differentiable old-face patch in the final chart.** `twoLayer.cells_smooth` is smoothness into the charts
   of the middle stage. The old record has no smoothness field for the inclusion of the middle stage into the
   final triad; deriving it needs an inverse-function argument on corner charts (`patch`, `patch_diff`).
3. **The configuration itself**: the corner attaches in the interior of the two-handle's free face, the patch
   stays inside the triad, and the rays sit as stated (`old`, `free`, `foot`). Given 1 and 2 these follow from
   the three compiled facts above, but that step was not written.

Two further limits. No `CornerGerm` is exhibited, so the conditional theorem is not shown non-vacuous; an
instance would need an old export, which is the thing in doubt. And I did not re-derive the supplier's
`cornerMap` example through the one-sided theorem.

## 2. The revised export

`S10R4ExportTarget.lean`, pinned by `TARGET_FREEZE.sha256`. Contents and replacements are tabulated in `PLAN.md` §2;
the frozen open statements are in `PLAN.md` §3.

Design points:

- One realization map only. `middleMap` and `initialMap` are composites with the triad's characteristic
  inclusions, so a producer cannot realize the stages by unrelated maps. `S10R4Export.lean` proves they are closed
  embeddings, and that every three-handle label has a nonempty trace inside the carrier.
- Traces, tubes and incidence are definitions from the same triad, not fields.
- Provenance is a separate record indexed by `R`, `E`, the raw blueprint and the chunk index, so that the
  intrinsic export can be instantiated without an `OriginalRealization`.

Two fields of `ChunkProvenanceR4` are my reading of the source, not verified against Diagram 10.6 (absent from the
local text): `in_tail` (the chunk lies in the tail `raw.tailIndex i`) and `slab_faces` (slabs meet the chunk only in
its end faces). `classToTailTarget` likewise assumes the lower face maps into the tail's frontier-plus-end subspace;
that is an existential hypothesis inside the statement, so a wrong reading makes it unsatisfiable, not false.

The legacy `Relative23` is kept as the index of the export. It still carries `smooth : SmoothFourPiece U middle`
(a smooth inclusion without an immersion condition). This packet does not change it.

## 3. Sanity and the false variant

- `Sanity.noHandlesExport : CanonicalPresentationR4 (⊤ : Opens Sphere4)`: `noHandles4` with the identity of
  `Sphere4 × [0,1]` onto `W ⊤`. Its carrier is everything and it has no three-handle label.
  This inhabits the intrinsic export only. `PresentationExportR4` and `BlueprintR4` have no instance here.
- Compiled refutation `Sanity.allPointTangentVariant_false`: the variant "smoothness and off-corner injectivity
  force an injective corner derivative" fails in the local model. It is an immediate corollary of the supplier's
  `off_corner_does_not_force_corner_tangent`; the new content is only the packaging as a rejected variant.
- Archived expected failure, probe run 011: `BlueprintR4`'s exports are not accepted by the old `BlueprintR3`
  fields (type mismatch, `Type 1` against `Type`). This shows only that the two ports are distinct types.

## 4. Official builds

`python3 environment/build.py <Module>`, Lean 4.35.0, caps 240 s / 8 GiB, no watchdog kill.

| Module | Receipt | Exit |
|---|---|---:|
| S10R4OldExportObstruction | `build/S10R4OldExportObstruction-001.json` | 0 |
| S10R4ExportTarget | `build/S10R4ExportTarget-001.json` | 0 |
| S10R4Export | `build/S10R4Export-001.json` | 0 |
| S10R4ExportSanity | `build/S10R4ExportSanity-001.json` | 0 |
| S10R4Audit | `build/S10R4Audit-001.json` | 0 |

Failed official builds: 0. `S10R4OldExportObstruction` builds with two style-linter warnings (`letI` in a proof).

## 5. Audit

`build/S10R4Audit-001.log`: 200 owned declarations (obstruction 43, target 138, consequences 8, sanity 11), private
and generated names included; each checked for axiom, unsafe, partial, implemented-by and transitive axioms. A
multi-root walk over 64,842 constants throws on any unknown constant and covers types, bodies, inductives,
constructors and recursor rules. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The audit also checks two
exact types, that the six open statements are definitions with no `_holds` proof, and that the transfer theorem
still takes a `CornerGerm` and concludes `False`. It reads imported receipt-bound objects; no supplier was rebuilt.
A source scan for forbidden tokens found none.

## 6. Probes

Runs 001–003 are the lead's. Mine: 004-Names 0; 005-S10R4OldExportObstruction 1; 006 0; 007-S10R4ExportTarget 1;
008 0; 009-S10R4ExportSanity 0; 010-S10R4Export 0; 011-OldFromNewRejected 1 (EXPECTED); 012-S10R4Audit 0.
Failed probes per module: obstruction 1, target 1, others 0. After each official target build I removed the probe
object in `dev/probe/objs/` so probes resolve the official object. Nothing outside this scope was written; no Git
change, install, network use, environment edit or sub-agent. `lead_h6_one_chunk` was read as text only.
