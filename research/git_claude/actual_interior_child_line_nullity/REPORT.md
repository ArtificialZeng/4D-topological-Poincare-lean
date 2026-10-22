# CL-ACTUAL-INTERIOR-MARKED-LINE-NULLITY (author report)

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive new scope
`research/git_claude/actual_interior_child_line_nullity/`. Contract: integration `b90c83697`
(`coord/lead/tasks/CL-ACTUAL-INTERIOR-MARKED-LINE-NULLITY/TASK.md`), sealed spec CD `1b73658d9`. Nothing has been
pushed or independently reviewed. The final original theorem remains INCOMPLETE.

## Status

| Frozen target | Proof | Content |
|---|---|---|
| `originalCutStartsInSeamTarget` | `originalCutStartsInSeam_holds` | The ORIGINAL marked cut `z ↦ innerTorPoint T v j (z, β)` is a continuous map into the SAME `saSet T v`. It is literally the native cut `z ↦ saMarkedChart ((z : ℂ), (β : ℂ))` of the atlas's marked chart. This is membership, NOT nullity |
| `interiorChildLineNullityTarget` | `interiorChildLineNullity_holds` | For original `T`, `v`, `j`, marks `α, β` and `k = ±1`, the line loop `θ ↦ innerTorPoint T v j (α φ^(-ε k), β φ^k)` of the ORIGINAL inner torus is null by a continuous homotopy INTO the SAME `saSet T v` |
| `originalMarkedCutNullityGoal`, `nativeCutNullityGoal` | — | **OPEN.** Not claimed |

The target is `source/InteriorMarkedLineTarget.lean`, a byte-for-byte copy of the spec (sha256 `f42df4a6…c0bb8`). It was
frozen (`TARGET_FREEZE.sha256`, commit `5b8ea5cb6`) before any proof. Rebuilt here as `InteriorMarkedLineTarget-001`,
its `.olean` (`7978d32e…`) and log (`4949ad38…`) hashes equal the spec packet's own receipt.

The gate `AuditInteriorLine-001` passes:
- 89 owned declarations: `InteriorMarkedLineTarget` 2 and `InteriorLine` 87, including generated details;
- every one is std3, with no axioms and nothing unsafe, partial or implementedBy;
- the frozen types are exact, and the origin of every consumed original declaration is checked;
- the TRANSITIVE dependency closure of both proofs (83186 constants) contains none of `depthTwoLoop_null`,
  `child_lineLoop_null`, `longitudeAt`, `longitudeNull_holds`, `lemma41_meridian_filling`, `wLoop_null_base` or
  `torusPi1Zero_holds`;
- two literal raw consumers pass:
  - `exact_raw_cut_start`: one open `W` with the `C^∞` interior atlas and a marked chart. Its source contains the
    annulus, its values are `innerOpenPoint`, and on unit pairs it is `innerTorPoint`;
  - `exact_raw_child_line`: the expanded sign `-(if sign then -1 else 1) · k`, with the homotopy into the SAME `W`.

## Proofs

**Cut start.**
- `saMarkedChart_apply` (via `gMap_markFwd`): the marked chart's value at `p` is `innerOpenPoint (annulusMark p)`.
- `innerOpenPoint_unit`: at unit pairs `annulusMark` reads the angles (`dir_circle`) and zero radial parameters, which
  is the SAME `innerTorPoint`.
- `cutMap` is continuous through the chart's `contMDiffOn`.

**Signed child line nullity**, for the child `u = (T.children 1).symm ⟨v, j⟩` (`T.children 1` is an equivalence):
1. **SDR push at `1/8`** (`pushedTransport`). The block-level points of the ORIGINAL `childTransport` are pushed by the
   ORIGINAL `FiniteKinkRetraction.homotopyFun` at time `1/8`. `transport_good`, `block_ne_outerMark` and `track_props`
   put them off the core and off the physical boundary, hence in the depth-one interior of `saSet T v`.
2. **Exact radii** (`push_circlePatch`): `C = 2`, and the coefficients at `(1/8, 3/16)` are `0` and `2/3`. So the
   face torus becomes the explicit torus `torAt 0` of radii `(7/64, 23/128)`, with the original angles. Via
   `childTransport_zero/one`, the pushed endpoints are its line loops of slopes `(ε, 0)` and `(0, 1)`.
3. **Basepoint track.** The pushed track is the end of the SDR cylinder (times `ρ/8`) of the ORIGINAL attaching
   longitude (`childTransport_track`).
   - At `ρ = 0` it is the corrected child longitude `depthTwoLoop`, via `seam_one`, in `saSet` via `seam_mem_saSet`
     (normal norm `meridianRadius`).
   - For `ρ > 0` it is a depth-one interior point.

   Its zero edge is contracted by the proved working-space `depthTwoContractionInSeam_holds` (`trackLoop_null`).
4. **Torus algebra** `lineLoop_null` with codomain `saSet T v`, keeping that basepoint-track cylinder.
5. **Radial interpolation** (`radialTorus`): `rad r = 23/128 + r/128` with the first radius `7/64` fixed. It stays in
   the original local piece, in the physical interior (`7/64 < 1/8`), and off both core axes. It ends on the ORIGINAL
   `innerTorPoint`, radii `(7/64, 24/128)` (`torAt_one`), with every `α`, `β`, `k` unchanged.

No depth-zero homotopy and no old complement-valued null homotopy is consumed (transitive gate check).

## True remaining topological obligations (nothing below is claimed)

1. **`originalMarkedCutNullityGoal` (OPEN).** The marked cut has slope `(1, 0)`. The proved relation is the child
   slope `±(-ε, 1)`, which gives `Z^ε ≃ W` after based identifications. Deducing that `Z` is null needs, in addition, a
   genuine SAME-`W` null homotopy of the `W`-meridian, the analogue of `wLoop_null_base`. The old one goes through
   `lemma41_meridian_filling` and depth-zero `LongitudeNull.longitudeAt`. `saSet T v` has depth-one and depth-two
   interiors and their seams, but no depth-zero route.
2. **`nativeCutNullityGoal` (OPEN).** Once 1 is supplied, the native cap consumes it through the existing adapter
   (`fb91fee87`), unchanged.
3. Absence of depth-zero charts is NOT a non-nullity proof. No impossibility result is claimed. No full Casson, DET
   or Poincaré claim.

## Commits and receipts

| Commit | Content |
|---|---|
| `5b8ea5cb6` | Target frozen byte-for-byte; environment |
| `1d78678b6` | `InteriorLine`: both targets proved |
| `da61e95a2` | `AuditInteriorLine`: gate over 89 declarations; transitive exclusion; two raw consumers |
| this commit | This report and `MANIFEST.json` (sha256 bindings of sources, objects, logs, receipts, environment) |

| Receipt | Exit | Notes |
|---|---|---|
| `InteriorMarkedLineTarget-001` | 0 | Frozen target; olean and log equal the spec packet receipt. |
| `InteriorLine-001` | 0 | Both targets. |
| `AuditInteriorLine-001` | 0 | Prints the following: `ORIGINAL_CUT_STARTS_AND_INTERIOR_CHILD_LINE_NULLITY_PROVED_EXACT_FROZEN_TYPES`, `NO_DEPTH_ZERO_OR_COMPLEMENT_VALUED_NULLITY_IN_TRANSITIVE_CLOSURE`, `ORIGINAL_MARKED_CUT_NULLITY_AND_NATIVE_CUT_NULLITY_GOALS_OPEN_NOT_CLAIMED`, `INTERIOR_LINE_ALL_OWNED_STD3_SAFETY_PASS` and `INTERIOR_LINE_EXACT_RAW_CONSUMERS_PASS`. |

All builds use official Lean 4.35.0 through `environment/build.py`, under the self-watchdog. The `LEAN_PATH` is this
scope's objects followed by the `actual_seam_working_nullity` path verbatim, read-only, with no dependency rebuild.
Development used scratch probes with the same binary and `LEAN_PATH`, which produced no receipts. The probe failures
were:
- statement-level instance scoping of `saMarkedChart`;
- the ambiguous `gap_val` name;
- an auxiliary module-lookup probe without a time limit, stopped by hand.

None changed any mathematics.
