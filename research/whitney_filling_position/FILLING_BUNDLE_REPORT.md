# Filling and ordinary-position bundle: author integration gate

2026-10-17. Verifier: `cell_stretching`. **Official Lean 4.35 FINAL PASS**.

All 10 new complete sources were rebuilt from an empty object prefix, then all 22 explicit public declarations were queried. Each complete source produced zero diagnostics and zero warnings. The only reported axioms are `propext`, `Classical.choice`, `Quot.sound`. All 5,713 tracked hashes, including 5,415 actual recursively resolved import-header sources, remained unchanged. No forbidden proof token, unresolved import, or author new-source object fallback was found. Actual process 53263 completed with exit 0.

This is an **author integration** check, not an independent ten-source semantic review: the verifier authored `CompactWhitneySelfPosition` and `CompactSimultaneousPosition`. Separate independent source reviews are recorded in their respective directories. This result does not prove the complete original four-dimensional theorem.

## Complete frozen source inventory

| Module | Public | SHA-256 |
|---|---:|---|
| BoundaryGermInstallation | 2 | `486d2298dc7f279305179cbebc56c25d68114f92e86d4c0cb318e8d6679dbb0f` |
| CompactWhitneySelfPosition | 2 | `b41e4e77bd1d2ad049a7237765269a52cd0fa6792a41ee10686a3b5acb2561ae` |
| CompactSimultaneousPosition | 2 | `6bfcecead59d868eb47c5180f07656bc8034ee07f3a7278849ad59f91fdc1efe` |
| RelativeCurveAvoidance | 1 | `e997e908d0ce1892df522e69176aa9ec5e5b9488d65855501e7f36011d1a30b7` |
| CompactOrdinaryPosition | 4 | `4d2d7792de26b841899b65083592451bfa270d11bc1c1bf7ab40582d069f4aa0` |
| HalfDiskSourceGeometry | 7 | `bdb2ff3d9f253f1fb9f7c2849eb158cc659a28d6c0bf2f1afc899ce705e6df5a` |
| PreClearingBoundaryCapture | 1 | `b035bb795d4779ad71555a976a4e5c28189de8a19421100cfe2ba5bb4945c338` |
| HalfDiskOrdinaryFilling | 1 | `6bd908733a8849bdea6da8693dd4dd6aef546a4c843b24a3b38cc12899f21c41` |
| StableInteriorCapture | 1 | `1ebdf439ab31b4b8f43c446931a5dcc53e76829dd8683ecf9456b6ce021bff90` |
| PreClearingStableCapture | 1 | `1906abdefb9ff3c93b75373d10bca62b724cf7e35addc8874ff7855a0b50bbcc` |

The actual build order is the table order. Every public theorem/definition/abbreviation/named instance was scanned from comment-stripped complete source with leading whitespace supported and checked against the expected census. The total is **22** (2+2+2+1+4+7+1+1+1+1). `CompactOrdinaryPosition` also has one private helper; it is included in the complete-source kernel check, rather than accidentally counted as a public theorem. The complete declaration names, kinds and line numbers are in `filling-bundle-evidence/inventory.json` and `declarations.json`. `AxiomAudit.lean` explicitly imports all ten modules.

## Actual producer scope

- BoundaryGermInstallation constructs a prescribed smooth boundary germ from boundary value agreement and then an immersed global smooth filling; it preserves the prescribed boundary model rather than assuming the original continuous filling already has that germ.
- CompactWhitneySelfPosition constructs actual relative self-position and a finite exceptional source set on any compact S. Near-diagonal control uses a genuinely constructed compact regular buffer and global derivative error, with no convexity assumption on S.
- CompactSimultaneousPosition consumes relative immersion/finite-patch construction and the new compact self-position. Its filling interface only needs initial immersion on the protected part and protected-pair self-transversality; it constructs the interior immersion, self-position and external transversality. Properness captures all possible external second-source parameters.
- RelativeCurveAvoidance and CompactOrdinaryPosition construct actual avoidance of whole countable differentiable curves and two-sided ordinary intersections on a compact core. The fourth ordinary theorem derives the mixed protected-triple condition from actual curve avoidance and the fixed protected map, rather than taking final avoidance as an input.
- HalfDiskSourceGeometry identifies the actual compact half-disk, open interior and two entire boundary curve ranges. HalfDiskOrdinaryFilling consumes the previous producers to construct one actual g with the prescribed complete boundary germ, finite self-exceptional E, external ordinarity on the chosen K, and the parameterized `g ∘ phi` finite-clearing input data. The same constructed E is transported, rather than replaced by just the two corner points.
- PreClearingBoundaryCapture applies the actual old boundary-band construction to localize old external hits in an interior compact core. StableInteriorCapture constructs nested compact/open source buffers and a positive tolerance. PreClearingStableCapture is the actual boundary-band consumer of this stability statement, using continuity of d and the closed stationary target range.

Important integration boundary: the final two capture theorems retain their real hypotheses. In particular stable future capture requires the perturbation to be small on the open interior **and exactly equal to the old map outside its constructed smaller W**. The current HalfDiskOrdinaryFilling theorem guarantees a prescribed boundary neighborhood germ and compact support inside the whole open half-disk; it does not, merely by being in this bundle, supply exact agreement outside that separately chosen W. A further same-map consumer must coordinate the permitted support/core/tolerance to combine full-interior capture with the ordinary-position output. The initial continuous filling and suitable smooth immersed injective boundary model are still inputs, and an ordinary boundary exit arc is not produced by the bundle. No ambient Whitney move or original theorem completion is inferred from module counts.

## Fresh objects and cached prerequisites

All ten author normal objects are excluded from LEAN_PATH, as are the old band and boundary-consumer normal directories. The empty `filling-bundle-evidence/objects` prefix contains the ten freshly built objects. Reused prerequisite prefixes begin with the already verified six-source parameter bundle, the independently checked cleared-boundary transfer, and the earlier complete 25-source boundary bundle. Their PASS records and every source SHA are checked before this build. Older family/reference/Mathlib objects remain cached inputs; they are not described as freshly rebuilt.

The header resolver follows the actual bare-module source search priority and records 247 reused non-package objects with their hashes. In particular the earlier band `RelativeSmoothGerm` resolves to `research/whitney_boundary_realization/RelativeSmoothGerm.lean` with cached object `research/whitney_boundary_consumer/evidence_bundle/objects/RelativeSmoothGerm.olean`, preserving the required older namespace and excluding the later homonym. Package source/config files are tracked; Mathlib's historical object files are reused, not cleaned or rebuilt.

## Reproduce and inspect

`python3 research/whitney_filling_position/verify_filling_bundle.py`

The script deliberately requires an empty target object directory to preserve evidence; use a new evidence directory for a repeated run rather than overwrite a completed certificate. Its confirmed final-source input is `filling-bundle-freeze-input.json`; the immutable environment snapshot is `filling-bundle-environment.json`. Exact commands, cwd, Lean version, all stage logs, complete inventory, per-declaration axioms, source/config/cache hashes, fresh object hashes, and final status are under `filling-bundle-evidence/`. The final aggregate frozen manifest is `filling-bundle-source-freeze.json`.

No Lean source, pre-existing environment, canonical module, synced reference source, or old cache object was edited by this integration gate.
