# CLAUDE handoff — CL-NATIVE-CANCEL-ZETA-LOWER-BOUND (packet `8b3127d791f78627b7e73e5a8d2d3bb05b7e8f6d`)

**Proof commit `e54dcbfbcb45f5c85b87882f12f29ba064cb2781`.** ACK `f983b5b3d`; CP1/CP2 checkpoint `d465b0b6b`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED.
- **Scope.** `research/git_claude/native_cancel_zeta_lower_bound/`.
- **Sources.** `source/NativeCancelZetaLowerBound.lean` (`5bf214c6…`), plus root's byte-identical target
  (`2aeff05c…`).
- **Receipt.** `build/RECEIPT-NZLB.md`, plus every build's `.json`, `.log` and source snapshot. Failed build `-002`
  is kept.
- **Gate.** `source/GateNZLB.lean`, run in `build/GateNZLB-001.log`: own 7, spec 6, COUNT 13, std3 only, with an
  independent exact `example` and the terminal type printed.
- **Object.** `NativeCancelZetaLowerBound.olean`, `bdfb96d2…`, not committed.
- **To consume.** Put this scope's `objects`, `native_pball_nonzero/objects` and DS191's `objects` (appended last) on
  `LEAN_PATH`, then `import NativeCancelZetaLowerBound`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.CancelZetaLowerBound.nativeCancelZetaLowerBoundTarget_proof
[T2Space P]`.

**Type.** EXACTLY `NativeCancelZetaLowerBoundTargets.nativeCancelZetaLowerBoundTarget`. It gives an actual `m > 0`
with `m ≤ ‖k.middle.ζ (χ_p y)‖` on the canonical annulus, under defect `≥ τ²/4`, oriented-tube membership and
`‖ζ‖ ≤ δ'`.

**Reusable intermediate results.**
- `carrier_annulus_zeta_lower_bound`: a positive minimum on the compact carrier annulus, with no DS191 dependency.
- `annulus_level_mem`: the annulus heights lie in the carrier window.

## Suppliers

| supplier | identity | use |
|---|---|---|
| my p-ball | `3d06fd3f0` (imported) | the axis argument |
| `NativeMiddleField` | `isClosed_carrier`, `carrier_subset_orientedTube` | carrier closedness and inclusion |
| DS191 iff | DeepSeek host `5a112742f`, source `f3dddb8e…`, object `7150fcd3…` | the `←` direction only; AUTHOR_COMPILED, not independently accepted |

## Remaining premises and boundaries

- There is no new premise.
- **Next consumer.** The reference `exists_good` chooses `δ ≤ mζ/2` for `Good.hζmin`, which is root and Codex
  assembly work. The current widths are NOT claimed Good.
- Not claimed: escape of the new S, cancellation, a product, DET or Freedman. The original goal is NOT COMPLETE.
