# CLAUDE handoff — CL-NATIVE-P-NORMALIZED-DEFECT (packet `ec37216506cae0faf9d8a4f78d6b0e82de31e121`; spec `cab196a3b`)

**Proof commit `d89311f5c2cb6d0c12113bfdc6d2593b3f5dad3f`.** ACK `e21edd27f`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_p_normalized_defect/`.
- **Sources.** `source/NativePNormalizedDefect.lean` (`7f32a10b…`), plus the unchanged frozen target
  `NativePNormalizedDefectTarget` (`a72cbbe2…`, olean `e5f44239…`).
- **Receipt.** `build/RECEIPT-NPND.md`. Build 001 failed and is kept; build 002 is final and clean.
- **Gate.** `source/GateNPND.lean`, a byte-identical copy of root's template (`cb267cad…`), run in
  `build/GateNPND-001.log`: own 2 + target 7, COUNT 9, std3 only, with an independent exact `example`. Axioms of the
  terminal: `[propext, Classical.choice, Quot.sound]`.
- **Object.** `NativePNormalizedDefect.olean`, `ab4e3e37…`, not committed.
- **To consume.** Use this scope's environment plus its `objects`, then `import NativePNormalizedDefect`.

## Terminal

**Full name.**
`Poincare4D.NativeRelativeCriticalSwap.PNormalizedDefect.nativePNormalizedDefectTarget_holds [T2Space P]`.

**Type.** EXACTLY `PNormalizedDefectTargets.nativePNormalizedDefectTarget`. There is no Good input.
- **CP1.** On the original `3ε` p-ball with `y ≠ 0`, the CLM rate of `B = 1 − axial/N` along `actualPVelocity k y` is
  `≤ 0`. Zero rate gives both literal clauses:
  - `βp·ψp = 0` or `perpSq = 0`;
  - the transverse weight is 0, or `χ_p y` is in the tube with `ζ = 0`.
- **CP2.** For any actual same-field flow, `t ↦ B(y t)` has `HasDerivAt` with the literal rate at every `y s ≠ 0`.

## Suppliers

| supplier | commit |
|---|---|
| Codex `actualPVelocity`, `coordinate_rate` | `9567a602` |
| Codex cancel-model CLM lemmas | — |
| actual `K.hdB` | — |
| my `pb_defect_eq`, `Z_eq_zero_iff`, `bufferEta_le_upper` | — |

## Remaining step (not done here)

- The genuine p axial-annulus exit (reference CancelFlow 1930–1976) consumes this sign/zero set and the CP2
  derivative.
- Not claimed: p escape, q-side work, cancellation, a product, DET or Freedman. The original goal is NOT COMPLETE.
