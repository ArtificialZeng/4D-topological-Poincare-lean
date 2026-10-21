# CLAUDE handoff — CL-NATIVE-PANGULAR-CONTROL (packet `6f4023661d851dd033fa48ffd3db69b816c532ca`)

**Proof commit `8894c091281426e0c4ed73eb63d75fb519def3f2`.** ACK `e2c99aec9`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_pangular_control/`.
- **Sources.** `source/NativePAngularControl.lean` (`0b19f717…`), plus the unchanged frozen target
  `NativePAngularControlTarget` (`3f81e2f8…`, olean `dbfac632…`).
- **Receipt.** `build/RECEIPT-NPAC.md`. Two builds are kept: 001 had a lint only, 002 is final and clean.
- **Gate.** `source/GateNPAC.lean`, run in `build/GateNPAC-001.log`: own 3 + target 9, COUNT 12, std3 only, with an
  independent exact `example`.
- **Object.** `NativePAngularControl.olean`, `59153483…`, not committed.
- **To consume.** Use this scope's environment plus its `objects`, then `import NativePAngularControl`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.PAngularControl.nativePAngularControlTarget_holds [T2Space P]`.

**Type.** EXACTLY `PAngularControlTargets.nativePAngularControlTarget`. For the SAME `C` and `K`, the explicit
`G : NativeGood C K …`, and `k = GoodCancelConsts.parameters C K …`, there is `ρs` such that:
- `ρA ≤ ρs < ρB`;
- `ψp ≥ 9/10` whenever `N ≤ ρs`;
- the literal `pReversalWeight k y ≤ 1/10` whenever `N(y) ≤ ρs`, or `ρs ≤ N(y) ≤ ρB` with `τ²/4 ≤ axialDefect e₁ y`.

**Reusable intermediate result.** `exists_ρs_cut`: the cutoff radius for any `0 < ρa < ρb`.

## Suppliers

| supplier | commit |
|---|---|
| my full Good `G.hζmin` | `ebb4c70ef` |
| my `LevelTransition.index_zero_level` | — |
| my `GoodWidthNumeric.bufferEta_pos_of_chart` | `6f69c38cb` |
| Codex native cancel model (`cut`, `ψp_add_plateau`) and middle field (`β_le_one`, `ψ_nonneg`) | — |

## Remaining (not done here)

- The p radial-defect rate and finite exit (reference 1650–1784) consume this.
- Codex owns the pure radial-defect derivative and middle finite exit. DeepSeek owns the q-chart derivative.
- Not claimed: p-entry, all-points escape, cancellation, a product, DET or Freedman. The original goal is NOT COMPLETE.
