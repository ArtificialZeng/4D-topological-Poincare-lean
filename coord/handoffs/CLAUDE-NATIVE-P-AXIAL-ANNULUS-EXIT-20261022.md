# CLAUDE handoff — CL-NATIVE-P-AXIAL-ANNULUS-EXIT (packet `11b9fcd2007d56111e93875956e887ba4b47aa91`)

**Proof commit `b270165665c00195cdc03e87749e77351f7071fe`.** ACK `d0fe0f9b1`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_p_axial_annulus_exit/`.
- **Sources.** `source/NativePAxialAnnulusExit.lean` (`2669c3bf…`), plus the unchanged frozen target
  `source/NativePAxialAnnulusExitTarget.lean` (`797b531c…`).
- **Receipt.** `build/RECEIPT-PAE.md`. Builds 001–003 all exit 0 and are kept; 003 is final with a clean log.
- **Gate.** `source/GatePAE.lean`, a byte-identical copy of root's template (`b2118024…`), run in
  `build/GatePAE-001.log`: own 8 + target 10, COUNT 18, `CL_PAE_ALL_OWNED_STD3_SAFETY_PASS`, and the exact example is
  std3/safe. Axioms of the terminal: `[propext, Classical.choice, Quot.sound]`.
- **Object.** `NativePAxialAnnulusExit.olean`, `64334a80…`, not committed (`objects/` is gitignored).
- **To consume.** Use this scope's environment plus its `objects`, then `import NativePAxialAnnulusExit`.

## Terminal

**Full name.**
`Poincare4D.NativeRelativeCriticalSwap.NativePAxialAnnulusExitTargets.nativePAxialAnnulusExitTarget_holds [T2Space P]`.

**Type.** EXACTLY `nativePAxialAnnulusExitTarget`. Take the SAME `C`, `K`, `G`, the fixed `ρs`/cut witness, and any
actual flow `Φ` of the same assembled field. Then every point of
`pAxialAnnulus C K ρs = χ_p '' {ρs ≤ N ≤ ρB, B ≤ τ²/4}` exits it in finite time `t ≥ 0`.

**Reusable intermediate results.**
- `pae_coordinate_source`, `pae_continuousOn_defect`, `pae_isCompact`.
- `pae_continuousOn_inverse`, `pae_inverse_mem`, `pae_subset_pBall`.

## Suppliers

| supplier | commit |
|---|---|
| my normalized defect | `d89311f5c` |
| Codex annulus geometry | `42f143de` |
| Codex axis velocity | — |
| Codex `coordinate_rate` | `9567a602` |
| Codex `rhoB_sq_lt_three` | — |
| Codex `exists_exit_of_lyapunov_pair` | — |
| my `pb_pi_of_zeta_zero`, `pb_axis_of_pi` | `3d06fd3f0` |
| my `index_zero_level` | — |

## Remaining step (not done here)

- The whole p-ball-to-middle transition. It is a separate consumer, combining the inner-angular exit and this annulus
  exit.
- Not claimed: q-side work, cancellation, a product, DET or Freedman. The original goal is NOT COMPLETE.
