# Receipt MC0 — CL-ACTUAL-MULTICHILD-FRAMED CP0: exact simultaneous statement and proved n = 1 normalization

- Root dispatch `7ae03052c`; ACK `d8b510fef`. Specification checkpoint. It is not a multi-child proof.
- Source: `research/git_claude/multichild_framed/ActualMultiChildContract.lean`, 227 lines, sha256 `770cee3257c2c1865cf037cdb8247810fe8dd0081bcc6d3b3258a4cc7f906085`.
- Build: `compile-mc.sh`. It uses the own objects in this scope plus read-only reuse of the frozen shrinking objects,
  the Codex transport and target-window objects, and the official Lean 4.35.0 library. Exit 0, empty log
  (`build/compile-MC0-Contract.txt`).
- Owned audit (`build/AuditMC0.lean.txt`): `AUDIT-MC0 owned declarations=32 nonstandard=0` (`build/audit-MC0.txt`).
  `#print axioms` for `multiChild_one_iff`, `correctedMultiChild_one_iff` and
  `framedFaceStatement_target_comp_iff`: `[propext, Classical.choice, Quot.sound]`.
- Controls (`build/ControlMC0.lean.txt`, `build/control-MC0.txt`; exit 1). All three fail semantically:
  1. The `n = 1` target is claimed to be the unscaled one-child target. The actual placement scales by `7/32`.
  2. The radial normalizer is claimed to be the identity at the target. It is `7/32` there.
  3. The block phase is claimed trivial for two children. The other kink's factor
     `innerOtherUnit 0 1 ^ phaseExponent s` remains.

## Defined (the exact contract)

- **Source.** `multiCoface sign k a := ArbitraryTree.cap sign k 0 (cofaceParam 0 a)`. At `n = 1` it equals
  `actualCoface s` by `rfl`.
- **Parent torus.** `parentOuterN p` is the whole `OuterTorus n` on `BoundarySphere n`. At `n = 1` it equals
  `parentOuter` by `rfl`.
- **Actual target.** `multiTarget sign rL rN k a` is the delivered corrected one-child target of sign `sign k` and
  gauge `(rL k, rN k)`, placed by
  `targetBlock k ∘ phaseDiskHomeomorph (innerPhaseExtension sign k)`. That is exactly the explicit part of the
  original `finitePair`'s `mappedBlock k`. No free tube placement, no added twist, and no reading off the opaque
  `localPair`.
- **Statement.** `MultiChildFramedStatement sign rL rN`: ONE `H : BoundarySphere n ≃ₜ BoundarySphere n` fixing
  every `parentOuterN p` and sending every `multiCoface sign k a` to `multiTarget sign rL rN k a`, for all `k`
  simultaneously. `CorrectedMultiChildCheckpoint` quantifies it over every finite signed parent with per-child gauges.

## Proved (the n = 1 normalization)

- `innerPhaseExtension_one`: at `n = 1` the original block phase is the empty product `1`.
- `multiTarget_one_base` and `multiTarget_one_normal`: at `n = 1` the actual target is the `7/32` radial copy.
- `radialNormalizer`: the library `normalHomeomorph` (`δ = 4`, `S = 8`, `q = 7/8`) on the base, times the
  identity. It fixes the whole parent torus and is exactly `7/32` on the coface region, since
  `‖target.1‖ ≤ 2`.
- `framedFaceStatement_target_comp_iff`: post-composing the target with a parent-fixing handle homeomorphism does
  not change the framed-face shape.
- **`multiChild_one_iff`**: `MultiChildFramedStatement (fun _ => s) (fun _ => rL) (fun _ => rN) ↔
  FramedFaceStatement (actualCoface s) (target s rL rN)`, the ORIGINAL statement with the corrected target.
  **`correctedMultiChild_one_iff`** gives the corresponding checkpoint forms.

## Not claimed

None of the following is claimed: the local interface and radius supply (CP1), the simultaneous gluing (CP2), any
`n ≥ 2` comparison, depth coherence, Thm 5.1 control, Casson standardness, DET, or Poincaré.
`FullProductExists` remains OPEN (Codex).
