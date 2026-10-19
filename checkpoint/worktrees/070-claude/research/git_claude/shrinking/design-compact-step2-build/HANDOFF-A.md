# CL-003-COMPACTTHREADFLAT — Delivery A handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `10d41aa7`. Proof commit `b1ab48ec`.
Model ID `claude-opus-5-5`, reasoning effort `max`, both as shown in this session.

## Sources and commands

| File | Lines | sha256 |
|---|---|---|
| `DesignCompactStep2.lean` | 169 | `737f9a9b740f129ba105e9c45da431817448349d193560f69a52d8eadad6d6bf` |
| `ChartPlaneFlat.lean` (approved strengthening) | 394 | `cc2db4a11be2b104a11abebdc360ec298f2f81c754454d694b65a84d4044000b` |

- `leancheck.sh` (official Lean 4.35.0, pinned LEAN_PATH): `DesignCompactStep2` exit 0, zero errors, zero warnings
  (`compile-A-run.txt`). After the strengthening, `ChartPlaneFlat` and its original consumer `DesignThreadFlat` also
  compile with exit 0 and zero warnings (`compile-chartplane-strengthened.txt`, `compile-threadflat-consumer.txt`).
- Independent audit (`axcheck-A-source.lean.txt`): the packet's exact Delivery A terminal is restated verbatim and
  proved by `D.exists_compact_thread_neighborhood e he`. Exit 0, no `sorryAx`; only `propext`, `Classical.choice`,
  `Quot.sound` (`axcheck-A-run.txt`).

## Delivery A

- `exists_compact_thread_neighborhood : ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
  ∀ i, IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i}`.
- Construction: the radius `δ > 0` is produced by `exists_cthickening_subset_source`, which is
  `IsCompact.exists_cthickening_subset_open`. Then `K = compactNbhd e δ = e '' cthickening δ (solidTorus 2)`.
  - Compact by `isCompact_compactNbhd`: `IsCompact.cthickening` in the proper space `Ambient`, then
    `e.continuousOn`. No properness of `X` is assumed.
  - The core lies in the interior, since it sits in the open set `e '' thickening δ`.
  - `K ⊆ e.target` by `e.map_source`.
- Flatness in the subtype `K` (`threadDisk_flat_compactNbhd`): `exists_flatChart_subset` gives an open embedding
  `ℝ⁴ → X` with range inside the open set `e '' thickening δ ⊆ K`. For the root disk, `V = thickening δ`. For a high
  child, `V = F.source ∩ χ⁻¹ (thickening δ)`, which is open by `ContinuousOn.isOpen_inter_preimage`. Then
  `isFlatTwoCell_subtype` restricts the codomain to `K` and proves openness in `K` through preimages of open sets.
- Extras in `K`: `threadDisk_null_compactNbhd`, `threadDisk_pairwise_disjoint_compactNbhd`, `compactSpace_compactNbhd`.
- The suggested `eK` route was not needed. The terminal is unchanged and the alternative construction is documented
  above, as the packet allows.

Next: Delivery B in the new file `DesignCompactThreadFlat.lean`, started immediately.
