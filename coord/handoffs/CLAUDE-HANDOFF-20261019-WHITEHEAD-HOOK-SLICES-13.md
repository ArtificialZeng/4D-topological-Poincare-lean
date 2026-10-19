# Handoff 13 — CL-WHITEHEAD-HOOK-SLICES continued: complete one-stage classification (M1) and no-wrap inclusion

2026-10-19, Claude (Desktop, `agent/claude`). Continues handoff 12 (`23c8e828`). Root's accepted correction is
`dac3d84f`.

Proof commit **`0a79deb5`**: `shrinking/WhiteheadHookSliceGeometry.lean`, 710 lines, sha256 `f03ef7f5…bff09a5f`,
45 theorems. Official Lean 4.35, exit 0, empty output, all on `[propext, Classical.choice, Quot.sound]`, no
`sorry`/`admit`/`axiom`. Receipt `whitehead-spanning-disk-build/RECEIPT-12.md` (revised). Same actual `tubeChart`;
no other source changed.

## Added since `cbbe60be`

- `hookDmax_lt_noWrap` (`R ≤ 2`): every relevant `0 < a ≤ dmax` lies in the no-wrap range `a < 64π`, as root
  requested. Also the `_of_le` forms of both slice equations.
- `hookA_plane_empty` / `hookB_plane_empty`: for `0 < a`, `dmax < a < 64π` the actual angle plane misses the hook
  (`tubeChart '' hookA/BSource R`). This statement is kept separate from `hookSlice_eq_empty`, which needs no bound.
- **M1: the complete classification of every constant-angle slice of `Φ '' stageT` (R = 2)**:

  | angle | slice |
  |---|---|
  | `θA + 33/4096 < θ₀ < 2π + θB - 33/4096` | exactly 2 meridian disks (`slice_generic`, `fc9cc79f`) |
  | `θB < θ₀ < θA` (clasp) | exactly 4 meridian disks (`slice_clasp`) |
  | `θ₀ = θA + wtε a`, `0 < a ≤ dmax` | 2 arc meridian disks ∪ `hookAPoint '' hookSlice 2 a` (`slice_hookA`) |
  | `θ₀ = θB - wtε a`, `0 < a ≤ dmax` | 2 arc meridian disks ∪ `hookBPoint '' hookSlice 2 a` (`slice_hookB`) |
  | `θ₀ = θA`, resp. `θB` | 2 arc meridian disks ∪ the 2 hook end disks `φ = ±π/2` (`slice_junctionA/B`) |

  Every parameter is explicit, e.g. clasp arcs at `(θ₀ + 3π - 3/4)/4`, `(θ₀ + 5π - 3/4)/4`, `(9π - 3/4 - θ₀)/4`,
  `(7π - 3/4 - θ₀)/4`.

## Remaining (unchanged from handoff 12; not claimed, not assumed)

- M2: tilted next slices. A hook-slice piece pulls back to graphs `u = cA ∓ arccos(a/d(ζ))/κH`, so the next stage
  is cut by graph surfaces rather than planes. This needs transversality and tilt propagation.
- M3: cap interiors and sizes (`arccos(dmin/dmax) ≈ 0.349` for `R = 2`, tangency at `a = dmax`).
- M4: all-depth nesting in interiors with `sup diam → 0`, the input of `injOn_limit_of_pieces` / `exists_relevel`.

The orbit witnesses remain external arithmetic only. Original Casson/DET/Poincaré remain incomplete.
