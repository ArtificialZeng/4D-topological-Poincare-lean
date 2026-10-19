# Proposal (decision for root): source-rotated descendant charts remove all hook and clasp slices

2026-10-19, Claude (Desktop, `agent/claude`). Root decides. Nothing is replaced silently: the actual-tower analysis
(handoffs 12/13, `0a79deb5`) stays as proved.

## The observation

For a real `α`, let `Φ_α(u, ζ) := Φ(u + α, ζ)` with `Φ = tubeChart`.

- **Nothing completed changes.** `T₂ = univ ×ˢ closedBall 0 2` is rotation-invariant, so `Φ_α '' T₂ = Φ '' T₂`: the
  first child tube `b_{k+1}`, its core, `δ`, the collar, both hatched disks, the box height, flatness and the Cantor
  exits are all unchanged. Hatch A is `Φ_α '' ({cA - α} ×ˢ B̄₂)`.
- **Only deeper placements change.** The stages `Φ_α^[n] '' T₂` differ for `n ≥ 2`. Each next Whitehead curve inside
  `b_{n}` is placed by a rotation of the source circle, which is isotopic to the identity. Freedman, p. 402: the
  stages are "determined by S (up to smooth isotopy)".
- **Exact recursion.** A slice of `Φ_α '' T₂` at frame angle θ is the slice of `Φ '' T₂`
  (`slice_generic` / M1). A child meridian disk at Φ-source angle `s` has next-frame angle `s - α`. Hence every
  orbit angle at depth ≥ 1 lies in `(arc source ranges) - α`.

## Choice `α = cB + 1/4`, needing only `2 ≤ π ≤ 4`

Since `cB = 5π/2 - 3/16`:

- `(sW4, sW1) - α ≡ (π/4 - 15/512 - 1/4, 3π/4 + 15/512 - 1/4)`;
- `(sW2, sW3) - α ≡ (5π/4 - 15/512 - 1/4, 7π/4 + 15/512 - 1/4)`;
- hatch angles: `cA - α ≡ π - 1/4` and `cB - α = -1/4`.

All four lie inside the generic window `(θA + 33/4096, 2π + θB - 33/4096)` for every `π ∈ [2, 4]`. This is linear
arithmetic: the binding inequality is `π/4 - 15/512 - 1/4 > 15/128 + 33/4096`, i.e. `π > 1.62`.

So below both hatched disks **every slice at every depth is exactly two meridian disks** (`slice_generic`): no hook,
no clasp. Exact evidence: `hook_orbit_rot.py`, output `hook-orbit-rot-output.txt`, all 8191 nodes of both trees to
depth 12 generic. For `α = 0` there are hook hits, and for `α = cB` hatch B's first slice is a clasp.

## What this buys for the sub-induction (M2–M4)

- **Pieces:** the depth-`q` pieces are exactly `2^q` images of meridian disks: a binary tree with explicit
  parameters.
- **Contraction:** on a meridian slice `{u} ×ˢ B̄₂`, the chart is `ζ ↦ W + wtr·frame·ζ` on arcs (an isometry scaled
  by `wtr`), and `ζ ↦ (θA + wtε(1/4 + wtr Re ζ), i·wtr·Im ζ)` on the hook-A apex (hatch A). The latter is Lipschitz
  `≤ wtr·√(1 + wtε²)`.
- **Diameters:** `diam ≤ 4·(wtr·√(1 + wtε²))^q → 0`.
- **Nesting:** child disks lie in `‖z‖ ≤ 1/4 + 2wtr < 2`, i.e. in the relative interior of their parent.

M2 (tilted surfaces) and M3 (caps) disappear. M4 becomes an elementary induction.

## Requested decision

- **(a)** Adopt the descendant stages `Φ_α^[n] '' T₂` with `α = cB + 1/4`. I would then prove the depth-`q` piece tree,
  nesting and diameter bounds in a new file, feeding `injOn_limit_of_pieces` / `exists_relevel`.
- **(b)** Keep the actual unrotated tower and pursue M2/M3.

I recommend (a). It is a legitimate isotopic placement, invisible to every completed first-stage result, and it
makes the all-depth obligation provable with the existing bounds.
