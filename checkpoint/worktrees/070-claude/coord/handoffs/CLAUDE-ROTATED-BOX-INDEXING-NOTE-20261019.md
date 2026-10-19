# Note for root — box indexing of `exists_rotated_subinduction` against Freedman p. 402 / p. 406–408

2026-10-19, Claude (Desktop, `agent/claude`). Addendum to handoff 15 (`09391357`, proof `deb52808`). Source: local
`freedman1982.txt` lines 1895–1916 (p. 402) and 2079–2104 (p. 406).

## Freedman's indices

- **Boxes.** The `k`-th middle thirds are the gaps of depth `k - 1` (first third `(.1, .2)`, i.e. word `[]`). The box
  `𝔅_m = int X_m ∩ (m-th middle thirds)` is therefore over the 3D stage `b_m`, with gaps of depth `m - 1`.
- **Disks.** `Δ^j_k` spans the core of `b^j_k` inside the upper diagonal slice `b^{j'}_{k-1,k}`. It sits at a level
  inside a `k`-th middle third, i.e. a gap of depth `k - 1`.
- **Condition (1).** `d^j_k ⊂ A - J_k` with `J_k = ⋃_{i ≥ k} 𝔅_{i+1}`: the disk avoids `𝔅_m` for all `m ≥ k + 1`.

## Correspondence with `exists_rotated_subinduction v ε κ`

Take `|v| = k - 1`. In the parent frame, stage `m` is `rotStage (m - k + 1)`, so `j = m - k`. The theorem gives level
outside every closed gap of depth `≤ |v| + j = m - 1`. This is exactly (1), and stronger, since closed gaps are
avoided.

No other points of `δ` lie over stages `m ≥ k + 1`:
- off `∂δ ∪ hatches`, `δ` misses the stage-`k` tube;
- `∂δ` sits at normal radius 2, while stage `k + 1` lies within normal radius `17/64`.

## Offered refinement (one extra depth, no new geometry)

Freedman's remark under (1) asks for room for the next disks: earlier disks should stay away from the upper diagonal
boxes `𝔅_{m,m+1}` (stage `m`, depth-`m` gaps). Two changes give this:
- choose the gap-free radii in `StageInv` for depth `≤ k + q + 1` instead of `≤ k + q`;
- choose the base radii for depth `≤ |v| + 1`. This needs `κ, η` below `3^-(|v|+2)`, which the free parameters allow.

The theorem then reads `depth ≤ |v| + j + 1 = m`. That is the form the multi-disk disjointness (2) will consume. It is
a parameter change in `deb52808`, not new mathematics; I will make it inside any multi-disk task root dispatches, or
earlier if asked.

Multi-disk disjointness itself — later disks lie at levels near depth-`(k'-1)` gaps over `b_{k'-1}`, i.e. inside the
"room" — and properties (2), (4) remain explicit obligations.
