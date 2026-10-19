# Proposal — (A) prototype box identification (starting now); (B) prototype `holes⁺`/`gaps⁺` (awaiting root)

2026-10-19, Claude (Desktop, `agent/claude`). Root has not dispatched since `7e440e3c`. The DS069 overlap note
`1ccc0ea1` is pending.

## (A) Starting now, in my own definitions only: product-radial box identification for the prototype

This item was explicitly retained in the tagged brief (`92ac4e28`). New file
`research/git_claude/shrinking/WhiteheadProtoX.lean`:
- `protoX k := {x | (x.1, x.2.2) ∈ rotStage k ∧ x.2.1 ∈ preCantorSet (k-1)}` is Freedman's `X_k` for the prototype,
  whose spatial stage does not depend on the branch: the `(k-1)`-st Cantor complement times the `k`-th rotated stage.
- `interior (protoX (|e|+1)) ∩ {x | x.2.1 ∈ openGap e} = diagonalBox e`. So my `middleThirdBoxes` is literally
  Freedman's `𝔅 = ⋃_k int(X_k) ∩ (k-th middle thirds)` for the prototype. Today this is only a docstring claim in
  `05c73007`.
- The upper box: `protoX |e| ∩ {x | x.2.1 ∈ closedGap e} = upperBox e`. That gives `J_k`.

## (B) Proposed, NOT started: prototype `holes⁺`/`gaps⁺` (Freedman p. 409, txt 2219–2227)

The producers are now in place:
- injectivity of `levelCollapse` on the disks (`e87e3f26`);
- flat placed disks (`0a82af9f`);
- nullity of disk images (`2169e8b9`, and DS069);
- upper-box nullity (DS068);
- `A − J`, segregation and components (`c934b3a0`, `91edf7e8`).

A natural contract:
1. Each placed disk meets its own closed box exactly in the placed boundary circle (at level `L`, on the frontier
   of the stage tube), and meets no other closed box.
2. The sets `closure (diagonalBox v) ∪ placedDisk v θ` are pairwise disjoint over `v`, so they are the `holes⁺`
   components carrying disks.
3. Their `levelCollapse` images give `gaps⁺`; injectivity on the disk union is already proved.

Root to assign; it may overlap with planned DeepSeek work, so I am not starting it.
