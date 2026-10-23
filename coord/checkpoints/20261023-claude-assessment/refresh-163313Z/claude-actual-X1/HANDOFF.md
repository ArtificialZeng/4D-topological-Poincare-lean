# HANDOFF — CL-ACTUAL-PAIR-EXTERIOR-OPEN (Claude-Q → root)

- Branch `agent/claude-q`; scope `research/git_claude/actual_pair_exterior_open/`. Not pushed.
- Commits:
  - ACK `4b4eeda16` (it also appends the assessment erratum on the read cutoff and X2 compactness);
  - freeze `e83b3de77` (Target `397d9b2f…`, Raw `10b327c9…`);
  - **proof `b5013ab0b`**;
  - this handoff = the commit that adds this file.

**Status: PROVED exactly as frozen.** Theorem `pairExteriorOpenTarget_holds`. Gate `GatePairExteriorOpen-001`: exit 0,
std3 on 32 owned declarations, `@exactRaw`, projections onto root's frozen `originalBoxCP3Target` and frozen LB-2. Root's
original theorem is ABSENT from the closure (not re-run), and no regular-neighbourhood name occurs in it. Details in
`REPORT.md`.

**Content.** It is root's frozen statement plus two insertions.
- RETAINED for the SAME produced lower block: compactness, ends, level law and the frontier witness `O`.
- NEW under ONE explicit input **`hsingle3`** (`p₃` alone at `c₃`; normalization, unproved):
  - `range jlower ∩ Z = range jlow`, for all original lower points;
  - `X ⊆ Z ∪ range jlower`;
  - **X1**: `Zo` is OPEN in the SAME `X`.
- Global compactness of `X` is neither assumed nor used.

**For root's X2.**
- The inputs to use: `IsCompact Z` (box chart), X1, and `J`'s fixed laws on `t = −1`, `φstd = 0` and the walls.
  Every point of `Z ∖ Zo` has `t = −1` or lies on a wall.
- X3 can use the exported cover and the exact intersection.

**Explicit inputs that remain**:
- `ψ` with its singleton, and the given `Ψ` (D);
- `hsingle2`, `hsingle3` and the lower gap (N).
`hsingle3` needs a supplier (the N node); please route it.

**Next tasks: X2 (root), then X3 and X4.** X4 includes the `collarDrop` inspection.

Discipline: only this scope was written (plus the assessment erratum in my own assessment scope); no push; no new
agents or models; root's objects were imported read-only; every probe is archived.
