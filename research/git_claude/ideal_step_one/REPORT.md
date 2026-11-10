# Ideal design I5: Freedman §8 Step 1 for a path design (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Specification `research/git_claude/ideal_path_design/SPEC.md`;
library inventory `research/git_claude/ideal_path_design/SHRINKING_INVENTORY-20261110.md`. Freedman 1982, p. 402
(the defining sequence `X_n = ⋃_e X_n^e × I(e)`) and §8 Step 1.

Environment: own objects, then the `ideal_disk_heights` environment. Official Lean 4.35.0; axioms `propext`,
`Classical.choice`, `Quot.sound`.

## I5a. The four-dimensional stages (`idealStages_holds`)

**Proved**: `idealStages_holds : idealStagesTarget`. Target frozen in `b59c264ba` before the proof
(`TARGET_FREEZE.sha256`).

### Statement

`cellN e` is the cell of the word `e` (`[wordMap e 0, wordMap e 1]`) widened on both sides by
`cellPad |e| = (1/3)^|e| / 10`. The piece of `(e, p)` is `piece4 e p`: space point in the tube of `p`, height in
`cellN e`. `stage4 P n` is the union of the pieces of `(e, p)`, `|e| = n`, `p ∈ P e`. For every path design `P`:

1. every piece is compact and connected;
2. two pieces of one depth with different indices are disjoint;
3. the piece of `(e ++ [d], p')` lies in a piece of `(e, p)`, `p ∈ P e`;
4. the stages decrease; every stage is compact;
5. the component in `stage4 P |e|` of a point of the piece of `(e, p)` lies in that piece;
6. the closed hole of `(e, p)` lies in its piece;
7. each depth has finitely many indices.

Why padded cells: the cells of one depth are separated by gaps, so the padded cells are still pairwise disjoint
(the padding is a tenth of the cell length, the nearest gap is at least as wide as the cell), and the padding makes
the Cantor heights interior points of the height interval, which the charts of I5b need.

### Proof

- `piece4_eq`: the piece is the image of `tube p × cellN e` under the frame map `((a, z), t) ↦ (a, t, z)`. Compact
  and connected follow from the tube (`isCompact_stageT`, `isConnected_stageT`, `pathMap_continuousOn`).
- `piece4_disjoint`: for one word, (anti) (`IsPathDesign.disjoint_tubes`). For two words of one length, they first
  differ at a letter after a common head `c`; the heights lie on different sides of the gap of `c`
  (`cellN_disjoint_split`, from `gap_width`).
- `piece4_concat_subset`: (ext) and `cellN_concat_subset`.
- `component_stage4`: `connectedComponentIn_iUnion_subset` (October `DesignTree`) over the finite index subtype.

### Receipts

| Module | Official | Result |
|---|---|---|
| `IdealStagesTarget` | `-001` | exit 0 |
| `IdealStages` | `-001` | exit 0, no warning |
| `AuditIdealStages` | `-001` | exit 0: exact frozen type; 40 owned declarations, each safe and on the three standard axioms; pinned consumed names; consumption checks |

Probe runs (not evidence) are kept in `dev/probe-runs/`: `002` failed (a helper lived in a module that was not
imported; `push_neg` deprecation), `003` passed.

Not claimed: shrinking of the stages (I5b), the decomposition space (I5c), Steps 2–3, Theorem 8.1, standardness,
DET, Poincaré. The original theorem is INCOMPLETE.
