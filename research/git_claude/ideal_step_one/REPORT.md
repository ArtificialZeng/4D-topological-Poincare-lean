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

## I5b. The stages shrink (`idealStageShrink_holds`)

**Proved**: `idealStageShrink_holds : idealStageShrinkTarget`, i.e. for every path design `P`
`ShrinksInside (stage4 P) ∅` (library definition, module `DefiningSequence`): for every stage `i` and `ε > 0` there
are a later stage `j` and a homeomorphism of the ambient space, the identity off `stage4 P i`, keeping every point of
`stage4 P i` in its component, which makes every component of `stage4 P j` smaller than `ε`. This is the geometric
input of Freedman's Step 1 (Theorem 7.4 Addendum D). Target frozen in `b4e889283` before the proof.

### Proof

By the library criterion `shrinksInside_of_localLevelStages` (October, `LocalLevelUnclasp`): every stage carries
finitely many pairwise disjoint charted copies of `solidTorus 1`, and every component of the next stage lies in a
charted `localTube` (the standard level tube over the levels `[-1/32, 0]`, the levels above free).

- A chart of depth `i` (`chartIdx`, `chartOf`) belongs to a word `e` of length `i`, a digit `d`, a tube `p ∈ P e`
  and the first step `st` of a tube below `p` over `e ++ [d]`. The index set is finite (`finite_chartIdx`).
- Spatial part: `placeChart p st`, the placement `pathMap p ∘ outer st` as an open partial homeomorphism
  (`pathChart`, source contains the open tube). The unit disc goes onto the disc of the port of `st`
  (`outer_unit_mem_openT`); the tube of `p ++ st :: r` is the image of a subset of the standard level tube
  (`stepMap_eq`, `tubeChart_mem_levelTube`).
- Height part: `winH A B`, a piecewise linear homeomorphism of the line with slope `32 (B - A)` on `[-1/32, 0]`
  and `1/256` of that outside (`squeezeH`, explicit inverse). It carries `[-1/32, 0]` onto `[A, B]`, the padded cell
  of `e ++ [d]` (`winH_surj`), and `[-1, 1]` into `[A - (B-A)/8, B + (B-A)/8]` (`winH_bounds`), which lies in the
  padded cell of `e`; the windows of the two digits are disjoint (`win_arith`, `win_sep`). An affine map cannot do
  this: the cell of `e ++ [d]` has a third of the length of the cell of `e`, the model needs the ratio `1/64`.
- Disjointness of two charts (`chartOf_disjoint`): different `(e, p)` by I5a; different digits by the windows;
  different first steps by (anti): they have one valence and different ports (`first_step_anti`), and the discs of
  different ports are disjoint (`outer_unit_ne`), with `pathMap_injOn`.
- Components (`piece_subset_chart`): by I5a the component of a point of the next stage lies in its piece
  `(e ++ [d], p ++ st :: r)`, which lies in the charted local tube of `(e, d, p, st)`.

### Receipts

| Module | Official | Result |
|---|---|---|
| `IdealStageShrinkTarget` | `-001` | exit 0 |
| `IdealStageShrink` | `-001` | exit 0, no warning |
| `AuditIdealStageShrink` | `-001` | exit 0: exact frozen type; 79 owned declarations, each safe and on the three standard axioms; pinned consumed names; consumption checks; axioms of the library criterion and of I5a re-checked |

Probe runs (not evidence): `005` failed (one `ring` step with an inverse of a sum), `006` passed.

Not claimed: the decomposition space and its quotient map (I5c), control relative to the disks (Lemma 8.1), Steps 2–3,
Theorem 8.1, standardness, DET, Poincaré. The original theorem is INCOMPLETE.
