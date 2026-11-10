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

## I5c. Step 1: the decomposition space and the approximation (`idealStepOne_holds`)

**Proved**: `pieceQuotient_holds : pieceQuotientTarget` (general topology, namespace `Poincare4D.PieceQuotient`) and
`idealStepOne_holds : idealStepOneTarget`. Both targets were reviewed by an independent agent before any proof was
officially compiled (`REVIEW-I5C-20261110.md`, PASS_WITH_SCOPE); two minor findings changed the targets (revision 2,
`f2dcc1956`; the revision 1 hashes are kept in `TARGET_FREEZE.rev1.sha256`).

### Statements

*Piece systems.* Index sets `S n` and pieces `K a`: at every depth finitely many compact connected pairwise disjoint
pieces, each piece of the next depth in a piece of the present depth. A quotient map of the piece system
(`IsPieceQuotient`) is a continuous closed surjection with `π x = π y` exactly if `x = y` or `x`, `y` lie in one
piece at every depth. For every piece system in a metric space:

1. a quotient map onto a metric space exists;
2. for every quotient map `π` onto a metric space: the stages are a defining sequence (`DefiningSequenceData`); the
   fibre of a point of the intersection of the stages is its component there, other fibres are points; `π` is a
   quotient map of every other piece system with the same intersection of the stages; and if the stages shrink
   relative to `A` (`ShrinksInside`), then for every `m` and `ε > 0` there is a homeomorphism onto the quotient
   within `ε` of `π` which agrees with `π` off the stage of depth `m` and on `A`.

*Step 1.* `IsStepOneMap P π`: `π` is a quotient map of the pieces of the path design `P` (Freedman's `α₁`). For
every path design: a Step 1 map onto a metric space exists; and for every Step 1 map `π : Ambient → Q`: the stages
`stage4 P` are a defining sequence; the fibres are the components of `⋂ₙ stage4 P n` (the elements of Wh) and points;
for every `m` and `ε > 0` there is a homeomorphism `Ambient ≃ₜ Q` within `ε` of `π` which agrees with `π` off
`stage4 P m`. This is "`α₁` is ABH" (Freedman p. 427, Step 1), with compact support in any stage.

### Proof

- `PieceQuotient.lean` repeats the October proofs of the design quotient for an abstract piece system:
  `definingSequenceData_of_pieceSystem` (smallness by a sequence argument in the compact stage of depth 0);
  the quotient as the range of the product of the finite collapses of all depths (`exists_finiteCollapse`), closed
  by the metric lower bound of the depth-0 collapse (`isClosedMap_of_modulus`); `fibre_eq_component` with
  `isPreconnected_iInter_nat` (a decreasing intersection of compact connected sets is connected; not in this
  Mathlib); the approximation from `nearHomeomorphismRel_restrictPiece` for the stages from depth `m` on, glued
  along the stage of depth `m` by `exists_homeomorph_glue_rel`.
- `IdealStepOne.lean`: the pieces `piece4 e p`, `p ∈ P e`, are a piece system (I5a); the stages shrink (I5b).

## I5d. The elements of Wh, the disks and the holes (`idealWhDisks_holds`)

**Proved**: `idealWhDisks_holds : idealWhDisksTarget`. Target frozen in `f2dcc1956` before the proof. This leaf
answers finding 3 of the review of the P5 chain: `idealDiskLimit_holds` speaks about the sets `limitSet t sel`, which
are decomposition elements only when `t` is no gap endpoint.

For every path design: (1) two points of one element have the same height; (2) an element which meets the closed
hole of `(u, q)`, `q ∈ P u`, lies in it. For every disk family whose tolerance is smaller than the gap widths (no
empty paths): (3) a point of all stages whose height lies in a closed gap is on no disk; (4) two points of one
element which both lie on disks are equal. Items (3), (4) are Freedman's §6 (3)–(4) for all elements of Wh,
including those at gap endpoints (which lie in the faces of the closed holes and meet no disk).

Proof: the pieces through a point form a chain, nested in word and path (`chain_step`, `exists_chain`); the padded
cells of the chain have length `(6/5)(1/3)^n` (`same_height`); a height in the closed gap of `u` forces the word of
depth `|u|` to be `u` (`chain_word`), so the point is in the closed hole of its tube, which the other disks miss and
the own disk meets only in its boundary longitude at the gap centre (`no_disk_at_gap`, from `idealDiskHoles_holds`);
otherwise the height is on the words of the chain at every depth and the element lies in a `limitSet`
(`one_disk_point`, from `idealDiskLimit_holds`).

### Receipts (I5c, I5d)

| Module | Official | Result |
|---|---|---|
| `PieceQuotientTarget` | `-001` (revision 1), `-002` (revision 2) | exit 0 |
| `IdealStepOneTarget` | `-001` (revision 1), `-002` (revision 2) | exit 0 |
| `IdealWhDisksTarget` | `-001` | exit 0 |
| `PieceQuotient` | `-001` | exit 0, no warning |
| `AuditPieceQuotient` | `-001` | exit 0: exact frozen type; 67 owned declarations safe, standard axioms; pinned names; consumption checks |
| `IdealStepOne` | `-001` | exit 0, no warning |
| `AuditIdealStepOne` | `-001` | exit 0: exact frozen type; 13 owned declarations; pinned names; consumption; axioms of `pieceQuotient_holds`, I5a, I5b re-checked |
| `IdealWhDisks` | `-001` | exit 0, no warning |
| `AuditIdealWhDisks` | `-001` | exit 0: exact frozen type; 17 owned declarations; pinned names; consumption; axioms of the limit, holes and stages theorems re-checked |

Probe runs (not evidence) `007`–`026` are kept in `dev/probe-runs/`; `007` (a lemma name check) and `016` (an unused
hypothesis) had findings, the others passed.

Not claimed: control relative to the disks (Lemma 8.1), flatness of the images of the disks in the decomposition
space, Steps 2–3, Theorem 8.1, the comparison with the tubes of an actual Casson handle, standardness, DET,
Poincaré. The original theorem is INCOMPLETE.
