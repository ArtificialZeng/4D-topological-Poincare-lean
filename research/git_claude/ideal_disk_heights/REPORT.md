# Ideal design P4b: the heights of one disk of a path design (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Specification `research/git_claude/ideal_path_design/SPEC.md` §4–§5;
Freedman 1982, pp. 408–409, for one disk.

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskHeights_holds : idealDiskHeightsTarget`. Target frozen in `9a4127fe5` before the proof.

## Statement

The disk belongs to a tube over the cell of a word `e`; the last step of the tube has the sign bit `s`. The tubes
below it are a relative design `R` (`IsRelDesign`: `R w` is the finite set of relative paths over the cell
`e ++ w`; `R [] = {[]}`; (ext); (anti)). For every exit tolerance `ε > 0` and budget `κ > 0` there are `W` and a
continuous height `θ` on the capsule plane with:

1. the facts of the October prototype `exists_rotated_subinduction`: exits `gapCentre e ∓ W` are Cantor exit
   levels, `gapHalfWidth e < W < gapHalfWidth e + ε`; `|θ − (gapCentre e + boxHeight W)| ≤ κ`, with equality off the
   interiors of the two hatches; `θ` is the gap centre on the truncated boundary; clasp separation; the lift is
   injective and its image of the truncated disk is a flat 2-cell; the lifted disk misses the open box of the gap;
2. on the hatch `h` the height lies on the side `h` of the gap of `e`;
3. **gap avoidance**: a hatch point in the tube of `r ∈ R w` whose height is on the word `w` (`OnWord e w`) has its
   height in no closed gap of word length `≤ |e| + |w| + 1`;
4. **clearance**: for every `w` and every such gap one `δ > 0` keeps all those heights `δ` away from the gap;
5. **injectivity on the limit set**: `θ` is injective on the hatch points which, for every depth, lie in a tube of
   the design over a word of that length with height on that word.

Items 3 and 4 hold one level deeper than the word of the tube. That is the room the disks of the tubes over
`e ++ w ++ [d]` need: their heights are near the closed gap of `e ++ w ++ [d]`, and item 4 gives the distance by
which the present disk stays away from that gap inside the tubes over `e ++ w`.

Non-vacuity: `isRelDesign_unary` (one unary tower is a relative design).

## Proof

- Labels are a hatch and a chain of links `(digit, full relative path, angle)`. The piece of a label is the
  `hatchHomeo`-image of the hatch disk of its path at its angle (`idealHatchPieces_holds`). `diskSystem` is the
  resulting `DigitPieceSystem`: children nest in the interior of the parent, and two children are disjoint by
  different angles of one path, or by (anti) and the sibling clause.
- `digitPieceMargin_holds` with margin depth `1` runs from the base stage of the prototype (the two hatches at the
  exit levels).
- `exact_trace`: by induction on the word, a hatch point in the tube of `r ∈ R w` with height on the word `w` lies
  in a realized piece with path `r` and digits `w`. The step uses (ext), the exact hatch trace, the angle
  decomposition `anglesFrom_add` and the exactness clause of the engine.
- Clearance: the realized pieces with digits `w` form a compact set on which the limit avoids the gap.
- Injectivity: two limit points in one realized piece of depth `j` are `(7/8192)^j / 16` close, since a path over
  a word of length `j` has at least `j` steps.

## Record

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskHeightsTarget (frozen) | `-002` | 0 | empty (`-001` exit 1: a wrong namespace in an `open` line, kept) |
| IdealDiskHeights | `-001` | 0 | empty |
| AuditIdealDiskHeights | `-001` | 0 | gate and axioms output only |

Audit: 74 owned declarations std3 and safe; exact frozen type; 28 consumed names pinned to their modules; 36
consumption checks; the non-vacuity witness has an `IsRelDesign` type. Probes 001–003 archived (the proof compiled
at the first attempt).

Environment: own objects and `ideal_path_design/objects` prepended to the `digit_piece_heights` environment (the
same `ideal_clean_trace` base; no module name occurs twice among the own directories).

Not claimed: several disks, disjointness of different disks, the four-dimensional design, the decomposition,
shrinking, standardness, DET, Poincaré. Light per-leaf record; no independent review yet.
The original theorem is INCOMPLETE.

---

# Ideal design P2: path designs (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealPathDesign_holds : idealPathDesignTarget`. Target frozen in `2838bedd9` before the proof.

A path design gives every word `e` a finite set `P e` of paths with (ext) and (anti) (`IsPathDesign`). For every
path design:

- the tubes over one word are pairwise disjoint;
- two comparable paths over one word are equal;
- every path over `e ++ w` is `p ++ r` with `p ∈ P e`, `r ≠ []` when `w ≠ []`, and `p` is its only prefix in `P e`;
- for `w ≠ []` its tube lies in the open tube of that ancestor;
- `relBelow P e p = fun w => {r | p ++ r ∈ P (e ++ w)}` is a relative design for every `p ∈ P e`. So
  `idealDiskHeights_holds` applies to every tube of every path design.

Non-vacuity: `uniformDesign n₀ s₀ m` (all paths of `m (|e| + 1)` steps with valence `n₀` and sign bit `s₀`) is a
path design for `0 < m`, with nonempty levels for `0 < n₀`.

| module | receipt | exit | log |
|---|---|---|---|
| IdealPathDesignTarget (frozen) | `-001` | 0 | empty |
| IdealPathDesign | `-001` | 0 | empty |
| AuditIdealPathDesign | `-002` | 0 | gate and axioms output only (`-001` exit 0 with one unused-variable warning in the gate, removed) |

Audit: 33 owned declarations std3 and safe; exact frozen type; seven consumed names pinned; seventeen consumption
checks. Probes 004–008 archived: 005 failed on `List.finite_length_eq` (not in this environment; replaced by a
direct induction), 007 failed on a wrong module name in a pin of the gate (`stageT` lives in
`WhiteheadSpanningDiskSlice`).

Light per-leaf record; no independent review yet. The original theorem is INCOMPLETE.

---

# Ideal design P5a: the heights of all disks of a path design (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskFamily_holds : idealDiskFamilyTarget`. Target frozen in `04e12c864` before the proof.

For every path design `P` and every positive tolerance `ρ : List Bool → ℝ` there are `ε κ : List Bool → ℝ` and, for
every word `e` and path `p`, a width `W e p` and a height `θ e p` with:

1. `0 < ε e`, `0 < κ e`, `ε e + κ e ≤ ρ e`;
2. for every `p ∈ P e` the full one-disk package:
   `IsDiskHeight e (lastSign p) (relBelow P e p) (ε e) (κ e) (W e p) (θ e p)` (the predicate is literally the
   conclusion of `idealDiskHeightsTarget`; the gate checks that `exists_isDiskHeight` is that theorem);
3. **separation from the ancestors**: a hatch point of the disk of `(e, p)` in a tube below `p` over `e ++ w`, with
   height on the word `w`, has its height more than `ε e' + κ e'` away from the closed gap of `e' = e ++ w ++ [d]`,
   and that height differs from every height of every disk over `e'`;
4. every height of a disk over `e` is less than `ε e + κ e` away from the closed gap of `e`.

This is the outer induction of Freedman 1982, pp. 408–409, as a statement about heights. The disks over a word are
chosen after the disks over its proper prefixes, with `ε = κ` a quarter of a tolerance that is at most `ρ e` and at
most the clearances (item 4 of the one-disk theorem) of all disks over the proper prefixes.

Construction: `clr` and `tolv` are chosen numbers that are positive whether or not their defining property is
satisfiable, so `diskData` is a plain well-founded recursion on the word length (`WellFounded.fix`, unfolded once by
`diskData_eq`); the properties are proved afterwards without induction.

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskFamilyTarget (frozen) | `-001` | 0 | empty |
| IdealDiskFamily | `-001` | 0 | empty |
| AuditIdealDiskFamily | `-001` | 0 | gate and axioms output only |

Audit: 39 owned declarations std3 and safe; exact frozen type; eleven consumed names pinned; twenty consumption
checks, among them `diskData` on `WellFounded.fix` and `exists_isDiskHeight` on `idealDiskHeights_holds`. Probes
009–013 archived: 010 failed on a rewrite with an unreduced beta-redex and had one unused hypothesis, both fixed
in 011.

Not claimed: the four-dimensional design, disjointness of the disks as sets (it needs the spatial facts of
SPEC §7 together with items 3 and 4), the decomposition, shrinking, standardness, DET, Poincaré.
Light per-leaf record; no independent review yet. The original theorem is INCOMPLETE.

---

# Ideal design P5b-1: the placement of the capsules (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealPlacement_holds : idealPlacementTarget`. Target frozen in `b99e391f9` before the proof.

The disk of the tube `q ++ [st]` is the model capsule placed by `placeMap q st = pathMap q ∘ outer st`, where
`outer st` is the part of the step chart after the tube chart.

1. `stepMap st p = outer st (tubeChart (twistH (gaugeH st.s p)))`.
2. `placeMap q st '' coreTube st.s r = pathMap (q ++ st :: r) '' stageT`: the tubes that `idealDiskHeights_holds`
   speaks about in the capsule frame are the design tubes below `q ++ [st]`.
3. `outer st` carries the core solid torus of radius `17/64`, the model capsule and every `coreTube st.s r` into the
   sub-solid-torus `subTorus st = S¹ × closedBall (childA st.k) (childC · 17/64)`.
4. `subTorus st` lies in the open parent tube; two steps with the same valence and different ports have disjoint
   sub-solid-tori.
5. Every path map is continuous on the frame, maps the open tube into itself and is open on open subsets of it.
6. The lifted capsule disk lies over the core solid torus of radius `1/4`; the lifted placement `lift4 (placeMap q
   st)` is injective on the lift of `outer st ⁻¹' (open tube)`; a flat lifted disk is carried to a flat 2-cell
   (`IsFlatTwoCell.image_of_openOn` of the October prototype).

| module | receipt | exit | log |
|---|---|---|---|
| IdealPlacementTarget (frozen) | `-001` | 0 | empty |
| IdealPlacement | `-001` | 0 | empty |
| AuditIdealPlacement | `-001` | 0 | gate and axioms output only |

Audit: 44 owned declarations std3 and safe; exact frozen type; 21 consumed names pinned; 24 consumption checks.
Probes 014–017 archived: 015 failed on two `congrArg` elaborations and had one unused binder, fixed in 016.

Not claimed: disjointness of the placed disks, holes, nullity, the decomposition, shrinking, standardness, DET,
Poincaré. Light per-leaf record; no independent review yet. The original theorem is INCOMPLETE.

---

# Ideal design P5b-2a: the spatial facts of the placed capsules (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskSpatial_holds : idealDiskSpatialTarget`. Target frozen in `294e6ec30` before the proof.

`placeOf p = placeMap p.dropLast (lastStep p)` is the placement of the capsule of the tube `p`.

1. **Heights near a closed gap are on the word** (`onSide_of_near_gap`): a height closer to the closed gap of `e`
   than the width of that gap lies on the side `d` of the gap of `u` for every prefix `u ++ [d]` of `e`. So the
   heights of a disk over `e` (item 4 of `idealDiskFamilyTarget`, with `ρ e` below the gap width) satisfy `OnWord`
   for every way of splitting `e`.
2. For `p ≠ []`: `p = p.dropLast ++ [lastStep p]`, `lastSign p = (lastStep p).s`.
3. The capsule of `a ++ t :: u` lies in the sub-solid-torus of `t` in the frame of `a`; two paths that first differ
   at two ports of one valence have disjoint capsules.
4. A point of the capsule of `p` in the open tube of `p` is a hatch point.
5. A point of the capsule of `p` in the tube of `p ++ r` lies in `coreTube (lastSign p) r`.
6. The capsule of `p ++ r`, `r ≠ []`, lies in the open tube of `p` and in the tube of `p ++ r.dropLast`.

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskSetsTarget (frozen) | `-001` | 0 | empty |
| IdealDiskSets | `-001` | 0 | empty |
| AuditIdealDiskSets | `-001` | 0 | gate and axioms output only |

Audit: 23 owned declarations std3 and safe; exact frozen type; 22 consumed names pinned; 23 consumption checks.
Probes 018–021 archived: 019 failed because `List.eq_nil_or_concat` returns `L.concat b` (converted with
`List.concat_eq_append` in 020).

Not claimed: disjointness of the disks (next leaf: it combines items 1–6 with `idealDiskFamily_holds`), holes,
nullity, the decomposition, shrinking, standardness, DET, Poincaré. Light per-leaf record; no independent review
yet. The original theorem is INCOMPLETE.

---

# Ideal design P5b-2b: the placed disks are flat and pairwise disjoint (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskDisjoint_holds : idealDiskDisjointTarget`. Target frozen in `8f21024f1` before the proof.

Let `P` be a path design without empty paths, `ρ e` less than the width of the gap of `e`, and `(ε, κ, W, θ)` a
disk family for `ρ` (`IsDiskFamily`, the conclusions of `idealDiskFamily_holds`; `exists_isDiskFamily` restates that
theorem). With `placedDisk p θ = lift4 (placeOf p) '' (heightLift θ '' truncDisk 2)`:

1. every `placedDisk p (θ e p)`, `p ∈ P e`, is a flat 2-cell of `Ambient`;
2. `placedDisk p (θ e p)` and `placedDisk p' (θ e' p')` are disjoint whenever `(e, p) ≠ (e', p')`.

This is Freedman 1982 §6, properties (1) and (2) of the disks, for a branch-dependent design. The proof follows
SPEC §7: incomparable words by the sides of the first different digit; a non-descendant by disjoint
sub-solid-tori; a descendant by the hatch identification and the separation clause of the family.

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskDisjointTarget (frozen) | `-001` | 0 | empty |
| IdealDiskDisjoint | `-001` | 0 | empty |
| AuditIdealDiskDisjoint | `-001` | 0 | gate and axioms output only |

Audit: owned declarations std3 and safe (count in the receipt log); exact frozen type; 17 consumed names pinned;
13 consumption checks and the check that `exists_isDiskFamily` is the family theorem. Probes 022–025 archived (the
proof compiled at the first attempt; 024 had one unused binder in the gate).

Not claimed: avoidance of the holes, the limit elements (at most one point of each on the union of the disks),
nullity, the decomposition, shrinking, standardness, DET, Poincaré. Light per-leaf record; no independent review
yet. The original theorem is INCOMPLETE.

---

# Ideal design P5b-3a: the placed disks and the closed holes (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskHoles_holds : idealDiskHolesTarget`. Target frozen in `59fca53c1` before the proof.

Under the hypotheses of `idealDiskDisjointTarget`, with `closedHole e p` the tube of `p` times the closed gap of `e`
and `placedEdge p θ` the image of the truncated boundary:

1. `(e, p) ≠ (e', p')` gives `Disjoint (placedDisk p (θ e p)) (closedHole e' p')`;
2. `placedDisk p (θ e p) ∩ closedHole e p = placedEdge p (θ e p)`: a disk meets its own closed hole exactly in its
   boundary longitude;
3. the disk of a tube over `e ++ [d]` lies in the open tube of a tube over `e`, at heights closer to the closed gap
   of `e ++ [d]` than its width.

Item 1 and 2 are Freedman 1982 §6 property (1) and the shape of a type II element of §8. Item 3 replaces the
sentence "the collection of disks is null by construction": in `Ambient` the disks are long (each spans a tube all
the way round); they become small only after the Whitehead continua are collapsed, because each lies in a stage
piece one level up.

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskHolesTarget (frozen) | `-001` | 0 | empty |
| IdealDiskHoles | `-001` | 0 | empty |
| AuditIdealDiskHoles | `-001` | 0 | gate and axioms output only |

Audit: 16 owned declarations std3 and safe; exact frozen type; 20 consumed names pinned; 20 consumption checks.
Probes 026–028 archived (the proof compiled at the first attempt).

Not claimed: the limit elements (at most one point of each on the union of the disks), the decomposition,
shrinking, standardness, DET, Poincaré. Light per-leaf record; no independent review yet.
The original theorem is INCOMPLETE.

---

# Ideal design P5b-3b: the limit elements meet the disks in at most one point (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskLimit_holds : idealDiskLimitTarget`. Target frozen in `3baaee43a` before the proof.

A height `t` is on a word `e` when it lies on the side of every digit of `e`. For a choice `sel` of tubes,
`limitSet t sel` is the set of points at the height `t` whose space point lies in the tube `sel e` for every word
`e` that `t` is on.

Under the hypotheses of `idealDiskDisjointTarget`: if `t` is on words of every length, `sel e ∈ P e` on the chain
of `t`, and `sel e` is a prefix of `sel (e ++ [d])` along the chain, then `limitSet t sel` meets the union of ALL
placed disks in at most one point.

This is Freedman 1982 §6, properties (3) and (4): no disk meets a component of the limit set twice, and no
component meets two disks. Together with `idealDiskDisjoint_holds` and `idealDiskHoles_holds` the four properties
of the disks of §6 hold for every path design without empty paths and every disk family with tolerance below the
gap widths; such families exist (`idealDiskFamily_holds`).

| module | receipt | exit | log |
|---|---|---|---|
| IdealDiskLimitTarget (frozen) | `-002` | 0 | empty (`-001` exit 1: `π` is a reserved token and cannot be a binder name; renamed `sel`) |
| IdealDiskLimit | `-001` | 0 | empty |
| AuditIdealDiskLimit | `-001` | 0 | gate and axioms output only |

Audit: 13 owned declarations std3 and safe; exact frozen type; 13 consumed names pinned; 13 consumption checks.
Probes 029–032 archived (the proof compiled at the first attempt).

Not claimed: that every component of the limit set of the four-dimensional design lies in some `limitSet t sel`
(a statement about the design), the decomposition, shrinking, standardness, DET, Poincaré. Light per-leaf record;
no independent review yet. The original theorem is INCOMPLETE.

---

# Ideal design P5: the disks of a path design, capstone (2026-11-10)

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDisks_holds : idealDisksTarget`. Target frozen in `5f76cd926` before the proof.

One existence statement for Freedman 1982 §6 on a design whose tubes depend on the Cantor branch:

1. For every path design `P` without empty paths there is a disk family for the tolerance "half the gap width"
   (`IsDiskFamily`) such that every placed disk is a flat 2-cell; placed disks of different indices are disjoint;
   a placed disk misses the closed hole of every other index and meets its own closed hole exactly in its boundary
   longitude; the disk of a tube over `e ++ [d]` lies in the open tube of a tube over `e`; every limit set meets
   the union of all placed disks in at most one point.
2. Instance: `uniformDesign n₀ s₀ m` with `0 < m`, `0 < n₀` is a path design without empty paths and with nonempty
   levels.

The proof only combines `exists_isDiskFamily`, `idealDiskDisjoint_holds`, `idealDiskHoles_holds` and
`idealDiskLimit_holds` on one family.

| module | receipt | exit | log |
|---|---|---|---|
| IdealDisksTarget (frozen) | `-001` | 0 | empty |
| IdealDisks | `-001` | 0 | empty |
| AuditIdealDisks | `-001` | 0 | gate and axioms output only |

Audit: 5 owned declarations std3 and safe; exact frozen type; 15 consumed theorems of the chain pinned to their
modules; 7 consumption checks; the nine theorems of the chain below the capstone re-checked for the three
standard axioms (`idealCleanTrace_holds`, `idealPathTrace_holds`, `idealHatchPieces_holds`,
`digitPieceMargin_holds`, `idealDiskHeights_holds`, `idealPathDesign_holds`, `idealDiskFamily_holds`,
`idealPlacement_holds`, `idealDiskSpatial_holds`). Probes 033–035 archived (compiled at the first attempt).

This closes leaf P5 of the lead plan. It is a milestone: an independent fresh-context review of the chain is due
before anything consumes it.

Not claimed: the decomposition of the standard handle, Theorem 7.4, Lemma 8.1, Theorem 8.1, the comparison with
the actual Casson tubes, the `β` side, standardness, DET, Poincaré. The original theorem is INCOMPLETE.
