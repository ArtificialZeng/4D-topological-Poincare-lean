# The alpha-side design on branch-dependent trees: specification (lead, 2026-11-10)

Lead plan `integration coord/lead/LEAD_PLAN-20261110.md` §3. This note fixes the objects of leaves I4b–I6. It is a
plan, not a proof. Statuses are at the end.

## 1. Why one tree is not enough

Freedman 1982, pp. 398–402. The design is built from the tau-labelled dyadic tree `S(Q)`: an edge for every finite
ternary word `e` of zeros and twos, and for every Cantor point `c` a branch `B_c` with its own signed tree `Q_c`.
`Q_c` and `Q_c'` agree for `6(n+1)` stages when `c, c'` agree to `n` places and are otherwise unrelated: each is
whatever Theorem 5.1 produces inside a six-stage tower (Theorem 5.2, proof). The four-dimensional defining sequence is
`X_n = ⋃_e X_n^e × I(e)` with `X_n^e` the stage `6(n+1)` of the tree along `e` (p. 402).

So over the lower third and over the upper third of a cell the SAME tube contains DIFFERENT sub-tubes. The October
prototype and `ideal_clean_trace` use one `LevelTree` at all levels ("radial coherence across Cantor branches" was
always listed as not claimed). The final assembly needs the branch-dependent form, so I4b–I6 are stated for it.

## 2. Steps, paths, path designs

In the ideal one-step chart `idealStep sign k`, only `n`, `k` and the single bit `sign k` are used.

- `Step`: a valence `n`, a port `k : Fin n`, a sign bit `s`. `stepMap st = idealStep (fun _ => st.s) st.k`.
- A path is a `List Step`, outermost step first. `pathMap [] = id`, `pathMap (st :: l) = stepMap st ∘ pathMap l`.
  The tube of a path is `pathMap l '' stageT`.
- **Path design** `P : List Bool → Set (List Step)`: for every word `e` (a cell of the Cantor construction) a finite
  set of paths, the tubes over that cell, with
  - (ext) every path over `e ++ [b]` is `q ++ r` with `q` over `e` and `r ≠ []`;
  - (anti) two different paths over one word first differ at two steps with the same valence and different ports.
  Then tubes over one word are pairwise disjoint and tubes over `e ++ [b]` lie strictly inside tubes over `e`.
  A single `LevelTree` with `m` levels per stage is the special case of all vertex paths of depth `m (|e| + 1)`.

## 3. The clean trace for paths (leaf P1)

For a path `l` and `α ∈ goodAngles`: `pathMap l '' stageT` meets the meridian disk at `α + idealShift` in exactly
the meridian disks at `β + idealShift`, `β ∈ anglesFrom l.length α` (`anglesFrom (e+1) α = ⋃ b, anglesFrom e
(branch b α)`); each is a round disk by a similarity of scale `pathScale l ≤ (7/8192)^l.length`; different angles
are disjoint; a tail lies in the open disk of its head. Same proof as `idealCleanTrace_holds`, by recursion on the
list (no dependent types).

## 4. The four-dimensional design and the disks

`Ambient = Real.Angle × ℝ × ℂ` (angle, height, normal coordinate). For a word `e` put `cell e`, `closedGap e`,
`openGap e` as in the accepted Cantor modules.

- `X^e = ⋃_{p ∈ P e} tube p`; the stage `X_{|e|+1}` over `cell e` is `X^e × cell e`.
- The hole of `(e, p)`, `p ∈ P e`: `int (tube p) × openGap e`. Upper-diagonal boxes as in `WhiteheadUpperDiagonal`.
- The disk of `(e, p)`, `p = q ++ [st]`: the accepted model capsule (`spanMap`, `truncDisk 2`, `heightLift θ`) placed
  by `pathMap q ∘ O_st`, `O_st = affH ∘ rotC idealShift ∘ conjH`, the part of the step after `tubeChart`.
  - Hatch points are `tubeChart ((c_h : Angle), z)`, `‖z‖ ≤ 2` (`spanMap_hatchLow_apply`, `spanMap_hatchHigh_apply`,
    `cA = 3π/2 − 3/16`, `cB = 5π/2 − 3/16`). In the tube's own parameters they are the meridian disk at
    `α_h + idealShift` with `α_low = 15π/8`, `α_high = 7π/8`, both in `goodAngles`.
  - The low hatch exits to `gapCentre e − W`, in `cell (e ++ [false])`; the high hatch to `gapCentre e + W`, in
    `cell (e ++ [true])`.

## 5. Heights: the piece system depends on the values

A piece of depth `j` on a hatch of `(e, p)` is a trace disk of a descendant tube, with a Cantor exit value `a`. Its
sub-pieces are the traces of the tubes over the cell of depth `|e| + j + 1` that contains `a`. The stage margin
(every `y` within `4 ε` of a value avoids the closed gaps of word length `< |e| + j + 1`) puts every later value of
that piece in the same cell. So the next pieces are determined by the current values, and the recursion carries the
pieces in its state.

- `pieceTreeHeights_holds` (`piece_tree_heights`, proved) is the fixed-tree case. Its step `exists_step` is local to
  two consecutive levels and is the lemma the dependent recursion needs (leaf P4a restates it for two given levels).
- Leaf P4: for one disk, the limit height `θ`, with: the base estimates and clasp separation of
  `exists_rotated_subinduction`; exit values and gap avoidance on realized pieces; injectivity on the limit set; and
  the exact four-dimensional trace: a hatch point lies in `tube q × cell w`, `q ∈ P w`, iff it lies in the realized
  piece of `(q, w)`.

## 6. Leaves and status

| Leaf | Content | Status |
|---|---|---|
| I1 + I3 | one-tree clean trace | PROVED `cd19cb4ef` |
| I4a | heights on a fixed piece tree | PROVED `0fe790fe6` |
| P1 | clean trace for paths | PROVED `42d926ecf` (`idealPathTrace_holds`) |
| P3 | hatch pieces of a tube in the capsule plane | PROVED `a77448d3c` (`idealHatchPieces_holds`) |
| P4a | heights when the next pieces depend on the digit of the values | PROVED `aa78ec511` (`digitPieceHeights_holds`) |
| P4a′ | the same with gap margin depth `m` | PROVED `0ed6e913d` (`digitPieceMargin_holds`, scope `digit_piece_heights`) |
| P4b | one-disk heights for a relative design, with clearance one level deeper | PROVED `15be3889f` (`idealDiskHeights_holds`, scope `ideal_disk_heights`) |
| P2 | path designs: disjointness, nesting, the relative design below a tube, a non-vacuity instance | PROVED `e231e5a40` (`idealPathDesign_holds`) |
| P5 | all disks: the outer induction of §7, Freedman (1)–(4), limit elements | PROVED `66857d942` (`idealDisks_holds`); independent review PASS_WITH_SCOPE (`ideal_disk_heights/REVIEW-P5-20261110.md`) |
| I5 | Step 1: four-dimensional stages, their shrinking, the decomposition space, elements of Wh against the disks | PROVED `a06fb6282` (scope `ideal_step_one`: `idealStages_holds`, `idealStageShrink_holds`, `idealStepOne_holds`, `idealWhDisks_holds`) |
| I6a | Lemma 8.1: the image of each disk is flat in the Step 1 quotient | open; route: slice-fixing model move (scope `slice_unclasp`), stages adapted to a disk, export of the separation of realized pieces |
| I6b, I6c | Step 2, Step 3, Theorem 8.1 | open |
| I2 | comparison of a path design with actual tubes | deferred to the final assembly |

## 7. The outer induction (design for P5; a plan, not a proof)

Notation: `P` a path design, `D(e, p)` the disk of `p ∈ P e`, `p = q ++ [st]`, placed by `pathMap q ∘ O_st`; its
heights lie within `(W − gapHalfWidth e) + κ < ε + κ` of the closed gap of `e`. The relative design below `p` is
`R w = {r | p ++ r ∈ P (e ++ w)}` (P2).

Where each disk lives. The body (outside the open tube of `p`) lies in the sub-solid-torus of `st` inside the tube
of `q`; the two hatches are meridian disks of the tube of `p`. Sibling sub-solid-tori are disjoint and lie in the
interior of the parent tube.

Two disks `D(e, p)`, `D(e', p')`:

1. `e = e'`, `p ≠ p'`: by (anti) the paths first differ at two ports of one valence, so the disks lie in disjoint
   sub-solid-tori.
2. `e`, `e'` incomparable: the heights lie in disjoint cells (choose `ε + κ` smaller than the cell margin).
3. `e' = e ++ w'`, `w' = w ++ [d]`, and `p' = p ++ r'` (otherwise case 1 applies to the ancestor of `p'` in `P e`).
   `D(e', p')` lies in the interior of the tube of `p`, so it can only meet the hatches of `D(e, p)`. Let `x` be a
   hatch point of `D(e, p)` with the same space point as a point of `D(e', p')` and the same height `t`. Then `t` is
   within `ε' + κ'` of the closed gap of `e'`, so `t` is on the word `w'`, hence on `w`; and `x` lies in the tube of
   the head `r₀ ∈ R w` of `r'`. Clearance (item 4 of `idealDiskHeightsTarget`, with the gap `v = e'` of word length
   `|e| + |w| + 1`) gives `δ ≤ |t − y|` for all `y` in the closed gap of `e'`. So `ε' + κ' < δ` excludes the point.

So the parameters of `D(e', p')` are chosen after all disks of proper prefixes of `e'`: smaller than the cell margin
and than the finitely many clearances `δ` of its ancestors. No spatial argument about hatch angles is needed. The
same computation shows that no decomposition element `C × {c}` (`C` a component of the intersection of the tubes
along the branch `c`) meets two different disks; within one disk this is item 5 (injectivity on the limit set).

Holes. The closed hole of `(e', p')` is `tube p' × closedGap e'`. `D(e, p)` misses it: for `e' = e`, `p' = p` except
in the boundary longitude (items 1–3 with `w = []`); for descendants by item 3; for the others by cases 1–2.

Recursion. The family is built along the word length with a state sequence (as `seqM` in `DigitPieceMargin`): the
state at depth `n` holds `W`, `θ` and the proofs of items 1–5 for all `(e, p)` with `|e| < n`.

Not claimed anywhere above: Casson standardness, DET, Poincaré. The original theorem is INCOMPLETE.
