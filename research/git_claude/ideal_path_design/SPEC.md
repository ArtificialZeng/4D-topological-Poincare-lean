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
| P1 | clean trace for paths | next |
| P2 | path designs: disjointness, nesting, the special case of a level tree | open |
| P3 | hatch pieces of a tube in the capsule plane: `hatchHomeo`-images of the path trace disks | open |
| P4 | one-disk heights with value-dependent pieces; exact four-dimensional trace | open |
| P5 | all disks: Freedman (1)–(4), components of `Wh`, injectivity of the collapse on the disks, nullity (ports `WhiteheadTaggedRelevel` … `WhiteheadDiskNullity`) | open |
| I5, I6 | Step 1, Lemma 8.1, Steps 2–3, Theorem 8.1 | open |
| I2 | comparison of a path design with actual tubes | deferred to the final assembly |

Not claimed anywhere above: Casson standardness, DET, Poincaré. The original theorem is INCOMPLETE.
