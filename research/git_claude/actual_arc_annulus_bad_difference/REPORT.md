# REPORT — CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE

Contract: integration `57ad2c736`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_arc_annulus_bad_difference/`.
Commits: ACK `634413940`, freeze `67434745d`, proof `110cc9b61`, then this report and a separate handoff.

## Result

The frozen target `Poincare4D.ActualArcAnnulusBadDifferenceNext.arcAnnulusBadDifferenceTarget` (sha `df3eb6ea`) is
PROVED: `Poincare4D.ActualArcAnnulusBadDifferenceProof.arcAnnulusBadDifferenceTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `814a5ed1`).

This is GP-a of Freedman 1982 p.389, "general position (of points and arcs in a 2-disk and arcs and annuli in a
`C_j`)". The bad difference set is `badDifference a I b J = (fun p => b p.2 − a p.1) '' (I ×ˢ J)`. The only
hypotheses are `DifferentiableOn ℝ a I` and `DifferentiableOn ℝ b J`: no convexity, measurability or
successful-avoidance premise, and the vector is never assumed.

1. **One pair, `finrank V = 4`.** `dimH (badDifference) ≤ 3` and `Dense (badDifference)ᶜ`. Exactly,
   `v ∉ badDifference ↔ Disjoint ((fun s => a s + v) '' I) (b '' J)`. The sign is `b t = a s + v`, and the whole sets
   `I` and `J` (endpoints included) are used.
2. **Countable (hence finite) families.** `dimH (⋃ pairs) ≤ 3` is a UNIFORM bound via `dimH_iUnion`. For every
   `ε > 0`, ONE `v` with `‖v‖ < ε` makes every translated arc piece miss every annulus piece. No countable
   intersection of arbitrary dense sets is used.
3. **Literal instances.** The family statement holds for `EuclideanSpace ℝ (Fin 4)` and for `ℂ × ℂ`, the physical
   coordinates of the original readouts.
4. **Companion `0 + 1 < 2`.** With `finrank V = 2`, countable points `P` and countable arc pieces:
   `p + v ∈ a '' I ↔ v ∈ pointBad p a I = (a − p) '' I`, `dimH (⋃) ≤ 1`, and one small `v` moves every point off
   every arc. The literal `EuclideanSpace ℝ (Fin 2)` case is included.

## Route

- The difference map is `DifferentiableOn` on `I ×ˢ J`, by composition with `fst`/`snd`.
- The CURRENT `DifferentiableOn.dimH_image_le` (arbitrary sets) and `dimH (I ×ˢ J) ≤ dimH univ = 3`
  (`Real.dimH_univ_eq_finrank`) give `dimH ≤ 3`.
- `dense_compl_of_dimH_lt_finrank` gives density.
- A small vector comes from `Dense.inter_open_nonempty` with `ball 0 ε`.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ArcAnnulusBadDifferenceTarget | -001 exit 0, 0 warnings | df3eb6ea | d0da4140 |
| ArcAnnulusBadDifferenceRaw | -001 exit 0, 0 warnings | 814a5ed1 | d24d6694 |
| ArcAnnulusBadDifference | -001 exit 0, 0 warnings | 3a558a13 | 59736164 |
| GateArcAnnulusBadDifference | -001 exit 0, 0 warnings | 8fd0eb36 | 94254fcf |

- Environment `3cad8ab6`: own objects, then the official435 path. Imports are Mathlib only (3 pinned modules).
- **Gate-001: ALL28** (private 0, generated 8). Every owned declaration has transitive std3 axioms. No owned axiom;
  no unsafe, partial or implementedBy declaration. Closure 34,998.
- **10 USES**, including `DifferentiableOn.dimH_image_le`, `dense_compl_of_dimH_lt_finrank`, `dimH_iUnion`,
  `Real.dimH_univ_eq_finrank` and `Dense.inter_open_nonempty`.
- The deprecated convex `ContDiffOn.dimH_image_le`, `ContDiffOn.dense_compl_image_of_dimH_lt_finrank` and
  `ContDiff.dense_compl_range_of_finrank_lt_finrank` are asserted NOT used.
- Development: 4 probe runs, one failure fixed (`PROBE_PROVENANCE.md`).
- Bounded supplier search: no identical result exists. The canonical `TameAvoidance` needs a zero-dimensional obstacle
  basis and is a different statement.

## Limits

This lemma does NOT:
- construct the actual Casson-move arcs or annular shadows;
- perform an ambient or supported isotopy (GP-b, root's, via `ApproximatesLinearOn.toHomeomorph` and bumps);
- preserve the physical boundary;
- prove Stage PS, 4.3, K4 or DET.

Root's coordinate dimH invariance (`83acbf90c`/`463b1f43c`) is not repeated. The original theorem is incomplete;
there is no completion percentage.
