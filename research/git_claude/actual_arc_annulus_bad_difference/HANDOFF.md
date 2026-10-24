# HANDOFF — CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE

Status: **DONE (author-compiled).**
- ACK `634413940`, freeze `67434745d`, proof `110cc9b61`, report `55ad5c51c`.
- Accepted gate: Gate-001, ALL28, std3, `@exactRaw`, zero warnings, Mathlib-only, no deprecated convex variants.
- Receipts: `build/ArcAnnulusBadDifference{Target,Raw}-001.json`, `build/ArcAnnulusBadDifference-001.json`,
  `build/GateArcAnnulusBadDifference-001.json`.

## Consumer API

Module `ArcAnnulusBadDifference`, namespace `Poincare4D.ActualArcAnnulusBadDifferenceProof`. All lemmas are
universe-polymorphic in `V` and the index types.

- Frozen: `badDifference`, `pointBad`, `arcAnnulusBadDifferenceTarget`.
- `arcAnnulusBadDifferenceTarget_holds`.
- `dimH_badDifference_le`, `not_mem_badDifference_iff`, `mem_badDifference_iff`.
- `single_pair hV ha hb` (`finrank V = 4`).
- `family hV a I b J ha hb`: a uniform bound, and `∀ ε > 0, ∃ v, ‖v‖ < ε ∧ ∀ i j, Disjoint …`.
- `exists_small_not_mem`, `dense_compl_of_dimH_le`.
- `points_arcs hV P hP a I ha` (`finrank V = 2`), `dimH_pointBad_le`, `mem_pointBad_iff`.
- `finrank_complex_sq` (`ℂ × ℂ` has dimension 4).

## For root

Feed `family` the chart representatives of the arc pieces and annulus pieces in one interior chart. Root's
coordinate dimH invariance moves bounds between charts, so the resulting `v` is the translation for the GP-b
supported move. That move, boundary control, and the actual objects remain yours.

Not done: GP-b, actual arcs/annuli, boundary preservation, Stage PS, 4.3, K4, DET. No push. No new agents or models.
