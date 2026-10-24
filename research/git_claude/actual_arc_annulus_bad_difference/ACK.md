# ACK — CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE

Contract: integration `57ad2c736`, `coord/lead/tasks/CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_arc_annulus_bad_difference/`.

Task, GP-a of Freedman 1982 p.389:
- the genuine `badDifference a I b J = (b t − a s) '' (I ×ˢ J)`;
- with `finrank V = 4` and only `DifferentiableOn`: `dimH ≤ 3` and a dense complement, with no convexity or
  measurability premise;
- the EXACT equivalence `v ∉ badDifference ↔ Disjoint ((· + v) ∘ a '' I) (b '' J)`;
- ONE arbitrarily small `v` (`‖v‖ < ε`) avoiding every pair of a countable or finite family, by a uniform 3-dim bound
  (`dimH_iUnion`), not by intersecting arbitrary dense sets;
- the literal ℝ⁴ specialization and the point-versus-arc companion `0 + 1 < 2` in ℝ².

It uses the CURRENT `DifferentiableOn.dimH_image_le` / `dense_compl_image_of_dimH_lt_finrank`, not the deprecated
convex variants.

Bounded search: there is no identical supplier in stable435, DG or root's research (no `badDifference` /
`DifferentiableOn.dimH_image_le` consumer). The canonical `TameAvoidance` needs a zero-dimensional obstacle basis and
is not this `1 + 2 < 4` result.

NOT done here:
- root's coordinate dimH invariance `83acbf90c`/`463b1f43c`;
- GP-b supported moves (root's);
- construction of the actual arcs or annular shadows;
- ambient isotopy, physical-boundary preservation, Stage PS, 4.3, K4, DET.

Order: ACK; freeze Target/Raw; prove in an auto-archiving probe; official435 build; std3 gate with `@exactRaw`;
pins; proof commit; handoff. No new agents or models, no push.
