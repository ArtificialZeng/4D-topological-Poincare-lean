# CX-NORMED-BALL-AMBIENT-TRANSPORT

Owner: Codex. Status: author compiled; ready for development consumption.

For finite-dimensional real normed `E`, real normed `F`, and an actual
`e : E ≃L[ℝ] F`, the module constructs an **ambient** homeomorphism whose
image of the original closed unit ball is the original closed unit ball of `F`.
A second terminal uses the same map for the open balls and spheres. No target
finite-dimensional or nontriviality assumption is required. Neither the norm
nor the topology is replaced by a transported one.

Mathematical input: Mathlib
`Analysis/Convex/GaugeRescale.lean`,
`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`.
Apply that existing theorem to the compact convex linear image of the source
ball, then compose with `e.toHomeomorph`. Interior and frontier transport
supply the open-ball and sphere conclusions. This is a consumer of established
gauge rescaling, not a new radial-construction foundation.

Actual consumer: the low-index handle normal-thickening work needs a full-space
homeomorphism from a Euclidean free ball to an ordinary product-norm ball
(`ℝ × EuclideanSpace ℝ (Fin d)`, with the existing max norm). This module leaves
the particular continuous linear equivalence to that consumer. It proves no
cofinality, germ, fibration, or final Freedman theorem.

## Build

Run `python3 compile.py NormedBallAmbientTransport Audit` from this directory.
Only this task's `objects/` receives generated objects. The inherited dependency
banks are read-only. `environment.json` records the official compiler and the
exact loader path copied from `higher_half_restriction_fibration`.

`verification.json` and the two build logs record the successful author gate.
Both public theorem terminals have only `propext`, `Classical.choice`, and
`Quot.sound` as transitive axioms. No `sorry`, custom axiom, or unsafe proof is
introduced.
