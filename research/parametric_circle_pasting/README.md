# Parametric circle pasting

`ParametricCirclePasting.lean` constructs a jointly continuous circle family from two actual interval families agreeing on both entire parameter faces. It uses the proper interval-to-circle quotient after an arbitrary product; the transverse parameter space need not be compact. Public equations identify the actual descended map on the whole interval, at zero, under postcomposition and by uniqueness.

The frozen source is `69fdb3bfc44068a293edafc14df8ac76bbdc84a2867bc7d76f2f3efbaed4d0d3`. Actual Lean 4.35.0-rc3 build: 1838 jobs, zero warnings. All 13 public axiom queries use only the standard three axioms. The separate fresh independent review is `research/parametric-circle-pasting-semantic-audit.md`.

This is a topological descent result, not an injectivity or tubular-neighborhood theorem.
