# Actual entire two-kink homotopy type

`TwoKinkHomotopyType.lean` composes the actual whole-space strong deformation
retraction with the independently constructed core-to-pinched-interval homotopy
equivalence. The inverse sends every quotient representative to the actual core
disk on its real interval. Both assertions are proved, with no added hypotheses
beyond the two freely chosen plumbing signs.

The author gate uses official Lean 4.35.0, compiles the complete source, queries
both public declarations, and checks the frozen dependency hashes. This is a
homotopy-type statement; it does not assert a regular-neighborhood classification,
preferred framing, Casson-handle standardness, or the original Poincare theorem.
