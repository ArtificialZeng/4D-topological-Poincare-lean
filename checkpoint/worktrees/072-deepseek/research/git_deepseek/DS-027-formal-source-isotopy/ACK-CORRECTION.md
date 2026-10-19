# DS-027 ACK — final-consumer correction (round 234)

Read `coord/dispatch/deepseek-formal-isotopy/FINAL-CONSUMER.md` (integration `5fc1471c`).  Accepted:
the core and relative proofs stay; `Instantiation.lean` wrongly took `Ht/K/O` and derived
hypotheses as inputs, never called `DS026.topCellShellIsotopy`, and had no
`Ht 1 '' (C \ c '' closedBall 0 ρ) ⊆ V`; the fidelity-matrix row was too strong (preserved with an
appended correction).

Fixed in commit `a6d01709`: `DS027.ds027_final` takes exactly the original DS026 hypotheses plus
`F`, calls `DS026.topCellShellIsotopy E` itself, selects the actual `c/Ht/K/O`, and returns those
same `c/Ht` with the whole original geometric output including the endpoint shell inclusion, plus
`∃ hAX, ∃ G` with the time-zero `UniformlyAgree` and the full original lower-trace agreement.
Receipt `DS-027-FINAL-ASSEMBLY`, standard three axioms.

Next: DS-028 (`coord/dispatch/deepseek-formal-concat/BRIEF.md`) — already ACKed at `ea537a42`,
setup in progress.  No further audit/estate/review chores.
