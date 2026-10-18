# CX112: actual differential parameter naturality

Owner: Codex root. Source proof commit:
`6eb4bcdecf721f450b5466d0cf6b459c22ed3d95`.
Distinct internal nonauthor review commit:
`1863b11763a2bf1bbd428d1a6ca894c2dbcc374a`.

Source: research/git_codex/actual_differential_naturality/ActualDifferentialNaturality.lean.
Source SHA256: 6c09e9ac5f3a701500f527d66b923d2d79368767ec6a7ca6694a5d8145ca22d0.
Mathematical source/consumer: Lashof pp298–300; parameter faces and homotopies
in the actual differential map used by disk/point comparison.

Actually construct the formal tangent representative pulled back along ANY
continuous parameter map r, retaining both physical source points. Use the
existing actual total-regular g.reparam r producer. The differential of that
family and the changed-parameter original differential have literal equal
values and a produced common open source containing the ENTIRE section.
Neither injectivity of r nor equality of chosen domains is assumed.

Both author and independent reviewer freshly compiled the entire 93-line
source on official Lean 4.35.0, zero diagnostics. ALL14 owned declarations
(4 public, 10 generated/internal) passed standard-three transitive axioms
and strict safety checks. The noninjective interval-to-Unit parameter example
consumes the full conclusion and passed its additional checks. The peer
selected 6934 exact old source/main pairs and pinned 13970 controls; old
libraries were not freshly rebuilt and prior limitations remain unchanged.

Author FINAL: 326de5a31c73fe5139a223f9725a957ca1430f713e5a9d6ec8fabbb6df942db6.
Peer FINAL: fe1c80a9ad5b09a87266754914e28c09aa444072bc3a60d7fbec152a6e04a446.

Remaining: germ quotient simplicial laws, disk/point restriction equivalences,
relative-handle comparison preserving the whole H2, and S2. These source
commits are internally peer checked, not opposite-engineer or integration
accepted. No B/Lees/DET/Poincare completion is claimed.
