# CX101-GRID-INCOMING — Codex assembly work contract

Owner: Codex; delegated internal engineer `geometry_replacement`.
Status: Author PASS; nonauthor Codex review now PASS; reciprocal acceptance separate.

Write scope: `research/git_codex/cubical_grid_incoming/` only; reviewers use the separate `_peer/` directory. All previous frozen mathematical sources and caches stay read-only.

Mathematical source: Lashof local-to-global relative cubical handle lifting, pp.313–316; concrete finite parameter geometry and regular-family pasting implementing CX-101. Exact source correspondence and residual hypotheses must be retained in the handoff.

Dependencies: accepted flat Contract/local-factorization infrastructure; new grid/pair/fixed-chart/time-pasting prerequisites keep their separate provisional, author or peer statuses. This contract is not mathematical acceptance.

Completion: real official435 build, native all-owned axiom/safety and source/object hashes, immutable proof commit and reciprocal review, then assembled gate. Proof Commit SHA: pending frozen-result publication. Axiom/build status is the actual package verification, not this note. Full CX101 remains unproved.

Exact author target snapshot (SHA256 0a6b6742d8b8bfb6af90b217cddf974969725026b77d7d890c17e98a2da42a78):

# Actual rectangular grid incoming overlap

Owned new implementation; all old/frozen sources read only. No Git or model calls.
Use exactly the accepted flat LashofHandleContract identity.

Time-first coordinates are `Cube(k+1)`, coordinate0=time, coordinate i.succ=spatial i.
Indices are the actual finite type `Fin(k+1)→Fin N`, with N>0. A closed cell has
`a_i ≤ N*x_i ≤ a_i+1`. Earlier means the first differing coordinate is smaller,
so this is time-layer first, then spatial coordinates in their natural order.

Main exact target:
`cell a ∩ (time-zero front ∪ union of all actual earlier closed cells) =`
`cell a ∩ (bottom-time facet ∪ union of positive-index spatial lower facets)`.
No compatible-cover or previous-overlap certificate is an input. The real
homeomorphism `(Cube k×I)≃Cube(k+1)` puts time first and transports the equation
back to the actual existing parameter space. N=1 and k=0 are included.

First differing coordinate supplies the forward lower-facet equation; an actual
index-decrement neighbor supplies its reverse. This is parameter geometry, not
an extension theorem or proof of full CX101. Finite regular-family pasting and
all later acceptance statuses remain separate.
