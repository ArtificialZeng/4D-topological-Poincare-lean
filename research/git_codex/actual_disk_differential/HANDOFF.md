# CX-ACTUAL-DISK-DIFFERENTIAL handoff

Proof commit: `731d993df7aa91ce76bc14e865d21196ed3f8b74` on `agent/codex`.
Owner: Codex child actual_boundary_rlp. Scope: this new directory only.
Status: AUTHOR_COMPILED / SUBMITTED. Independent assembled milestone review pending.

## Exact proved conclusion

`LashofActualDiskDifferential.actual_unitDisk_differential_homotopy_equivalence`:
for a finite-dimensional real inner-product space E with finrank 4, the actual
original simplicial differential of regular spatial germs over the entire
closed unit disk has a two-sided genuine simplicial interval-homotopy inverse.
No inverse, equivalence, geometric realization, compatibility or RLP is input.
E4Instantiation.lean compiled the exact intended Euclidean four-space case.

## Why this consumes the previous milestone

The new inverse is the literal composite of formal restriction to the origin,
the actual point differential inverse, and the newly constructed actual
regular disk-point inverse. The actual differential/restriction square
commutes. New `exists_inverse_of_square` constructs both interval homotopies
using original endpoint equalities, actual pre/postcomposition, and the
already-proved Kan horn composition. It assumes Kan only of the three targets
needed by the actual compositions; existing regular/formal Kan instances
supply them in the terminal application.

Both final modules and the E4 application compiled under official Lean 4.35.0,
exit0, zero warnings. All four new public declarations have only propext,
Classical.choice, Quot.sound. Exact source, commands and records are in
`author-verification.json` and `build/`. Existing dependency banks were reused.

## Provenance

- Regular disk-point inverse: `77d2532bf15c4141d594105f271a1fa5dd60c11b`.
- Formal compact-convex restriction: `56c034beaa61a2c5ae48636056a2329b5a671bbd`.
- Actual Euclidean point comparison: `2a52830632a6a007a3a130267b8f6c261fbaa35e`.
- Actual restriction/differential square: `aea05880f799f6182ff535f4c8a332372f64afe8`.
- Existing DS030 postcomposition helper reused from `1e8fab2152cf47787be80b7b12a109adadbf2376`.
- New square diagram chase, terminal disk theorem and E4 check: Codex.

## Next precise consumer / limits

This closes the actual local absolute disk comparison. Next work should
preserve the original relative attaching trace and lift that comparison to
actual handle data, using the existing regular/formal restriction fibrations
and appropriate relative homotopy/parametric lifting. The current theorem
alone does not supply full relative handles or global smoothing S2.
Casson standardness, DET and Freedman recognition remain unproved formalization
inputs. It is not a proof of the original Poincaré target.

No public push, no other author's source edit, no shared queue changes.
