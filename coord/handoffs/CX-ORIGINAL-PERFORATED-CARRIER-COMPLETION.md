# CX-ORIGINAL-PERFORATED-CARRIER-COMPLETION

Status: AUTHOR_VERIFIED / handed off for direct downstream use.

Proof commit: `3b3e7a80ec842402807034e9e4776e3755bbd527`.
Branch: `agent/codex`. Owner: Codex boundary_consumer_packet.
Exclusive scope: `research/git_codex/original_perforated_carrier_completion/`.

## Exact completed contract

Import `OriginalPerforatedCarrierCompletion`.
Terminal: `DS057OriginalPerforatedCarrier.original_perforated_carrier`.
It is the exact original seven-conclusion DS057 contract from integration's
`coord/dispatch/deepseek-original-perforated-carrier/TypeSmoke.lean`, using the
existing imported `TopFaces` rather than redeclaring it.

The original low prefix/whole-top-cell trace equality, low-prefix/closed-hole
disjointness, exact final perforated-carrier equality, D/closed-hole disjointness,
unchanged D after open-hole deletion, literal sphere-retaining shell image,
and coverage of every original C are all proved together. The original χ, c[s],
ρ[s], D, S/L/R, order, cutoff and all original contract hypotheses are retained.
No chart or radius is reselected and no desired coverage equality is an input.

The consumer's original finite-face proof supplies the explicit instance:
`let : Finite g.R.faces := g.finiteR.to_subtype`.
This is an original contract hypothesis, not a new mathematical obligation.

## Attribution preserved

DeepSeek `916a50f1` / `8cdc30b3` supplies TopFaces and three original compiled
conclusions 1/4/5. Those are imported unchanged, not copied or rebuilt.
DeepSeek partial handoff `755f9bd8` supplies substantial draft proof text for
five helpers (shell equality, low/closed-hole disjointness, distinct top-cell
disjointness, face split, and coverage). Codex completed their compilation,
correcting the nested-iUnion witness and an index expression that incorrectly
used the face-valued `(order (order.symm a)).val` in place of the natural-valued
`(order.symm a).val`. These are not missing mathematical premises.

Codex adds the exact final carrier split, open-hole deletion equality, and
seven-conclusion assembly. Prefix/closed-hole disjointness directly consumes
DeepSeek's established trace theorem. No duplicate subface proof, DeepSeek
source mutation, worker takeover outside this explicit task, or redefinition
of its original objects occurred.

## Author validation

Official Lean 4.35.0 darwin_aarch64; exit 0, zero warnings. All eight public
scope declarations have only `propext`, `Classical.choice`, `Quot.sound`,
including the final theorem's transitive dependencies.

Source SHA-256:
`20e0ee21aeb946b6a0d3b94222faff3a6f7a1b1d0df3577018f19c67862a26a4`.
Receipt: `build/OriginalPerforatedCarrierCompletion-003.json` and matching log.
The log prints the full final type. `verification.json` records attribution,
commands/environment references and scope. No full-library rebuild, repeated
producer audit or independent semantic review is claimed.

## Actual consumer

The owner of `actual_perforated_compact_extension` has already imported this
object and reported that `ActualPerforatedCompactExtension.lean` compiled with
official435, zero warnings and standard three axioms. It preserves its selected
charts and consumes conclusion 7 through its existing normalized-hole equality.
That assembled mathematical consumer has a separate proof/handoff owner.

This packet is a finite topological carrier calculation. It is not itself a
global immersion, smoothing, Casson/DET, or Freedman final theorem.
