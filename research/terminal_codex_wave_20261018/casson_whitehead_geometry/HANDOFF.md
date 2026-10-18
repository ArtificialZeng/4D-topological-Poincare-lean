# Casson Whitehead geometry handoff

Bounded deliverable: **source-level decision, with no new geometric producer**.
The original Poincare formalization remains incomplete. All writes are in
this assigned directory; canonical integration belongs to root.

Read `DECISION.md` for the primary-source comparison and exact next target.
The earlier report's ambient isotopy fixed on both ports and retained torus,
followed by arbitrary-parameter smooth identities, is stronger than the
published pair statement. The printed result remains smooth, but that does
not require smoothing every literal coordinate map for a topological
comparison route. The actual corrected model is retained.

The finite whole-torus pair and infinite corrected quotient are already
proved, with only sign/tree inputs. Neither has an unfilled Whitehead
argument. The missing geometric input is an **independently constructed
signed framed Whitehead pair and relative recognition of the actual pair**.
The local signed Hopf identities, full-port descent, and whole-generator
calibration are already available; a smooth phase-weight calculation alone
would not supply that global relative recognition.

One exact sufficient next producer is specified in `DECISION.md`: independently
construct the diagrammatic zero-framed Whitehead solid torus `W_b` in the
standard dotted complement, then construct an ambient homeomorphism `A_b`
fixing the entire existing reference generator tube and carrying the image
of the actual corrected retained torus to `W_b`, with a retained-torus
reparameterization isotopic to identity. This is a topological framed-pair
interface, not a smooth isotopy of the old plumbing atlas. `W_b` may not be
defined as the desired image. The independent construction and recognition
are still missing, explicitly; no conditional theorem disguises them.

The direct existing consumer is `adjunctionHomeomorph`, used by
`SingleKinkCancellation.filledToReference`. With identity cell/seam maps,
the producer's reference-tube fixed equation gives the second gluing
equation and extends `A_b` across the reference filling. Compose this with
the accepted `filledToReference`. The downstream original `cap`,
`nodeEmbedding`, `Edge.seam`, and `InfiniteCorrected.homeomorph` are identified
in the decision, without claiming that one local recognition completes
their global geometric certification.

Verification artifacts:

- `ContractCheck.lean`: seven exact checks of accepted contracts, not new
  mathematical producers or integration candidates.
- `Audit.lean`: native `collectAxioms` auditor that also audits its own
  compiled main/generated declarations.
- `verify.py`: reproducible whole-source compilation with explicit `-o`,
  only own objects plus the exact supplied native `LEAN_PATH`.
- `verification.json`, `source-sha256.json`, and `evidence/final/`: final
  source/object hashes, logs, actual loader, declaration census and audit.
- `evidence/primary/`: visually inspected printed pp.376-378, 380, 394-395.

The final check reports 7 contract declarations and 4 auditor declarations
(3 generated), with only `propext`, `Classical.choice`, and `Quot.sound`.
Accepted native objects are reused read-only; no canonical rebuild is claimed.
An unused absent Cli directory is preserved in the supplied native path;
no dependency or toolchain was changed. Earlier failed namespace/runtime
lookup attempts remain in `evidence/`; the final evidence is separate.

No source from this worker is proposed for canonical mathematical integration.
The useful integration item is the corrected next-task boundary in `DECISION.md`.
