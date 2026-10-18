# Root review: complete actual one-step four-dimensional atlas

Accept. The frozen source was read in full, independently rebuilt into a
separate object file with official Lean 4.35.0, and all 14 public declarations
queried. Only the standard three axioms occur; all 8,755 recorded dependency
hashes are unchanged. See `verification.json` for the commands and source hash.

`transportChart` genuinely pulls a chart through the first of two open
embeddings with a common source and pushes it through the second. The source
membership lemma checks the actual partial-homeomorphism source intersection.
Its nonempty-source instance is installed from the actual point being covered,
not supplied as a global geometric assumption.

The child-away and parent-away charts restrict existing charts on the actual
plumbing blocks to open complements of their actual closed attaching images,
then use the independently proved open branch embeddings into `Next`. The
interior seam uses the actual open Euclidean neighborhood and the established
E4-to-strict-half-space model chart. The edge uses the actual open subdomain
of `EdgeFour` and its established full half-space model homeomorphism.

For every point of the actual quotient, the proved off-trace/trace
classification selects one of these cases. In the trace case, the original
closed normal disk bound gives either strict norm inequality or equality with
the radius. The former invokes the Cartesian interior chart, including zero;
the latter invokes the polar edge chart with chosen angular centers. There
is no omitted point class or coverage hypothesis.

`chartedSpace` is chosen only after this pointwise existence proof, on the
existing actual quotient topology. Compactness of `Next` and the constructed
half-space atlas give second countability. Regularity zero then yields the
stated topological manifold-with-boundary instance.

This proves a complete atlas on one actual attachment of two signed compact
plumbing blocks. It does not identify its entire physical boundary set, prove
positive differentiability or a required framing, or supply the finite-tower
atlas induction and infinite Casson-handle theorem.
