# Actual interior inverse neighborhoods for the periodic family

Frozen source: `formal435/Poincare4D/BoundaryPeriodicInteriorInjectivity.lean`.
SHA-256: `1e836fea444738eed51c6196a923a15419f6738b38c78c52bd562dfce72999b0`.

Official Lean 4.35.0-rc3 build passes (3448 jobs, zero warnings). All 28
public declarations, including the fun_prop continuity declarations, are
included in the axiom audit. Only propext, Classical.choice, and Quot.sound
occur; no sorryAx. Seven tracked source hashes stayed fixed during the
recorded final build and audit. Frozen prior source was not edited.

Main concrete endpoints:

- `exists_open_embedding_first negative ht`, for real t in (0,1/2).
- `exists_open_embedding_second negative ht`, for real t in (1/2,1).

Each returns an actual open W in loopCircle x actualFamily.Transverse,
containing (real t modulo 1, zeroTransverse), such that the restriction of
actualFamily.periodicFamily negative to W is an actual open embedding.
The earlier `exists_open_inj_first/second` endpoints are retained.

The source arc chart is the actual AddCircle quotient open partial
homeomorphism on (0,1), multiplied by the actual transverse source. The
path concatenation formula is proved with all transverse parameters:
the first half evaluates the local family at 2t, and the second half
evaluates the outside family at 2-2t. The actual flattened source is an
open embedding into R^3; the two longitudinal coordinate changes are
actual affine homeomorphisms. Restriction into the previously constructed
local/outside inverse domains, followed by their physical open embeddings,
therefore gives actual open embeddings on the concrete arc-coordinate
open sets. The actual circle quotient chart transports these to W.

The outside inverse's phase formula is identified algebraically with the
actual family's cubic-interpolated normal phase; no phase/family equality,
local injectivity, local openness, or desired inverse is assumed as input.

These results deliberately exclude the two concatenation seam parameters
0 and 1/2. They neither establish the whole family's global injectivity nor
extract a uniform solid-torus embedding or a framing comparison.
