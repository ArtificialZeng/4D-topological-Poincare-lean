# CX-RESUME-C3-COMPACT-PASTING

Exact task integration `8d024c87b`; author Codex-3 on `agent/codex-3`, exclusive
scope `actual_c3_compact_pasting`. Target freeze `6b564c4f5` preceded Core.
Import `PastingMain`; namespace `Poincare4D.ActualC3CompactPasting`.

## Proved construction

Given arbitrary topological spaces X,Y, a continuous f:X→Y, an open U, a closed
K⊆U, and continuous h:I×U→Y with initial value f and equality to f off K, the
construction produces a continuous map G:I×X→Y satisfying all three exact identities:

1. G(s,x)=h(s,x) for every x∈U.
2. G(s,x)=f(x) for every x∉K.
3. G(0,x)=f(x) for every x∈X.

There is no separation assumption on either space. Closed K suffices; compactness
is used by the actual original-disk consumer to establish its support properties,
not unnecessarily added to this general theorem.

`pastingCover` is the Bool cover `I×U`, `I×Kᶜ`, represented as inverse images of
the second projection. `localPiece` and `outsidePiece` are the actual restrictions;
`pasting_compatible` proves they agree on overlap from the given relative equality.
`pasting_cover_nhds` proves the sets cover neighborhoods using U open, K closed,
and K⊆U. `pastedHomotopy` directly applies Mathlib's `ContinuousMap.liftCover`.
The two restriction theorems use `ContinuousMap.liftCover_coe`; no duplicate
open-cover construction or placeholder replacement input is created.

Immediate consumer API:

```
exists_pasted_homotopy f U K h hf hU hK hKU hh hzero hrel
pastedHomotopy f U K h hf hU hK hKU hh hrel : C(I × X,Y)
pastedHomotopy_local ... s x
pastedHomotopy_outside ... s x hx
```

`compactPastingTarget_holds` proves the exact frozen universe-polymorphic target.
`compactPasting_raw` is the full literal raw consumer. A real-line geometric
witness shows U and K need not be empty.

## Validation

Target001/Core001/Main001/Audit001 all passed first build, official Lean 4.35,
zero warnings. All final source and log hashes match the source-bound receipts.
The 19 owned declarations, including 4 generated and 0 private, pass std3 and
safety checks; no owned axiom, unsafe, partial or implementedBy. Producer closure
8,777 has no unsafe constants and explicitly counts 4 existing core implementedBy
annotations. The gate requires actual dependency on `ContinuousMap.liftCover`,
`liftCover_coe`, compatibility, cover and restriction proofs.

This is author validation, not independent semantic acceptance.

## Provenance and remaining scope

The mathematical source is Mathlib `Topology/ContinuousMap/Basic.lean`'s proved
open-cover gluing operator, applied to the explicit two-piece cover. No unproved
geometric extension theorem is used.

Root owns instantiation with the true original negative disk, Claude's source
chart `8324e0a29`, and the supported physical homotopy `4dc1b8274`, including native
containment, chart transport and boundary identification. Those premises are not
claimed discharged by this general package. No supportedH or rank proof is
repeated. Global smooth time seams, whole-disk immersion, framing, Whitney/DET,
handle cancellation and the original theorem remain outside this result.
