# Root formal-immersion sources: preliminary read-only review

Both complete sources were read. Third consumer and final source freeze are pending, so no final mechanical verdict is asserted here.

- `FormalImmersionSeed.lean`: 79 lines; read snapshot SHA256 `7781b7c20630fe87945d79500e90be5ac1a1e379ef4eb36f218b00612d06c2f9`.
- `FormalImmersionPullback.lean`: 44 lines; read snapshot SHA256 `abd12c2b3e4d6a409d3995211fa53067dd628bd516cedd679e9e50e1cb50bdc8`.

Seed: the literal map `(b,v) ↦ (f b,f b+v)` covers the same specified f, takes zero section to the diagonal section of the model's actual tangent microbundle, is globally continuous, and is injective on each fixed-b fibre by cancellation. It does not need or claim global injectivity when f is constant or noninjective. Composition with an actual germ trivialization produces an actual representative; its domain is proved to be exactly the original germ chart's open source and contains the entire section.

Pullback: the commuting square `(id_B,f)` turns the representative into an identity-base representative between the actual subtype fibre products. The proved Milnor6.4 local-equivalence theorem supplies a germ isomorphism after shrinking near the whole section; the actual identity-pullback germ equivalence then identifies the domain with ξ. The result is `GermEquiv ξ (Microbundle.pullback η f)`, retaining the prescribed f as the formal base map. It does not identify any eventual immersion with f and does not realize a local homeomorphism of B.

The actual puncture corollaries invoke the accepted S1 theorem on the literal tangent microbundle. Neither smoothness of the puncture nor an actual immersion is a hypothesis or conclusion in these two corollaries. The root's upcoming realization consumer must retain a substantive explicit open-immersion theorem input.

At this read snapshot the development compiler log identifies a namespace elaboration error at Pullback line23: unqualified `pullback` resolves to the representative method. Explicit `Microbundle.pullback η f` is the required disambiguation; this is an elaboration repair, not a change in mathematical contract. Root has been notified and the reviewer has not edited either source. Final verification must use the frozen corrected bytes, not these preliminary hashes.

The reviewer is not an author of these two root sources. The previously authored atlas consumer is a separately declared prerequisite and must not be described as an author-independent mathematical review in the upcoming root-batch check.
