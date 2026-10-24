# SAME original compact C3: local chart and transverse sphere ledger

Status: AUTHOR_VERIFIED; independent milestone semantics pending. The full Freedman theorem is not proved.

## Result

`Poincare4D.ActualOriginalC3TransverseAssembly.originalC3TransverseAssemblyTarget_holds` proves the frozen target from the original level tree, its no-terminal condition, original depth-two vertex, and arbitrary positive collar bound. The exact literal raw consumer is `originalC3TransverseAssembly_exact_consumer`.

It produces the actual local source chart of the SAME specified `truncC3Map`, local native differentiability, one native smooth immersed compression sphere, signed nonempty caps, and a unique retained incidence with the TRUNCATED original compact C3 source (track time t ≤ 1/4) outside those caps. At that retained pair the two actual differentials form a continuous linear equivalence onto the ambient four-dimensional tangent space. No successful incidence, transversality, chart or footprint is assumed in the final theorem.

The compact source is the original child disk plus truncated original attachment track at t₁=1/4. It is a compact Sum with doubled seam, not asserted to be a global smooth surface. Its compactness supplies the image ledger; its actual local chart supplies the tangent space. These roles are separated explicitly. The final map is the literal `truncC3Map`, never an unidentified existential replacement.

## Proof and sources

Freedman 1982, proof of Theorem 4.1 and Lemma 4.2, printed pp.385,388: retained transverse intersection in the compression-sphere/algebraic-dual construction. This result supplies that retained local intersection, not all of Lemma 4.2.

- `CompactLocalCore`: adapt the existing actual opposing-sphere proof to a compact topological global source and a separate local parametrization.
- `OriginalC3Germ`: actual quotient equality on an open source neighbourhood gives equality of the derivatives. Native transversality is transported by this germ, with matching tangent fibres.
- `OriginalC3AssemblyMain`: instantiate with the original local chart, canonical incidence, native original track derivative and the SAME compact map. The beta-sign conversion is proved explicitly.

Supplier proof commits: root native track `ed153414f`; Claude compact incidence `5f3988c1a`; Claude local source chart `ec1455a02`; Claude canonical specified-map incidence `2a5a5f3eb`. Claude combined handoff `93b1874ed`.

## Actual verification

Frozen target commit `383ba1279`. Six final official Lean 4.35.0 receipts, all exit 0, zero warnings:

- CompactLocalTarget-001
- OriginalC3AssemblyTarget-001
- CompactLocalCore-001
- OriginalC3Germ-002
- OriginalC3AssemblyMain-002
- AuditOriginalC3Assembly-001

All 24 owned declarations (private 0; generated 13), recursive dependency closure 89,722, only `propext`, `Classical.choice`, `Quot.sound`. Owned and transitive safety checks passed; literal frozen raw statement equals the compiled raw consumer. Final source, object, log and environment hashes checked. Unchanged supplier libraries were reused, not rebuilt. Failed diagnostic attempts remain preserved and are not acceptance receipts.

## Remaining exact gaps

1. Oriented unit intersection coefficient for the specified original source and ambient orientation.
2. Generic finite intersection data after actual controlled cap perturbation; coincident caps have not been made generic by this theorem.
3. The original track remainder 1/4 < t < 1, other ramified cores, and required global immersed-surface/seam semantics.
4. Prescribed framing and locally flat embedded Whitney disks, actual Whitney moves and DET.
5. Infinite Casson standardness/controlled shrinking; unconditional actual handle cancellation/product and smoothing.

No increase in an overall percentage is inferred from this local assembly. No full original theorem, embedded sphere, or algebraic dual package is claimed.

## Independent scope review

Claude-Q review3bebe8621 / handoffd5d539c42: Q1-Q3 PASS_WITH_SCOPE, no defect. The wording above now makes truncation explicit. Cap incidences are not proved finite/transverse/avoidable, and no full original-track incidence conclusion follows. SignedPair does imply reflected cap incidence equivalence for any opposing map via its actual image equality; exposing this for the same assembled sphere and adding the existing paired-path nullity is the next exact consumer, not a claim that finite generic pairing is already complete.
