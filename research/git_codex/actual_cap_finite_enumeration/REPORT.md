# CX-RESUME-CAP-FINITE-ENUMERATION

Author: Codex proof engineer; exclusive `codex-3/research/git_codex/actual_cap_finite_enumeration` on `agent/codex-3`.

## Delivered actual statements

Import `CapEnumerationMain`; namespace `Poincare4D.ActualCapFiniteEnumeration`.

- `capFiniteEnumerationTarget_holds`: given finite LOWER sphere-source hits and the actual reflected cap/noncap equations, produces `n`, an injective `e : Fin n ⊕ Fin n → CellBoundary 3`, lower-cap membership of every left endpoint, exact right endpoint equal to `capReflect` of the left, equality of the two original sphere images, exclusion of the retained point from the range, and the COMPLETE preimage identity `S ⁻¹' range F = insert p0 (range e)`.
- `capDiskFinitenessTarget_holds`: proves actual `CompressionSphere.capCoord` injectivity on `sh ≤ -1/2`, then derives lower sphere-source finiteness from finite hits of the SAME cap disk map with the literal cap equation.
- `capDiskEnumerationTarget_holds`: combines both. Inputs contain only disk-hit finiteness and actual cap/noncap/reflection equations, not lower-source finiteness or an enumeration. Literal raw consumer: `capDiskEnumeration_raw`.
- `capDiskLedgerConsumerTarget_holds`: feeds that exact internally constructed `n/e` and its proved injectivity, retained-point exclusion and full preimage identity directly into `ActualPairedSourceIntersectionLedger.pairedSourceIntersectionLedgerTarget_holds`. Its literal raw consumer is `capDiskLedgerConsumer_raw`.

The first three raw targets were frozen at `68b007da2`; the full downstream consumer target was frozen at `392a0d41e`. The latter preserves all remaining path, clock chart, BoundaryData, patch realization, pairwise disjointness and protected-support premises explicitly. It yields the existing relative homotopy/single-source-intersection conclusions only when those premises are supplied.

## Mathematical construction

`capCoord` is the original nonzero real multiple `2/sqrt 3` of the first two sphere coordinates. Equality of cap coordinates forces equality of those two coordinates. The original sphere equation forces equality of squared heights; on the closed negative hemisphere, only the equal-height branch is possible. Thus the SOURCE coordinate map is injective. This does not confuse derivative injectivity with global source injectivity.

Let `L` be the actual lower sphere-source hit set. A finite equivalence `Fin (card L) ≃ L` enumerates it. The right copy is obtained by the literal existing `capReflect`. Reflection involutivity gives right-copy injectivity; the lower and upper hemispheres are disjoint, so the two copies cannot collide. Reflection preserves the actual sphere value by the explicit geometric premise. Every upper hit reflects back to a lower hit. Outside the two caps, the explicit original noncap ledger gives precisely `p0`. These facts prove both inclusions of the full preimage identity.

For disk-hit finiteness, the cap equation maps `L` into `{z | ‖z‖ ≤ 1-ε/2 ∧ d z ∈ range F}`. Actual lower cap-coordinate injectivity pulls finiteness back. No property of the cardinalities of `F`'s fibers is needed or assumed, because the consumer enumerates SPHERE SOURCE POINTS rather than all pairs of sphere/opposing-source parameters. Distinct sphere sources remain distinct even when their ambient images coincide.

## Verification

Official Lean 4.35: Target002, downstream Target002, Core002, Main001 and Audit001 all exit 0 with zero warnings. Each source-bound receipt includes compiler invocation, source/log hashes and environment binding; see `VERIFICATION.json`.

The all-owned gate covers 21 declarations, including 6 generated and 0 private. All depend at most on `propext`, `Classical.choice`, `Quot.sound`. No owned axiom, unsafe, partial or implementation override is accepted. The 36,684-constant terminal closure contains no unsafe constants and reports five existing core implementation annotations. Eight actual source-coordinate/reflection/enumeration/ledger suppliers must occur in that closure. All four terminal declarations have their exact frozen target type; both literal raw consumers compile.

Failed namespace/shadowing/extensionality attempts and their original logs remain recorded. The official delivered receipts are only the successful versions named above.

## Honest remaining geometry

Disk-hit finiteness remains an EXPLICIT input. This does not prove original finite genericity. To apply the bridge to the full original construction, the current workflow still needs the actual finite-piece cover and the cap general-position preparation that supplies those finite disk-source hits while preserving required data. The actual path/BoundaryData and protected disjoint support construction remains separate. This task neither chooses a new sphere/cap map nor asserts a complete C3, Whitney disk, DET or Poincare proof.

Existing cap formulas and reflected-value identities can supply the corresponding explicit equations; no successful cap formula is relabelled as a general-position theorem. Results are author-compiled candidates, not independent mathematical acceptance.
