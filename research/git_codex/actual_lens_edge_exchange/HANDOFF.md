# CX-ACTUAL-LENS-EDGE-EXCHANGE handoff

Proof commit: `c6db013905e251707dd35164074dccdbeb1374e4` (agent/codex-desk).
Handoff created: 2026-10-23T01:31:55.761762+00:00.

The precise frozen polynomial edge-exchange target and original WholeCollar consumer are both proved. For the original lens source, sigma(x,y)=(x,x(1-x)-y) is a global smooth involutive diffeomorphism with `sigma(diam t)=upper t` and `sigma(upper t)=diam t` for all real t. Both image and preimage preserve lens/interior/frontier; both corners are fixed. The actual original C.map, its open boundary neighborhood and its two original arcs are used directly by the consumer.

Import `LensExchangeCore` or `LensExchangeConsumer`, namespace `Poincare4D.ActualLensEdgeExchange`; objects directory is this scope's `objects/`. Main APIs: `edgeExchangeDiffeomorph`, `sigma_diam`, `sigma_upper`, `composition_images`, `actualWholeCollarEdgeExchangeTarget_holds`. Expanded consumers are `actual_lens_edge_exchange` and `actual_whole_collar_edge_exchange` in `LensExchangeRaw`.

Receipts: `build/LensExchangeTarget-001.json`, `build/LensExchangeCore-001.json`, `build/LensExchangeConsumer-001.json`, `build/LensExchangeRaw-001.json`, `build/AuditLensExchange-001.json`. All exit 0, zero warnings. Full owned audit: 27 declarations including 5 generated, 0 private, allowed axioms exactly the standard three, no owned axiom/unsafe/partial/implementedBy. Target/raw/main definitional equality checked. See VERIFICATION.json for checked hashes.

Root can now compose sigma with its separately proved rational half-disk-to-lens partial diffeomorphism to exchange the historic stationary/moving roles. This packet does not by itself solve the half-circle clock, transformed corner-germ package, prescribed frame or full native BoundaryData. No global theorem completion is claimed. No foreign source changed or models spawned.
