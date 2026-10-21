# Actual q-only lowering with retained native good pair — AUTHOR PASS

The terminal consumes the actual allPairs geometry and the old actual native good pair, constructs the band cutoff, scalar translation, chart radii, shrunk strip/flow, lowered original Morse function/data and rescaled native strip/flow, then produces the exact new `nativeGoodPairAt` at a smaller positive epsilon. DS181 is actually invoked for old-to-shrunk arm-basin comparison; DS179 is actually invoked for the positive scalar basin comparison. No desired new function, strip, flow, basin comparison or good-pair certificate is an input.

| Status | Exact terminal in `Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering` | Source line |
|---|---|---:|
| PASS | `native_leftSphere_avoids_of_allPairs` | `source/NativeLoweredGoodPair.lean:30` |
| PASS | `native_criticalSet_iff_of_modifiedWithin` | `source/NativeLoweredGoodPair.lean:74` |
| PASS | `native_index_order_of_lowered_height` | `source/NativeLoweredGoodPair.lean:88` |
| PASS | `exists_native_band_cutoff_of_allPairs` | `source/NativeLoweredGoodPair.lean:131` |
| PASS | `exists_native_lowered_goodPair_of_allPairs` | `source/NativeLoweredGoodPairFromAllPairs.lean:31` |

Both principal main receipts pass under official Lean 4.35.0. The sole new cluster audit covers all 11 declarations in the two modules, including compiler-generated declarations, with std3 only and no unsafe/partial/implementedBy/owned axiom. The final main has one unused existential FE-binder warning; no lint-only rebuild was run. `ExactTarget-GOODPAIR.lean.txt` preserves the complete compiled principal type without pretty-printer truncation.

All global critical points and indices, the native critical-set window interface, strict index-to-height order, both physical end fields and both actual end flows are retained. Only q's critical height is changed, with compact band-contained support entirely inside the actual native interior. Original D/F, allPairs/old-goodPair geometry and band/target room remain honest inputs. No arbitrary-wide-window existence, assembled isolation, cancellation, product, DET, Poincaré or original Freedman theorem is claimed. Independent semantic review and human expert review: **NOT_REVIEWED**. Original Freedman: **NOT_COMPLETE**.
