# Clock restriction ready for root pin

The independent `WholeHalfhandleClockRestriction` module is frozen and compiled warning-free with official Lean 4.35.0. The one `ClockAudit` checks every owned declaration including generated names: all 25 (13 generated) use only propext, Classical.choice and Quot.sound, with no owned axioms/unsafe/partial/implementedBy. No independent acceptance claim.

Import `WholeHalfhandleClockRestriction`, namespace `Poincare4D.ActualWholeHalfhandleNativeExtension`. API: `shrinkParameters Q σ hσ hσ1`, `shrinkBottom F σ hσ hσ1`, `shrinkTop F σ hσ hσ1`, for 0<σ<1. The scalar, control width, base, collar and transverse labels remain the same. The width is Q.width*σ and the actual parameter map is Q.map ∘ shrinkClock, where shrinkClock(q)=(q.base,σ*q.clock). Actual bottom/top packet map equality is pointwise `shrinkBottom_map`/`shrinkTop_map`.

Simp APIs: shrinkParameters_width, shrinkParameters_scalar, shrinkParameters_map, shrinkClock_first, shrinkClock_time. All old packet laws remain fields of the actual shrunk packet and are immediately reusable.

Success receipts: build/WholeHalfhandleClockRestriction-004.json and build/ClockAudit-001.json. Failed environment/elaboration attempts are retained. Exact root-staging list is `clock-host-files.txt`, separate from the continuing whole native extension sources. Source/environment/receipt hashes are in `clock-source-manifest.json`. Root owns Git/Engine; no such changes were made here.
