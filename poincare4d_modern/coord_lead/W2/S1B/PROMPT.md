# Task W2-S1B — close the Step 1B obligation

Read `coord_lead/RULES.md` first and follow it exactly.

## Target (exact)
File `Poincare4DModern/Accept/S1B.lean`:

```
theorem Poincare4DModern.Accept.step1B_closed : Poincare4DModern.Outer.BKKPR20Step1BObligation5D
```

`BKKPR20Step1BObligation5D` is defined in the frozen file `Outer/BKKPR20_ActiveEndToEndBridge5D.lean` (lines 41–51):
for the capped cylinder data `(hU, D, eU, L₀ proper, δ_in)` there is `S : BoundedSpreadPure23Data5D hU D eU δ_in` with
`Nonempty (BoundedSpreadCobordismPackage5D S)` and the tracking inequality for the bottom homotopy `L₀`.

## Mathematics
BKKPR Ch. 20 Step 1 / Freedman–Quinn §7.4–7.7 (controlled handle trading on the proper h-cobordism): a proper Morse
function with gradient-like field on the capped cylinder, elimination of index 0/5, trading of index 1/4 for 3/2, all
critical points of index 2 and 3 rearranged, with BOUNDED SPREAD of the control map along flow lines.

## State left by the previous wave (verify, do not trust)
- Legacy route: `bkkpr20Step1BObligation5D_of_handleTrading_5d (hCancel : SimultaneousMilnorCancellation5D)
  (hElim05 : WallTrappedZeroFiveEliminationHyp5D) (hTrade14 : WallTrappedOneFourTradingAndSameLevelHyp5D)` in
  `Outer/BKKPR20_Step1_BoundaryCollarAndPure23Assembly5D.lean`, then `step1B_of_wallTrapped`. The audits found that the
  wall-trapped / same-level typing is too strong (blockers N8, N9, N10); the bounded-spread types replace it.
- Bounded-spread route (newer, written 12-05, all compiled): `BKKPR20_Step1_BoundedSpreadLayers5D`,
  `…BoundedSpreadAssembly5D` (`exists_boundedSpreadCobordismPackage_of_extended_field_5d`),
  `…BoundedSpreadCollarVertical5D` (`exists_boundedSpreadCobordismPackage_of_verticalCollar_5d`, reported to close N8),
  `…PerRegionBarrier5D` (`uniform_global_spread_of_height_barrier_layers`),
  `…LayerBarrierBuilder5D` (`exists_morsePreserving_flowBox_squeezed_layerBarrierCertificate_5d`,
  `exists_uniform_spread_of_flowBox_edits_5d`), `…Step1BBarrierAssembly5D`
  (`exists_boundedSpread_simultaneous_cancellation_of_flowBox_5d`, with a very long hypothesis list).
- Unknown and yours to establish first: which hypotheses of those theorems are actually produced anywhere
  (initial bounded-spread Morse structure on the capped cylinder; the locally finite family of cancelling pairs for
  index 0/1 and 4/5; the trading step 1→3 and 4→2; the flow boxes). Start by writing the dependency chain from the
  capped-cylinder data to `BKKPR20Step1BObligation5D` and marking each link PROVED / MISSING with the declaration name.

## Write domain
`Poincare4DModern/Outer/BKKPR20_Step1_*.lean` (new files freely; existing ones only additively and only if no file
outside `BKKPR20_Step1_*` imports them — otherwise add a new file), `Poincare4DModern/Accept/S1B.lean`,
`coord_lead/W2/S1B/`.

## Order of work
1. Dependency chain with PROVED / MISSING (write it into the REPORT early).
2. Attack the obligation's typing once: is it provable as typed for the real capped cylinder (e.g. is some field of
   `BoundedSpreadPure23Data5D` or of the package impossible)? If false, RULES §7.
3. Close the MISSING links, largest risk first. Reuse `DiffTop/*` and, where it really fits, the OAI handle machinery.
4. Acceptance file and REPORT.
