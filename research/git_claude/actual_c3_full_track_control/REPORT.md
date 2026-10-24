# CL-ACTUAL-C3-FULL-TRACK-CONTROL: report

## Header

- Contract: integration `80467249c`. ACK `3e81ad6bb`. Freeze `35ae13712`.
- Owner: Claude-Q alone; no new models.
- Source: Freedman 1982, printed pp. 385 and 388: the ORIGINAL extended third-stage core in Lemma 4.2 and Theorem 4.1.

## Result

Both frozen targets are PROVED, each with its literal raw consumer.

**Stage 1: `tailAvoidingAnnulusTarget_holds`** (`TailAnnulus.lean`).
- For every `T`, `hT` and `w`, with the SAME `ieFamily` instances and `c = ieMarkedChart …`, there is `r` with `0 < r < collarWidth/2`.
- Every `z ∈ annulus r` lies in `c.source`, and `fVal (c z) ≠ thirdCoreTrack T w t ζ` for EVERY `t ≥ 1/4`, the endpoint `t = 1` included.
- The equality is in the ORIGINAL `BlockUnion T`; the endpoint is never lifted into `ieSet`.

The proof:
- **Compact tail.** `trackTail = {t : I | 1/4 ≤ t} × ThirdCircle` is compact. Its image under the literal `thirdCoreTrack` (`continuous_thirdCoreTrack`) is compact.
- **Closed image.** The image is closed by the EXISTING instance `TorusNeighborhood.instT2SpaceBlockUnion_torusCollar` (`actual_torus_product_neighborhood/source/TorusCollar.lean:137`). That instance is the embedding `InfiniteCorrected.homeomorph T` pulling back T2, and its axioms are std3. It was found by instance search; nothing is assumed or added.
- **The torus avoids the tail.**
  - Unit-torus points lie in `c.source` (`incoming_marked_chart_annulus`).
  - Their quotient value is `innerTorPoint` (`incoming_marked_chart_unit`, via `unitPt`, as in `5f3988c1a`).
  - Root's `thirdCoreTrackTarget_holds` (`724f370fc`) forces any meeting to have `t = 1/8 < 1/4`.
- **Annulus.** The set `c.source ∩ c⁻¹ (fVal⁻¹ (image)ᶜ)` is open: `c` is continuous on its open source and `fVal = val ∘ val` is continuous. `exists_annulus_subset` gives a radius, shrunk to `min r (collarWidth/4)`.

**Stage 2: `originalC3FullTrackTarget_holds`** (`FullTrackMain.lean`).
- The target is my `originalC3PairedCapLedgerTarget` (`132a82f2a`) verbatim; `diff` shows only the inserted clause (6).
- Clause (6): `∀ q t ζ, q ∉ lowerCore ε ∪ upperCore ε → 1/4 ≤ t → fVal (S q) ≠ thirdCoreTrack T w t ζ`.
- **Radius order.** The Stage 1 radius `r` is obtained FIRST. Then ONE sphere is chosen by `compactLocalFullTrack` with the requested radius `min ρ r`. That is my paired-cap core re-run in this scope, with the SAME single `actualTwoLiftCompressionTarget_holds` call. It also exports root's `two_lift_chart_or_cap` from that call's `houter`/`hm` profile facts.
- **Clause (6).** Since `ε < r`, every non-cap point is `c z` with `z ∈ annulus r`, so Stage 1 applies.
- **Witnesses.** All other witnesses and conclusions are the paired-cap ones; no two spheres are chosen.

`fullTrack_retains_pairedCapLedger : originalC3FullTrackTarget → originalC3PairedCapLedgerTarget` confirms that the new target is a strengthening.

Taken with the existing truncated non-cap ledger (child disk ⊕ `t ≤ 1/4`), the non-cap part of THIS sphere now meets the SAME original extended C3 track only at the retained hit. The child disk, the track for all `t ∈ [0,1]` and the endpoint `t = 1` are all covered.

## Receipts

All receipts: Lean 4.35, environment `018f88ca92a5…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| FullTrackTarget-001 (frozen) | 0 | c17fb89970cb | b24fc59202bc | 4.07 GB |
| TailAnnulus-001 | 0 | 936dc758c211 | ef7e37fab22c | 4.08 GB |
| FullTrackCore-001 | 0 | 4e0ad8246cec | f29d1063c04d | 4.08 GB |
| FullTrackMain-001 | 0 | f22fbeaa7302 | f63becdb5f25 | 4.13 GB |
| AuditFullTrack-001 | 0 | 9df2d7f33370 | 3af78cda0170 | 4.85 GB |

- **Gate.** ALL22 (11 + 5 + 1 + 3 + 2, 8 of them generated); std3; owned and transitive safety; closure 90924.
- **SUPPLIED, RETAINS, USES.** Both targets are SUPPLIED twice with the exact frozen types. RETAINS gives the exact type `originalC3FullTrackTarget → originalC3PairedCapLedgerTarget`. There are 19 direct USES, including the T2 instance, `two_lift_chart_or_cap`, the ONE producer and the Stage 1 producer.
- **Pins.** All 18 direct supplier oleans equal their committed receipts (`SUPPLIER_PINS.json`). There was no full build and no hashing census.
- **Unchanged.** The `e68dc8c79` paired-cap sources and objects are byte-unchanged.

## Scope and limitations (OPEN)

- **Caps.** The cap regions are NOT controlled against the tail or the truncated source. The paired-cap ledger pairs cap incidences but gives no finiteness, transversality or avoidance.
- **Other surfaces.** Other children's cores, the parent core and other ramified pieces are OPEN.
- **Global regularity.** The original global oriented surface and smooth seam are OPEN. This is a ledger of a topological compact image, not a smooth embedded surface.
- **Orientation.** The prescribed orientation of the native unit is root's (`37b7c8145`/`61aaf4c9f`); it is not composed here.
- **Not claimed.** Generic finite intersections, framing, embedded Whitney disks, Whitney moves and DET.
- The original theorem remains OPEN.
