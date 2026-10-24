# CL-ACTUAL-C3-PAIRED-CAP-LEDGER: report

## Header

- Contract: integration `df20b1e1b`. ACK `18a48eab9` (with the erratum to review MISSING-2). Freeze `132a82f2a`.
- Reviewer: Claude-Q alone; no new agents or models.
- Source: Freedman 1982, printed p. 388, Lemma 4.2. The extra intersections of the compressed sphere with the opposing immersed surface come in opposite pairs, with null Whitney loops.

## Result

`Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget_holds : originalC3PairedCapLedgerTarget` is PROVED. The raw consumer gives `originalC3PairedCapLedger_exact`.

The target is root's `originalC3NativeUnitTarget` (freeze `2f0cf4d50`, proof `8f2e2d618`), copied verbatim; `diff` shows insertions only. Every SAME witness `χ, d, ε, a, b, θ, ell, S, p` and every previous conclusion is kept: the chart, germ, differentiability, canonical incidence, sphere smoothness and immersion, nonempty cores, `SignedPair`, the retained pair with both transversalities, the native determinant unit and the whole non-cap ledger of the TRUNCATED source.

Inside those SAME witnesses it adds:
1. the cap disk `d`: `Injective (mfderiv d z)` on `closedBall 0 1`, and the full collar agreement `|‖z‖-1| < ε → d z = c (z, β)`;
2. both exact cap formulas of THIS `S`: `sh q ≤ -b → S q = jointCap c d ε β (δ, capCoord q)` and `b ≤ sh q → S q = jointCap c d ε β (-δ, capCoord q)`;
3. `∃ hS : Continuous S, CapPairPathsNull ⟨S, hS⟩ ε`: every source path joining `q` to `capReflect q` is null in the SAME ambient space;
4. the pairing facts: `q ∈ lowerCore ↔ capReflect q ∈ upperCore`, no fixed point of `capReflect` on the caps, `Involutive capReflect`;
5. a homeomorphism `H : capIncidences (lowerCore ε) S (truncC3Map T w) ≃ₜ capIncidences (upperCore ε) S (truncC3Map T w)` with `(H x).val = (capReflect x.val.1, x.val.2)` and `S (H x).val.1 = S x.val.1`. Both source parameters are kept and nothing is quotiented.

Two further checks are proved:
- **Strengthening.** `pairedCapLedger_retains_nativeUnit : originalC3PairedCapLedgerTarget → originalC3NativeUnitTarget`.
- **Named consumer for every `B`.** `paired_cap_incidence_opposite_signs`: for ANY `S` with lower-cap `SignedPair`s, ANY opposing map `f`, every lower-cap incidence `x` and every `B : Matrix (Fin 4) (Fin 2) ℝ`:
  - `H x` keeps the SAME opposing parameter;
  - it has the SAME ambient point `f x.val.2`;
  - its retained outward-positive frame has the OPPOSITE `localSign` against `B`.

## Construction

`PairedCapCore.compactLocalPairedCap` adapts root's `CompactLocalCore` (`5478f334b`) in this scope; root is not modified.
- **Sources.** One global compact source `Y` gives the ledger, and a separate local `g` gives the tangent.
- **One producer call.** The avoidance radius is chosen first. Then ONE call `actualTwoLiftCompressionTarget_holds … (min ρ r)` fixes `d, ε, a, b, θ, ell, S`.
- **Retained fields.** This core keeps `hdrank`, `hcol`, `hlo` and `hup` from that same call; root's core discards them.
- **Null paths.** `CapPairPathsNull` is root's `actual_cap_pair_paths_null` with `jointCap_smooth`, on the same data, as in root's `TwoLiftOpposingWhitneyMain`.
- **Cap incidences.** `H` is root's generic `capIncidenceHomeomorph` applied to THIS `S` and `f`. Its reflection law, `reflect_law_of_signed_pairs`, is DERIVED from the retained `SignedPair` (the review correction): on lower caps directly, on upper caps through the involution.
- **Ledger.** The ledger proof is root's, verbatim.

`PairedCapMain` is root's `OriginalC3AssemblyMain` instantiation unchanged:
- my chart `ec1455a02`, root's germ, root's native track `ed153414f`;
- the canonical incidence `2a5a5f3eb` with the beta conversion;
- the literal `truncC3Map`.

The unit is root's `native_transverse_unit` (`8f2e2d618`), applied to the SAME retained pair.

No sphere is rebuilt, the old rounded-sphere existential is not used, and no witnesses from different calls are identified.

## Receipts

All receipts: Lean 4.35, environment `281a7baf3517…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| PairedCapTarget-001 (frozen) | 0 | 54e25b08eea0 | e91637058c7c | 4.07 GB |
| PairedCapCore-001 | 0 | b8c3de3dc91e | 900083432d1e | 4.11 GB |
| PairedCapMain-001 | 0 | c692ac326823 | be772b43ff62 | 4.13 GB |
| AuditPairedCap-001 | 0 | 66e4ab0eb4fd | 7f8cc35bafbf | 4.86 GB |

- **Gate.** ALL16 (9 + 2 + 4 + 1, 7 of them generated); std3 `[propext, Classical.choice, Quot.sound]`; owned and transitive safety; closure 90918.
- **SUPPLIED and RETAINS.** The target is SUPPLIED twice with the exact frozen type. The RETAINS check gives the exact type `originalC3PairedCapLedgerTarget → originalC3NativeUnitTarget`.
- **USES (19 direct suppliers).**
  - Sphere and caps: `actualTwoLiftCompressionTarget_holds`, `signed_pair_from_cap_markings`, `actual_cap_pair_paths_null`, `jointCap_smooth`.
  - Pairing: `capIncidenceHomeomorph`, `capIncidenceHomeomorph_parameters`, `reflect_lower_iff`, `reflect_ne_of_mem`, `reflect_involutive`.
  - Ledger: `exists_transition_annulus_avoiding_opposing`, `unique_central_opposite_hit`, `native_opposing_transverse_from_central`.
  - Unit and germ: `native_transverse_unit`, `original_chart_germ`, `native_transverse_congr_germ`, `thirdCoreNativeTarget_holds`.
  - Chart and map: `c3LocalSourceChartTarget_holds`, `truncC3Map_single_torus_incidence`, `truncC3Map`.
- **Pins.** All 17 direct supplier oleans equal their committed receipts (`SUPPLIER_PINS.json`). There was no full build and no hashing census.

## Scope and limitations (OPEN)

- **The incidence spaces may be empty.** No nonemptiness, emptiness, finiteness or transversality of the cap incidences is claimed. The pairing gives no general position and no group-labelled finite count.
- **Track remainder.** The ledger and the pairing concern the TRUNCATED compact source only (child disk ⊕ track with `t ≤ 1/4`). The original track for `1/4 < t < 1` (in the same `ieSet`) is OPEN.
- **Orientation.** `nativeIntersectionCoefficient = ±1` is a native coordinate coefficient. The prescribed outward, source and ambient orientations are root's current work, and the original oriented global surface and seam regularity are OPEN.
- **Not claimed.** `CapPairPathsNull` is an unperturbed group-label statement; it gives no embedded, framed or locally flat Whitney disk. Whitney moves, DET, other ramified cores and infinite standardness are not claimed.
- The original theorem remains OPEN.
