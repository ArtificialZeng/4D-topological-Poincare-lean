# LEAD-CX-BETA-B10 report

**PARTIAL for actual B10. Conditional infinite-layer localization PROVED.**
The original `poincare_4d_topological` remains INCOMPLETE. No actual Casson
end-layer marking/capping producer is claimed.

## What is proved

All names below are in `Poincare4D.BetaLocalization` and officially compiled.

- `betaLocalization_holds : betaLocalizationTarget` has exactly the frozen type.
  A proper surjection between metric spaces with a locally finite closed compact
  target-layer cover and the specified capped sphere presentations admits
  arbitrary positive continuous SOURCE-majorant approximants, equal to q on the
  SAME protected A. Infinitely many layers may have singular fibers, and they
  may accumulate at infinity. There is no regular tail or global compact core.
- `capped_layer_majorant` derives the approximation on each compact layer from
  the accepted `sphereUniform_holds`. Exact cap fixing proves layer preservation;
  continuous graph-distance control and a positive compact minimum compare the
  sphere error with the chosen source majorant in the original target metric.
- `interior_layer_localization` applies the layer theorem on the saturated
  interior and invokes the accepted `splice_relative` on the SAME full A. It
  derives properness and surjectivity of the interior restriction from named
  whole-map hypotheses. No larger collar is silently inferred.
- `actualBetaRecognition_of_layers` concludes the literal frozen
  `ActualBetaDesign.actualBetaRecognitionTarget B r`. Its explicit inputs are
  the same retained-space model homeomorphism m, the equation
  q(x)=realizedBetaMap B r (m x), `InteriorConditions q (m⁻¹ B.Interior)`, and
  `InteriorLayers q (m⁻¹ B.Interior) (m⁻¹ range B.collar)`. This is a conditional
  adapter, not an instance of actual β recognition.
- `beta_scalar_layers` obtains a compact locally finite layer cover on the
  punctured target sphere from the exact frozen `betaSphereControlTarget`,
  with all wall values regular for the SAME selected sphere map. It uses finite
  large-fiber control to obtain countability, then the imported scalar-band
  construction. This supplies scalar walls, not tame spherical walls.
- `cappedLayer_of_marking` constructs the capping maps instead of assuming their
  control independently. Given `BandMarking q B`, replace q by its marked sphere
  homeomorphism outside q⁻¹B. The theorem proves continuity, surjectivity, exact
  preimage comparison, regular caps, finite-large-fiber control inherited from q,
  and nowhere density inherited from q. Its fibers in the band are the original
  q fibers, and its exterior fibers are singleton.

The new shrinking input is the existing compact relative sphere theorem, via
its accepted wrapper. No assumption says unknown β gaps are star-like or flat
cells. Flat neighborhoods of the countable singular VALUE set are supplied by
the already proved countable-null bridge. Closed layers are not punctured
spheres, so `compactCoreBridge_holds` was not incorrectly applied to them;
the new cap-preservation lemma applies `sphereUniform_holds` directly.

## Exact additional geometry and unresolved obligation

`CappedLayer` contains compactification homeomorphisms of one layer to subsets
of S4, an extended sphere map, its commuting equation and exact saturated
preimage equation, closed regular caps protecting walls/collar, finite-large-
fiber control and nowhere density. It contains no field asserting an
approximation, a majorant conclusion, or a whole-space recognition homeomorphism.

The more concrete `BandMarking q B` contains a sphere homeomorphism h with
q⁻¹B=h⁻¹B, exact q=h on the source frontier, and regularity of the target
boundary. The capping constructor proves that these data inherit all needed
sphere controls from the SAME q. Thus the remaining property to supply for
actual D(β) is a cofinal compatible family of such marked regular end cuts,
with the prescribed collar protected. There is no demand for a regular tail.

**No supplied result proves this property of actual D(β).** Countability lets
one choose regular scalar levels; it does not certify the topology of their
level sets or produce a sphere homeomorphism preserving the corresponding
regions. The alpha proof avoids this gap because its compact shrinking theorem
works on arbitrary compact layers with star-like fibers. Those hypotheses are
not available for β gaps.

One possible construction would choose radial spherical walls and regular
anchors in target R4, use relative sphere shrinking to fix their closed union
(together with infinity and the collar), and prove that the homeomorphism
preserves the same nested regions using connected complementary regions.
That region-preservation construction has not been formalized here, nor has
compatibility of that construction with the prescribed actual collar.
This is a concrete topological producer obstruction. It is NOT a claim that
the general fine-localization theorem is false, or that actual β lacks suitable
cuts. It remains an open input in the formal adapter.

Consequently B10's analytic pasting implication is now proved under explicit
cofinal capped-layer/marked-cut geometry. B8 → regular scalar walls is proved.
The implication from frozen B8 alone to that geometry, and thus actual B10,
remain OPEN. B0–B8 geometric producers and B11 are unchanged.

## Pasting details

Each layer homeomorphism fixes the wall exactly. The imported
`AnnularLayers.paste_closed` also requires overlap reflection, not just agreement:
if an image enters another layer, it is on their shared wall; surjectivity of q
and exact wall fixing identify its original preimage in that layer. This check
is proved in `betaLocalization_holds`. Locally finite CLOSED source and target
covers then ensure continuity of both pasted map and inverse. There is no
infinite composition or unverified limiting homeomorphism.

All generic spaces in this package are `Type` (universe zero), matching the
imported layer-pasting API and ordinary 4-manifold models. The actual adapter
uses an explicit compatible metric model m rather than replacing the existing
retained-space topology with an unreviewed metric instance.

## Verification

The throwing audit enumerates all 113 owned constants, including generated and
private declarations. It checks exact frozen type and target origin, all six
source/object hashes and official object paths, safe owned implementations,
and only propext, Classical.choice and Quot.sound transitively.

It explicitly resolves every constant reference in TYPES and VALUES, and follows inductive constructors, mutual inductive declarations and recursor reduction rules. The union
closure has 45,373 constants; all eight delivered proof roots are also walked
separately. Any unknown constant throws, and a deliberately unknown sentinel
is rejected as a negative control. `collectAxioms` is supplementary, not the
only unknown-constant check. The audit additionally checks literal frozen β
input/output types and direct consumption of the sphere supplier, layer-pasting
supplier, generic localization and accepted collar-splice theorem.

| Proof root | Explicit closure size |
|---|---:|
| preserves_layer | 532 |
| capped_layer_majorant | 38,808 |
| betaLocalization_holds | 38,840 |
| interior_layer_localization | 38,872 |
| actualBetaRecognition_of_layers | 45,265 |
| scalar_layers | 17,004 |
| beta_scalar_layers | 42,996 |
| cappedLayer_of_marking | 18,218 |

All mathematical sources and the audit have passing probes. All official builds
are sequential, use the provided Lean 4.35.0 runner, and stay within 240 seconds /
8 GiB. No watchdog kill occurred. Only routine style warnings remain.
All alpha-side lemmas were directly imported; none required copying. Supplier
sources, frozen files, objects and environments were not edited. The existing
archived `PlacementGeometry` dependency limitation is not repaired by this work.

No network, installation, environment/configuration edit, Git state change,
subagent, or out-of-scope write was used. `HANDOFF.md` records all failed probes,
including one missing-dependency adapter probe; no strike threshold was reached.
`SHA256SUMS` inventories scoped sources, probes, objects, logs, receipts and
handoff. It excludes itself and the pre-existing read-only environment to avoid
recursive hashing; receipt environment hashes verify that environment unchanged.

The final audit is `AuditBetaLocalization-002.json` (exit 0); it extends the successful 001 audit with inductive/recursor-rule traversal. There were seven failed diagnostic probes and zero failed official builds. All final probes pass.

## Official receipts

| Receipt | Exit | Source SHA-256 |
|---|---:|---|
| AuditBetaLocalization-001.json | 0 | 69917994e8f73c606c322afe1cd5f63d1214eba78ed8d0af8b30600d30879e44 |
| AuditBetaLocalization-002.json | 0 | ef76a4ad30df874ec8d06a88e5542aa40017797bcfff43fa1be6d03b2f64a2d1 |
| BetaCappedLayer-001.json | 0 | 08cc3cf1f72a36ac1dae5e119e703d27b6524457440998bb532ba12507c892db |
| BetaCappingConstruction-001.json | 0 | 0f808bfcf30faf56e920fa95749bb8a9837445dcc90f7ff3cce6088c74f6a883 |
| BetaGeneralAdapter-001.json | 0 | 1caaf25d0746856d0db07e0ace9ebb5e3e7b20f8f4bace0e60820cd57b661971 |
| BetaLayerLocalization-001.json | 0 | 479b8a66c04117d251ef317e9b09893a9871c95bbb08383e2e50533ca389e6ba |
| BetaLocalizationTarget-001.json | 0 | ab1d0ab5e65d41b160b541fc9685cabd4383ec2f6bf093b8670404dd673b78de |
| BetaScalarCover-001.json | 0 | 75bb98ca8fcb24b73ab95580625e21584be1a091ddcd6ff06919ff4adf811f24 |
