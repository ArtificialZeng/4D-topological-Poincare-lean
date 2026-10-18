# CylinderIdentity — independent FINAL PASS

Source `CylinderIdentity.lean` is frozen at SHA256 `2775c8c59cca8314bb84a4125d904eb2bb52f02a95359d627eda526074f7271f`. Independent gate3486 completed exit0: one complete new source, empty log / zero diagnostics / zero warnings, native census all2 compiled/public2, only `propext`, `Classical.choice`, `Quot.sound`. All4791 actual recursive headers including Init agree with the actual loader; all49148 selected source/cache/config/sidecar hashes are unchanged. No author or shared Lean/config file was edited.

## Full mathematical review

Both complete theorem bodies were independently read. No mathematical blocker or source repair request was found.

`cylinderPasted_eq_identity_at` retains the original h and the same parameter p. Its input `hid` is equality of the **original** map with inclusion on the **entire** original compact cylinder [-4,5]×X. The target h₂ identity is not an input. In the inside-image branch the actual jointly continuous inverse satisfies `h(p,q)-8=barOmega(h(p,t))`. Substituting the original hid gives `q.height=omega⁻¹(t.height+8)` and `q.normal=t.normal`; applying the actual cylinderW and its inverse identity cancels the stretch and both translations, leaving exactly the original (height,normal). In the outside-image branch the proven geometric `stretchedInput_eq_of_notMem` gives `barOmega(h(p,t))=h(p,t)`, and the identity branch of real pastedConjugation then uses original hid. Both actual branches and the entire closed cylinder, including normal/endpoint parameters, are covered.

`cylinderDescended_eq_identity_at` uses actual native shortProjection surjectivity and the already-proved full-cylinder value formula, followed by the first theorem. It proves identity at **every** actual AddCircle8×X point for that p; it is not just seam agreement. It retains the true assumptions on original h: P T2, X compact connected Hausdorff, original joint continuity/injectivity, original source-interior image openness, and uniform height bounds (δ≤1/12 for h₂, δ≤1/72 for descent). P need not be compact. No conclusion about general parameters being surjective/homeomorphisms is inferred from a special identity parameter.

The literal original cylinderInclusion at δ=1/100 supplies a nonempty model of all original input conditions; in this case hid holds for every parameter, so both actual normalization conclusions are nonempty.

## Exact dependency provenance, no author-target reuse

The new target was built from an initially empty independent object prefix. The8 prerequisite research objects are selected **only** from the already completed `cylinder-quotient-independent/objects` (fresh8/all176std3/public109 accepted in its own report), never from author objects. `reviewed-prerequisite-provenance.json` records every module separately and programmatically checks:

1. prior `verification.json` pass=true, independent_review=true, and its exact SHA matches prior FINAL_FREEZE;
2. the selected source SHA equals prior frozen source SHA, prior after-hash and the current Identity manifest dependency SHA;
3. the prior actual run stage exists, exit0, zero diagnostics/warnings, and its output path equals the selected current peer object;
4. the prior recorded output object SHA equals the actual current peer regular file's SHA.

All8 records and their selected objects/sidecars are again tracked before/after in this gate. The4782 other dependencies are read-only native/tool/Mathlib/package caches. Every actual load resolves through this independent overlay to its explicitly chosen native or accepted prior-peer target; no unselected research/author fallback is available. The native new-module compiled inventory exactly matches the author inventory restricted to CylinderIdentity, including any generated/private constants (there are only the2 theorem declarations in this module).

Evidence: `verification.json`, `runs.json`, `CylinderIdentity.log`, `compiled-declarations.json`, `public-declarations.json`, `actual-loader.json`, `real-headers.json`, `cache-reuse.json`, `reviewed-prerequisite-provenance.json`, `hashes-{before,after}.json`, and the author verification snapshot. The all-declarations log contains intentional loader/declaration records, not diagnostics. Official toolchain: Lean4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc. No full old-library rebuild or new re-review claim about all native prerequisites is made.

## Scope retained

This batch proves actual output identity normalization of h₂ and the native quotient descent at original identity parameters. It does not prove the general onto/homeomorphism or the full Edwards–Kirby deformation theorem. The later Torus source has its own separate author and independent review obligation.
