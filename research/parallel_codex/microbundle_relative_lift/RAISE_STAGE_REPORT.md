# Constant-family transport and its genuine supported ambient stage

**Author fresh verification PASS**, official Lean4.35.0. The two new Lean bodies are frozen. No previous four-source lifting proof, canonical source, or reference was changed.

## Actual producer

Only topological spaces and a zero of the model E are required; the reference microbundle need not be trivial or have finite-dimensional fibres.

For ξ over A and η over A×I, a genuine `e : GermEquiv (pullback ξ fst) η` and continuous λ:A→I, the definition

```text
e.intervalRaiseLift λ : BundleMapRepresentative η η (intervalRaise λ)
```

is an actual representative. Write k for `constantFamilyRaise ξ λ`, which maps `((a,t),u)` to `((a,max t (λ a)),u)` in the literal constant-family pullback subtype. Then its source is exactly

```text
e.chart.target ∩ {z | k (e.chart.symm z) ∈ e.chart.source},
```

and its underlying map is exactly `e.chart (k (e.chart.symm z))`. Thus it is the actual expression e at changed time composed with e inverse at original time, retaining the same physical ξ-total point. Both partial-chart domains are checked. Continuity on that open source, full-section membership, the changed projection equation, and fibre injectivity are proved. Above the threshold, k is the identity; every point in the inverse-chart domain there already belongs to the representative source and is genuinely fixed.

The second source provides the ambient supported consumer. Given an open V⊂A with `tsupport λ ⊆ V`, an arbitrary microbundle ξ over V, and

```text
e : GermEquiv (pullback ξ fst)
      (pullback η (intervalNeighbourhoodInclusion V)),
```

`exists_supported_constantFamily_raise η λ V hsupp ξ e` returns a representative R of the same η covering intervalRaise λ, with:

* R fixes every source point for which λ(a)≤t;
* at every source point whose base a is in the whole closed support, its actual `localFamilyPoint` belongs to the local `e.intervalRaiseLift` source, and R's value equals the physical total-space value of that actual local transport.

The complete theorem keeps the whole support, including its edge; it is not only a nonzero-support or germ-at-a-point statement. Outside the support λ=0, so the first property gives actual identity wherever R is defined. η can be the original pullback along a prescribed H:A×I→B. This construction changes no H and uses no replacement base homotopy.

## Source control in ambient pasting

The local restriction's actual total space is identified by a proved homeomorphism with the original total-space subset over V×I. Its local representative source is relatively open; an actual ambient open representative O is obtained by the induced-topology theorem. The local value map is extended outside V only as a harmless total function; continuity is asserted and proved exactly on its required relative domain.

The two closed base pieces are `C0={λ(a)≤t}` and `C1={a∈tsupport λ}`. They cover A×I because λ=0 outside its support. On C0 the map is identity; on C1 it is the constructed local transport. They agree on the intersection by the proved whole-fibre fixed property. Native actual closed-cover pasting produces a representative.

The pasting value formula does not alone imply membership in the original local transport source. A second application of the real common-section-neighbourhood theorem supplies that containment on C1, and the ambient representative is restricted to its source intersect this open neighbourhood. This produces the source-containment assertion in the final theorem without silently inferring it from equality of map values.

## Frozen inventory

| Source | SHA256 | Written public | Compiled public |
|---|---|---:|---:|
|ConstantFamilyRaise.lean|4ee7e88e0ce68d9938cd03fa4eb3d4f410be9a0361d71d9c35d6e53bce5554b3|6|6|
|SupportedConstantFamilyRaise.lean|6d67faeaa006b34e78ecb44b7b7cc9eec99ca61261be0bc41429da1871733577|2|3|

The generated public constant `PunctureSmoothing.Microbundle.localFamilyPoint.congr_simp` is included in the compiled census. Freeze manifests: `RAISE_STAGE_SOURCE_FREEZE.json` and each source's `-source-freeze.json`.

The first standalone freeze's manual public estimate7 was corrected to the actual native count6 without changing its Lean body. The original standalone audit remains available in `constant-family-evidence`; the final two-source audit hashes the corrected manifest as well. This bookkeeping correction is not a proof change.

## Fresh evidence

`supported-raise-evidence/verification.json`: PASS, session47285 DONE0. Both complete new sources are rebuilt in a previously empty own-object tree; neither normal development object is reused. Native actual-module census audits all34 compiled constants including private/generated, of which9 are public. Every axiom is one of `Classical.choice`, `propext`, `Quot.sound`. Each complete source compiles with zero diagnostics and warnings.

Actual recursive source headers, including implicit Init:5061. Tracked source/config/cache/loader-sidecar SHA256 entries:51693, all unchanged before and after. Exact loader paths are checked against the standalone evidence overlay. Commands, compiler version, compiled/public inventory, complete logs, actual loader, accepted prerequisite provenance and before/after hashes are saved in that evidence directory. Old accepted native/canonical prerequisite caches are reused read only; this is an author integration gate, not independent review or a full-library rebuild.

## Direct relative consumer and remaining obligation

A spatially relative lifting construction may now use the prescribed local family's controlled germ equivalence as the distinguished supported stage, rather than replace it by an arbitrary trivialization. If that stage has λ=1 near a closed C and all other stages have support avoiding a smaller neighbourhood of C, the new complete support formula exposes the correct local transport on genuine source domains.

The distinguished cover/functions, finite-word relative equality, and preservation through global locally finite pasting still need to be produced. This batch does not assume or prove those final properties. In particular it is not full Lees Theorem A, and does not establish the parameter-horn extension, immersion Theorem B or open smoothing theorem.


## Root nonauthor verification

Root read both complete sources and independently freshly compiled them: `supported-raise-root-independent/verification.json`, PASS. Both whole sources have zero diagnostics, all34compiled constants/9public use only standard three axioms;5061 actual headers and unchanged tracked hashes recorded. Root authored neither new source. The actual local chart domains and the second common-section restriction in ambient pasting were reviewed. This proves the supported stage, not the later near-C whole-family extension. Canonical promotion of these two sources is queued behind the separately owned finite-Casson integration.
