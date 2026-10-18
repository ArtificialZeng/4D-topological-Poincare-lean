# B7 independent mechanical gate

**FINAL PASS.** Process/session `3976` terminated with exit code zero.
This report covers the independent mechanical checks; root retains
ownership of the comprehensive mathematical semantic review.

## Independent inputs and outputs

All **15** frozen sources in
`proper_recognition/round7/source-freeze.json` were checked against that
manifest and freshly compiled with official Lean **4.35.0** into this
review's initially empty `evidence/objects` tree. These are the **5** new
author sources and **10** unchanged required library sources. No source,
shared object, package, configuration, or author evidence file was edited.
No B7 author output object was reused, even where another old cache
already contained a module selected for fresh compilation.

The actual build order and source-level declaration inventory were:

| Complete source/module | Public | Private helpers |
|---|---:|---:|
| TauCeti `Sard.EqualDimension` | 1 | 0 |
| `Analysis.Calculus.Rademacher` | 3 | 0 |
| `Analysis.Integration.Measure.LipschitzChangeOfVariables` | 4 | 0 |
| `Analysis.Calculus.Inverse.LocalSubmersion` | 1 | 0 |
| Mathlib `Analysis.Calculus.TaylorIntegral` | 3 | 0 |
| `Analysis.Calculus.Sard` | 5 | 28 |
| `Topology.Manifold.Sard` | 2 | 0 |
| `CommonRegularLevels` | 2 | 0 |
| `Topology.Manifold.LocalExtrema` | 4 | 0 |
| `CappedRegularFrontiers` | 1 | 3 |
| `ControlledRegularEnds` | 2 | 0 |
| `RegularLevel.HalfSpaceSlice` | 29 | 0 |
| `RegularLevel.HalfSpaceSliceCharts` | 11 | 0 |
| `CappedFaceCharts` | 4 | 2 |
| `RegularNeighborhoodConsumer` | 1 | 0 |
| **Total** | **73** | **33** |

The complete, unshortened module names, source paths, hashes, roots,
commands, output paths and build logs are recorded in
`evidence/build-plan.json`, `declarations.json`, `runs.json`, and `logs/`.
Every one of the **15** whole-source logs has **zero bytes**, including
zero warnings. Private definitions and proofs were checked in those same
whole-source compilations. The unchanged library source files were not
ported or patched.

## Declaration census and axioms

The source inventory was independently reconstructed with namespace and
section scopes, accepting indented declarations rather than relying on
the author's declaration list. It contains **10** new author public
declarations and **63** public declarations from the freshly rebuilt
library sources.

After compilation, `DeclarationInventory.lean` inspected the actual Lean
environment's module ownership for all fifteen modules. It recorded
**171** constants. Of these, **98** were private/compiler implementation
details, and the remaining **73** semantic public declarations agree
exactly with the independently scanned inventory. There are no missing
public declarations or extra generated semantic public declarations to
query. The complete generated/compiler inventory and exclusions are
retained in `compiled-module-declarations.json` and
`generated-public-census.json`, rather than silently omitted.

`AxiomAudit.lean` individually queries all **73** public declarations.
The complete query set is reported successfully; the only axioms appearing
are `propext`, `Classical.choice`, and `Quot.sound`. This includes the
selected Sard statements transitively. No forbidden proof placeholder,
new axiom, unsafe declaration, unresolved import, or missing selected
object was found in the fifteen-source gate.

## Recursive headers and cache isolation

The independent resolver recursively read all actual header imports,
including `module`/`public import` syntax and the **implicit `Init`**
closure except in modules declaring `prelude`. It resolved **6,250**
distinct real source headers with no missing sources. Thus this count
differs from the author's earlier explicit-header-only figure.

Both B6 author-object paths were removed and replaced by:

```text
smooth_barriers_peer_review/evidence/objects/CappedSmoothBarriers.olean
smooth_barriers_peer_review/evidence/objects/ControlledSmoothBarriers.olean
```

The exact selected source/object provenance is recorded for every reused
module in `cache-provenance.json`. There are **25** selected old research
objects, all from independently reviewed object prefixes. The other
objects are unchanged package/reference/toolchain caches. These old
dependency bodies were reused, not cleanly rebuilt in this gate.

Because fresh modules make the review tree the first `Mathlib` and
`DifferentialGeometry` namespace prefix, the review creates its own
per-file overlay. It contains **38,390** symlinks to the selected old
`.olean`, `.olean.private`, `.olean.server`, IR and associated sidecar
artifacts. Every target is treated as read-only; the containing local
directories are real review-owned directories, so fresh outputs cannot
write through a shared directory symlink. No link points to a B7 author
object. All link/target/hash records are in
`namespace-overlay-links.json`.

All **49,662** selected old artifacts and loader sidecars were hashed
before and after the gate, along with the **6,250** real source headers
and **44** configuration/control files. The resulting **55,956** distinct
tracked hashes are all unchanged. Actual fresh output hashes are recorded
separately in `fresh-object-hashes.json`. This is a full tracked reuse
inventory, not a claim that every cached prerequisite was independently
recompiled.

## Historical review-provenance addendum

The separate read-only `verify_reviewed_research_provenance.py` checked
all **25** selected old research objects without rerunning the fifteen
fresh source builds. Its complete result is
`evidence/reviewed-research-provenance.json` (**PASS**).

For each object it verifies the original peer's `verification.json`
has `pass=true`, the current source hash equals that peer's `sources`
entry, and an actual successful whole-source run has the exact module
stage, zero exit code, zero warnings/diagnostics, the actual source input,
and `-o` pointing to the currently selected peer object. The corresponding
historical whole-source log is still empty.

Those older peer records generally did not themselves hash their newly
generated objects. Therefore this addendum also checks a real historical
hash anchor: the independently completed
`proper_strong_end_control_peer_review/evidence/verification.json`
(PASS at `2026-10-17T12:20:52.098117+00:00`) and its post-gate
`hashes-after.json` / `cache-reuse.json`. Every one of the 25 currently
selected byte sequences, including the two B6 peer objects, matches that
earlier independent post-gate freeze. The historical gate precedes the
present B7 gate. All **89** files explicitly tracked by this addendum
remain unchanged during its read-only checks.

## Records and scope

The final machine result is `evidence/verification.json`. The terminal
process captures are `gate.stdout.log` and `gate.stderr.log` (stderr is
empty), with final `evidence/status.json` showing PASS. `verify.py` is a
complete reproducer using an empty independent output directory;
`verify_reviewed_research_provenance.py` reproduces the later provenance
addendum. The author manifest is preserved as a snapshot in the evidence.

This result establishes the requested fresh kernel checks, public
inventory, axiom audit and provenance stability. It does not itself
replace root's mathematical semantic review, assemble a global frontier
atlas, produce a proper Morse/handle structure or Casson geometry, prove
the original Poincare endpoint, or constitute a submission.

`full_original_theorem_proved=false; submitted=false`.
