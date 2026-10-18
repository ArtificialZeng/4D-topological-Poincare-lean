# Actual same-H stationary-neighbourhood lifting

**Author FINAL PASS**, official Lean4.35.0. `StationaryNeighbourhoodLift.lean` is frozen at SHA256 `7aba363465a0f5e1dd7412b3a6c686441cc73a57c78ff21e356ae75d492e725e`. The previous five proof bodies remain unchanged.

## Input and genuine output

`PunctureSmoothing.Microbundle.exists_stationary_neighbourhood_homotopyLift` starts with actual ξ over A, ζ over B, continuous H:A×I→B and f0:A→B with H(a,0)=f0(a), plus the given initial `F0 : BundleMapRepresentative ξ ζ f0`. The source base A is Hausdorff paracompact, the real normed model E is finite dimensional, and representative total spaces are arbitrary topological spaces.

The relative geometric input is closed C⊂open V⊂A and actual whole-path stationarity `∀a∈V,∀t,H(a,t)=f0(a)`. **There is no local GermEquiv, trivialization, desired global lift or relative output as an input.**

The theorem returns F from the literal ξ constant-family pullback to ζ covering the same prescribed H, with:

* exact F=F0 on every actual F-source point at time0;
* a genuinely open original-total W containing ξ's whole section, W⊂F0.source, whose initialTotalMap lies in F.source and has exact F0 value;
* a produced open U with C⊂U⊂V, such that for every actual F-source point whose spatial base lies in U, at every time its original physical ξ-point belongs to F0.source and F equals F0 there.

No containment of all F0.source in the new domain is claimed. The hypothesis is stationarity on an actual open spatial neighbourhood, not merely stationarity on C.

## Construction of the formerly missing local data

First the original F0 is lifted to the literal H-pullback at time0. This is built from the native square pullback of F0 and the true zero-face inclusion into the H-family, whose projection equation uses H0=f0. The representative is genuinely restricted back to exactly F0.source. It retains F0's entire physical value there, and does not rely on a chosen isomorphism agreeing with F0 outside a proved source.

On V×I, actual stationarity supplies the commuting square `f0(a)=H(a,t)`. Square pullback of F0 gives a genuine identity-base representative on the actual subtype pullbacks. Controlled Milnor6.4 makes its source-controlled germ equivalence. Literal pullback-composition equivalences turn this into the required local family e. Its entire source, at every time, is proved to contain original physical points in F0.source and to have original physical value F0. Thus the local family is really constructed from F0/H, not postulated.

At time0, actual projection equations identify all redundant base coordinates and prove compatibility with the constructed initial H-family representative. The preceding literal relative-family theorem now applies. Physical projection back to ζ uses the separately accepted actual `pullbackProjectionRepresentative`; no generic projection-injectivity claim for an arbitrary forgetting map is assumed. Finally the source is intersected with the inverse image of F0.source in the original physical ξ coordinate. This legitimate open restriction preserves the whole section and the common W and makes every asserted original F0 value apply on its real domain.

## Fresh gate and accepted prerequisite

`stationary-evidence/verification.json`: **PASS**, session14256 DONE0. Six complete sources in `STATIONARY_SOURCE_FREEZE.json` were freshly compiled in an empty own-object tree, each with zero diagnostics and warnings. The native module census audits all69 constants including private/generated and public15 (6+3+1+2+2+1). Every transitive axiom is in `{Classical.choice, propext, Quot.sound}`. Actual headers including Init:6215. All61666 tracked source/config/cache/sidecar SHA256 entries agree before and after.

Commands, exact official compiler identity, native public/all-constant inventory, complete logs, actual loader paths and selected-cache provenance are saved in that evidence directory. Normal author objects for the six new modules are excluded. Accepted canonical/native prerequisite caches are reused read only; this is author integration evidence, not independent review or a whole-library rebuild.

One short-name prerequisite is explicitly reused from prior **independent** evidence: `research/parallel_codex/formal_immersion_seed/reverse-independent/objects/FormalImmersionReverse.olean`, source SHA256 `467437c5cae65da17d8c21b801772fd2bbc4f514def092e1fe6edbf7cd60367e`. Its `verification.json` is pass=true, source hash checked, and included in the tracked evidence. `accepted-reverse-provenance.json` binds its current source/object. A dedicated read-only single-module alias under `reused-peer-objects` avoids partial Mathlib namespace shadows. The other definitions in that earlier module are accepted dependencies, not counted as newly proved by this batch. Original source remains untouched. Current short import is FormalImmersionReverse; later canonical imports-only promotion belongs to parent.

## Exact relation to the original Theorem A

Original Lashof/Lees Aarhus pp295–296 (visually checked primary pages retained under open_smoothing_source) requires a full parameter-horn extension preserving the prescribed germ on a smaller neighbourhood of the full-dimensional closed submanifold M′. The current theorem is an actual one-parameter stationary-neighbourhood producer. It can handle the spatial collar part of the deformation, once an actual open neighbourhood on which that deformation is fixed has been supplied by its genuine geometric construction.

It does not handle a homotopy fixed merely on a closed parameter horn. Indeed the suggested automatic replacement by an open stationary neighbourhood is generally impossible for the stated deformation target: take a point p=(λ,m) outside S=(Λ×M)∪(Δ×U) but in any putative open horn neighbourhood, with λ outside Λ and m outside U. If the deformation fixed p for its entire time, its endpoint would remain p outside S, contradicting that the endpoint lands in S. This is a counterexample to that unjustified **strengthening of the deformation**, not a counterexample to Theorem A.

Full Theorem A is therefore still not claimed. The precise remaining producer and geometric/type obligations are recorded in `THEOREM_A_CONSUMER_DIAGRAM.md`.
