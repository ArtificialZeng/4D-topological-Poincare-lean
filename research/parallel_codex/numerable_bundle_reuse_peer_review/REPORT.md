# Numerable bundle reuse — independent final review

**FINAL PASS.** Independent complete-source semantic review, original/port comparison, and a new empty-object official Lean 4.35.0 build are complete. Session `39472` was reaped with exit code 0. No author, canonical, reference or original upstream source was edited.

## Exact scope and evidence

The independently fresh sources are the fourteen full `ClassifyingBundles` ports, the three new modules `ContractibleEuclideanBundle`, `SectionPreservingTrivialization`, and `MicrobundleBundleReduction`, and the three newly necessary native Mathlib modules listed below. All twenty whole-source compilations returned exit code 0 with zero diagnostic bytes.

The independent native Lean declaration inventory checks **all 1243 module-owned constants**, including private and generated declarations. Their transitive axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The public census is **606 = 545 port + 54 native + 7 new consumer declarations** and exactly matches the final author census. This is a compiled `Lean.collectAxioms` audit for every constant, rather than a source-regex count or only terminal theorem queries.

- [Final verification](evidence/verification.json), [complete runs](evidence/runs.json), [compiled declarations and their axiom sets](evidence/compiled-declarations.json), [public census](evidence/public-census.json).
- [Frozen seventeen source hashes](evidence/source-freeze.json) match the author's final freeze. The three extra fresh native files are `Mathlib.Topology.Order.NhdsSet`, `Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle`, and `Mathlib.Topology.Separation.PerfectlyNormal`.
- **5565** actual loaded modules, including `Init`, match the recursively resolved real source headers exactly. Every loaded object resolves through the independent overlay. Author development, initial-evidence and final-evidence target objects were excluded.
- **62169** source, selected read-only cache/loader sidecar, toolchain, configuration, original snapshot, final manifest and review-control hashes are identical before and after the gate. The namespace-overlay symlink targets are unchanged. See [actual loader paths](evidence/actual-loader-paths.json), [cache provenance](evidence/cache-reuse.json), and [hash snapshots](evidence/hashes-after.json).
- The ordinary-bundle / real-four-space consumer has a separate **4170**-header closure containing no `Poincare4D` or `DifferentialGeometry` module. Only the section/microbundle consumers use the existing canonical project closure.

These counts describe this independent fresh twenty-source build. The remaining native/package/canonical/reference objects were reused read-only with exact recorded source/object/sidecar hashes. They were not rebuilt or newly reviewed line by line in this gate. No whole-repository or whole-Mathlib rebuild is claimed.

## External proof and full compatibility review

The fourteen complete upstream files and all port bodies, including private proofs, were read. The original source is Ben Eltschig's `peabrainiac/classifying-bundles`, fixed commit `233dd24b6b8e69c0dd083cab1744cba3f7f34810`; the original archive SHA256 was independently checked as `090f924c46b8cee535b149e3e1f3a0fecc8374a22ad5a611bdc88f3000e91b70`. The 4,272 ported lines retain attribution and Apache-2 notices. Their covering-homotopy and contractible-base proofs are external prior work, not new mathematics attributed to this project.

All fourteen original file hashes were checked. Complete final [original-to-port diffs](evidence/diffs/) are preserved. Four files are byte-identical; ten have compatibility edits. These are not described as import-only changes. The diffs remove declarations now native to pinned Mathlib, adapt subtype-value and restricted-continuity APIs, supply explicit coercion/projection/cast equations, reconstruct the same piecewise source/target formulas, adapt TFAE indices, and change two existential Prop-valued `def`s to `theorem`s. The final `Eq.mpr (congrArg (P ...))` step transports the same actual fibre-map predicate across the proved function equality. No mathematical hypothesis was silently weakened. No original or pinned-library source was patched.

The snapshot lacks an upstream `LICENSE` file. The supplied standard Apache-2 text and note accurately say it came from pinned Mathlib; the upstream source headers remain intact. This review does not infer a nonexistent upstream file.

## Covering homotopy and ordinary-bundle theorem

`IsFiberBundle` retains both actual local trivializations and compatibility with the specified fibre topologies. Native `FiberBundle` supplies this class. Numerability is an actual subordinate partition of unity; a paracompact Hausdorff base supplies it from the local-triviality cover.

The supporting proofs preserve the distinction between point-finite and locally finite families, use topological supports at the gluing boundaries, and account for empty fibres. Countable stacked covers are constructed from interval compactness and actual locally finite refinements. Local interval trivializations are adjusted by their real transition maps, rather than assuming a global isomorphism.

The central `coveringHomotopyLemma_of_prop` constructs finite fibre bijections along the actual maps `(b,t) ↦ (b,max(t,f_n(b)))`. It proves the inducing topology and transition-predicate preservation at each step. The maps stabilize on a genuine open cover, which permits the final continuous map and its inverse. Fibrewise bijectivity plus the proved inducing property supply the final bundle homeomorphism. Composition compatibility of the predicate is a real premise. The unrestricted consumer chooses `P=True`, so it does not claim to preserve a section, a linear structure or a principal-bundle action.

The resulting pullback-isomorphism and `IsTrivial.of_contractibleSpace` (whose conclusion is `Bundle.IsTrivial F E`) use actual base homotopies. `ContractibleEuclideanBundle` consumes them to derive a fibre-preserving product homeomorphism of a genuine bundle over a paracompact Hausdorff contractible base, and then over real four-space. Neither triviality nor a numerability certificate is supplied to those two consumers.

## New section-preserving bridge

`sectionTranslation s` is an explicit homeomorphism `(b,v) ↦ (b,v-s(b))` with continuous inverse `(b,v) ↦ (b,v+s(b))`. A topological additive group suffices; neither finite dimension nor commutativity is needed.

Given an actual fibre-preserving product homeomorphism on an open neighbourhood of the **whole actual section**, `germEquivOfProductNeighborhood` constructs its continuous section coordinate `s(b)`, composes with that translation, and proves the complete section maps to `(b,0)`. The inverse open embedding gives the required open partial homeomorphism, an actual source containing the entire section, and the full projection equation. The empty-base case is valid because the microbundle projection then forces its total space to be empty. Thus section preservation is proved, not inferred from unrestricted covering homotopy.

## Literal puncture and remaining geometric premise

The generic `microbundle_isTrivial_of_bundle_neighborhood` still requires a genuine ordinary `FiberBundle` and an actual fibre-preserving homeomorphism from an open neighbourhood containing the whole microbundle section into that bundle's total space. The bundle's triviality is derived; this ordinary-bundle neighbourhood representation is not derived.

The actual consumer retains the original Hausdorff charted four-manifold `M`, its explicit homotopy equivalence to the four-sphere, and the original point `p`. Its base is literally `({p}ᶜ : Set M)` with the original subtype topology; its microbundle is literally `actualPunctureTangent p`, with diagonal section. Contractibility and second countability are obtained from the accepted canonical theorems for this same `M,p`; the charted structure is its existing open-submanifold atlas. Local compactness and native metrizability provide paracompactness. No Euclidean-puncture recognition, topology replacement or global smoothing is assumed.

The substantial **Kister-style ordinary-bundle representation of a section neighbourhood remains an explicit input**. A microbundle's local germ charts do not themselves furnish full ordinary-bundle fibres. Consequently these seven new public declarations establish an honest conditional reduction and its section normalization, not the missing representation theorem, rank-four smoothing, Casson standardness, or the original Poincare theorem.

## Gate history and outcome

The author's initial twenty-source build compiled all sources and public axiom queries successfully but reported `pass=false`: its output parser excluded names containing apostrophes. That attempt remains at the author's `evidence/`. Only its verifier was corrected; all seventeen Lean hashes and final diffs stayed fixed. The separate final author attempt `evidence-final/verification.json` is actually `pass=true` and was checked before this independent gate started. This review uses that final manifest and independently audits all constants, so it does not inherit the quoted-name parser.

No mathematical, source-compatibility, section-preservation or literal-puncture blocker was found within the stated conditional scope. No repair of the frozen proof sources is requested. The final independent object prefix is `research/parallel_codex/numerable_bundle_reuse_peer_review/evidence/objects`.
