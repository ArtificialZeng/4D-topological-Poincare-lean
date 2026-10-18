# Numerable bundle reuse and the actual puncture tangent reduction

## Scope

This is an author port/integration, not an independent review and not a proof of the four-dimensional theorem. The proof bodies are frozen by `source-freeze.json`; the final gate result is `evidence-final/verification.json` (the freeze records the earlier, accurately dated pending-gate state).

The exact external source is [peabrainiac/classifying-bundles](https://github.com/peabrainiac/classifying-bundles/tree/233dd24b6b8e69c0dd083cab1744cba3f7f34810), commit `233dd24b6b8e69c0dd083cab1744cba3f7f34810`. Its complete minimal 14-module import closure for `ClassifyingBundles.NumerableBundle` was copied into `ported/ClassifyingBundles`. The original snapshot and all canonical/reference sources were left unchanged. These 14 complete files total 4,272 lines after compatibility changes; the three new consumer files total 182 lines.

`UPSTREAM_PROVENANCE.json` gives every original and copied path and original SHA256. `diffs/` contains a full unified diff for every one of the 14 files, including empty diffs. All original author/copyright/Apache 2.0 notices are retained. The archive did not contain a LICENSE file; `UPSTREAM_LICENSE_NOTE.md` discloses this, and `LICENSE` contains the standard Apache 2.0 text. The archive SHA256 is `090f924c46b8cee535b149e3e1f3a0fecc8374a22ad5a611bdc88f3000e91b70`.

## The imported theorem is proved, not supplied

Import `ClassifyingBundles.NumerableBundle`. The exact declaration name is **`IsTrivial.of_contractibleSpace`**, with result **`Bundle.IsTrivial F E`**. The namespace is significant: `Bundle.IsTrivial.of_contractibleSpace` is not its name in this snapshot.

Its hypotheses are the actual bundle topologies, `IsFiberBundle F E`, `NumerableBundle F E`, and `ContractibleSpace B`. Its conclusion supplies an actual continuous bundle isomorphism to `Bundle.Trivial B F`. The native `FiberBundle F E` instance gives the external `IsFiberBundle`; an actual paracompact Hausdorff base gives `NumerableBundle` through the upstream partition-of-unity proof.

The complete covering-homotopy proof remains present and is compiled. In particular, `coveringHomotopyLemma_of_prop` constructs successive fibrewise bijections from local trivializations and bump functions, proves stabilization on an actual open cover, and obtains the global continuous inducing map and bundle isomorphism. `NumerableBundle.coveringHomotopyLemma` and `NumerableBundle.pullbackIsoPullback` consume that construction. No desired trivialization, covering homotopy, or global isomorphism was inserted as an input certificate.

Compatibility changes are explicit proof/API adaptations: native replacements for the now-existing `ContinuousMap.subtypeVal`, its inclusion identity, `Set.Nonempty.forall_const`, and `Set.Finite.sigma`; explicit inverse/HEq/projection proofs where older simplification relied on reducibility; explicit union source/target identities; renamed deprecated topology/continuity APIs; the changed one-based `List.TFAE.out` indices; and `def`-of-Prop declarations changed to `theorem`. The new native equivalents were checked in `NativeReuseProbe.log`, including their defining modules. The covering-homotopy argument and its mathematical hypotheses are unchanged.

## Actual consumers

`ContractibleEuclideanBundle.lean` proves:

* `NumerableBundleReuse.exists_product_of_contractible`: for any genuine native `FiberBundle F E` over a paracompact Hausdorff contractible base, there is a homeomorphism `TotalSpace F E ≃ₜ B × F` preserving the first projection.
* `NumerableBundleReuse.exists_product_over_real_four_space`: the same result over the actual `EuclideanSpace ℝ (Fin 4)`, for an arbitrary genuine bundle. Contractibility and numerability are derived, not supplied.

The entire dependency closure of these consumers and the 14-file port contains 4,170 real headers and **no project or DifferentialGeometry module**. It uses only the pinned Mathlib/packages/toolchain and the new port.

`SectionPreservingTrivialization.lean` proves the native microbundle bridge. An ordinary fibrewise product homeomorphism on an open neighbourhood `U` of the entire actual section does not automatically preserve the zero section. We define its continuous section image `s(b) = snd(h(section b))` and use the genuine fibrewise homeomorphism `(b,v) ↦ (b,v-s(b))`. Its inverse, continuity, whole-section identity and projection identity are proved. An open embedding and its actual partial inverse then give `Microbundle.GermEquiv ξ (Microbundle.trivial E B)`. Empty bases are handled. This uses the canonical `Poincare4D.Freedman.Smoothing.MicrobundleGerms` only in the bridge, with no short-name duplicate import.

`MicrobundleBundleReduction.lean` proves:

* `microbundle_isTrivial_of_bundle_neighborhood`: for a topological additive-group model, a contractible paracompact Hausdorff base and an actual ordinary bundle representation `h : U ≃ₜ TotalSpace V E` preserving the projection, the actual microbundle germ is trivial.
* `actualPunctureTangent_isTrivial_of_bundle_neighborhood`: applies the preceding theorem to the literal `{p}ᶜ`, its original subtype topology, and the existing actual tangent microbundle. From `M ≃ₕ Sphere4` it derives puncture contractibility, second countability, the induced open-manifold atlas, metrizability and paracompactness. The only remaining new geometric input is an actual open neighbourhood of the whole diagonal section and its fibre-preserving ordinary rank-four bundle representation.

This removes the ordinary-bundle contractible-base trivialization step from the former residual input. It **does not prove** the remaining Kister-style ordinary-bundle representation from the local microbundle axioms. It also does not prove the noncompact smoothing theorem, proper product theorem, or the original four-dimensional endpoint.

## Reproducible verification

`verify.py` starts from an empty evidence object directory. It fresh-compiles all 14 complete external modules, all three new consumer modules, and the three otherwise uncached native Mathlib modules `Topology.Order.NhdsSet`, `Topology.FiberBundle.IsHomeomorphicTrivialBundle`, and `Topology.Separation.PerfectlyNormal`. Development/author objects are excluded. Existing prerequisites are linked read-only into one complete namespace overlay, avoiding sparse namespace shadowing.

The compiled-environment inventory enumerates every declaration in all 20 fresh modules and audits every public declaration, including generated declarations. Source imports are resolved recursively including implicit `Init`. All selected cached objects and loader sidecars, their actual source headers, toolchain/configuration, upstream sources/archive and compatibility diffs are SHA256-tracked before and after. All newly generated objects have separate output hashes.

The bridge's actual-puncture specialization additionally reuses the existing canonical/selected reference caches. The combined closure has 5,565 headers, including 449 DifferentialGeometry and 11 Poincare4D headers. Those existing dependencies were hash-recorded, not rebuilt or newly independently reviewed by this author gate. The strict port/R4-only subclosure is separately recorded in `evidence-final/strict-mathlib-closure.json`.

The initial attempt is preserved under `evidence/`: all 20 fresh complete sources had zero diagnostics and all 606 actual `#print axioms` commands completed with only the standard three axioms, with unchanged hashes. Its verifier incorrectly parsed only 583 output names because the quoted-name regex excluded the apostrophe character in 23 declaration names. Its final result was therefore honestly recorded as false. `verify-initial-name-parser.py.txt` preserves that verifier. Only the verifier's name parser was corrected; the entire gate was repeated from another empty object directory under `evidence-final/`, without editing any Lean proof body or freeze hash.

The final numerical result is recorded in the final verification JSON and appended below after that gate reaches its terminal result.

## Final author result

Official `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` gate session 49294 completed with exit 0. All **20 complete fresh sources** compiled with **zero warnings and zero diagnostic bytes**. The compiled-environment census contains **1,243 declarations**; all **606 public declarations** (including generated declarations) were explicitly queried: **545** in the 14 upstream ports, **54** in the three fresh native modules, and **7** in the three actual consumer modules. The only transitive axioms were `propext`, `Classical.choice`, and `Quot.sound`. The **5,565** recursively resolved real source headers include implicit `Init`. All **54,387 tracked hashes** were unchanged, and all 17 proof SHA256 values still match `source-freeze.json`.

The isolated final object path is `evidence-final/objects/`. Complete commands and logs are in `evidence-final/runs.json` and per-stage logs; inventories are `compiled-declarations.json` and `public-census.json`. Source/cache/sidecar records are in `resolved-real-headers.json`, `cache-reuse.json`, and `hashes-before.json`/`hashes-after.json`. This is author verification. An independent fresh review is delegated separately to `numerable_bundle_reuse_peer_review` and is not claimed by this report until its own result exists.
