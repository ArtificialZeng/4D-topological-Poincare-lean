# Independent review: conditional original recognition consumer

**FINAL PASS — fresh one-source compilation and its one public theorem, official Lean 4.35.0.** The complete `ProperRecognitionConsumer.lean` proof and the actual canonical one-point-compactification endpoint it calls were read. No correction is requested.

Frozen source: `../proper_recognition_consumer/ProperRecognitionConsumer.lean`.

SHA-256: `3a2c32a8bf1a20f147645bf0709f12a65fa835d9597907a0dca8b8471e7a817a`.

## Exact logical contract

`Poincare4D.ProperRecognitionConsumer.poincare_4d_topological_of_proper_recognition` is a **conditional** theorem. Its prominent explicit function argument `recognition` says that a Hausdorff, second-countable topological four-manifold supplied with two proper maps to/from Euclidean4 and two proper full-cylinder inverse homotopies is homeomorphic to Euclidean4.

The source neither proves nor globally postulates that function. The new theorem proves the original homotopy-four-sphere conclusion **if this recognition function is supplied**. A standard-three-axiom report for this conditional theorem does not prove its bound recognition premise. The unconditional original problem remains open at this checkpoint.

## Actual consumption checked

From the original `h : M ≃ₕ Sphere4`, the proof obtains the previously proved actual compactness and second-countability instances on `M`. It chooses a real point `p : M` using the inverse map of the homotopy equivalence applied to a concrete sphere point; it does not assume that this homotopy equivalence is a homeomorphism.

The puncture is exactly `({p}ᶜ : Set M)`. Its charted-space instance is inherited from that actual open subtype; its separation and countability instances are inherited as required. The call to the independently reviewed `exists_proper_homotopy_equivalence_puncture h p` supplies the genuine continuous maps `F/G`, their properness, and both complete-cylinder proper inverse homotopies. These exact data are passed to `recognition`.

Only after that still-conditional invocation provides a real puncture homeomorphism does the proof call canonical `Poincare4D.Endpoints.nonempty_homeomorph_sphere_of_euclidean_puncture`. Its actual proof uses the compact Hausdorff original `M`, the embedding of the Euclidean puncture with range exactly `{p}ᶜ`, the genuine one-point compactification homeomorphism, and the standard one-point/Euclidean sphere homeomorphism. Thus it is the correct final compactification step, with no additional puncture-homeomorphism premise silently added to the new theorem.

There is no circular call to the desired Poincaré theorem. The newly completed PHE theorem is genuinely consumed. The unresolved recognition content is visible in the theorem statement rather than disguised as a geometric certificate or a globally installed axiom.

## Independent fresh evidence

The root author gate was personally checked `PASS`. Independent session **54810** finished exit `0`.

- The entire target source was compiled into a new empty independent object prefix: zero diagnostic bytes and no warnings.
- Its unique public theorem was separately queried and reports exactly `Classical.choice`, `Quot.sound`, and `propext`. No private declaration, uncounted instance or forbidden proof token occurs in the new source.
- **5429** actual recursive source headers and **5428** selected prerequisite objects were resolved, with no missing source or object.
- Exactly **11** research objects are reused from this reviewer's preceding independent reviews: two from `proper_recognition_peer_review/evidence/objects`, three from `core_relative_peer_review/evidence/objects`, and six from `proper_equivalence_peer_review/evidence/objects`. Their reviewed source hashes, successful output provenance, selected paths and current object hashes are recorded explicitly.
- The remaining **5417** prerequisite objects are existing package/reference/canonical/toolchain caches. All reused prerequisites are read-only; they were not freshly rebuilt for this one-source check.
- The root target object's search path and every other author research path were removed. No fallback for `ProperRecognitionConsumer.olean` exists; only the new independent output supplies it to the audit.
- **10913** source, selected reused-object, configuration, toolchain and review-control hashes are unchanged before/after. The new frozen source and all eleven prerequisite source hashes match their recorded snapshots.

Reproduction: `python3 research/parallel_codex/proper_recognition_consumer_peer_review/verify.py` from the repository root, using a new empty `evidence/objects` prefix. The checker preserves completed output by refusing to overwrite it.

Machine evidence is in `evidence/verification.json`, with exact inventory, per-declaration axiom result, predecessor evidence/output hashes, source search and object paths, actual header/cache selections, before/after hashes, and both logs.

Only this review directory was written. No author, canonical, reference, package or project-configuration source was modified. No agent was spawned. Review complete; no further work initiated. This is not an independent proof of recognition, smoothing, proper h-cobordism or the unconditional Poincaré theorem.
