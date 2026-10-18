# Independent review: both actual end-fixed proper strong deformations

**FINAL PASS — three complete fresh sources and all 18 public declarations.** All three source bodies and the single private `compact_lower_box` proof were read, together with the HANDOFF, source freeze and successful author evidence. The already accepted top construction and the relevant standard radial inverse/properness definitions were checked at their new uses. No mathematical defect, assumed strong deformation retraction or hidden product/smoothing input was found.

## Frozen source scope

| Source | Public | Private | SHA-256 |
|---|---:|---:|---|
| `CollaredCapSlide.lean` | 16 | 0 | `61fbeb01f50d4f42ec1f7db3db3b59ece29160614872eea58e31cf4986eac314` |
| `CappedBottomDeformation.lean` | 1 | 1 | `8d1653f52b9adb24923ff9f277b7631799255cbb6626d5bb31d8b7ebb284abd0` |
| `ActualBothStrongDeformations.lean` | 1 | 0 | `5fa1f871d2669b4d27ce468e0f9d963ccc8b87deb4e76ed2f965233eb188d526` |

`evidence/inventory.json` gives every qualified declaration. There are no structures containing hidden geometric fields. No author or old proof source was modified.

## The collared radial homeomorphism has an actual inverse

The modified height is `c(t) = max(2t-1,0)`. It lies in I, is continuous, is strictly below one when t is below one, and equals zero on the **entire** lower half t ≤ 1/2. A capped point at original height t is first interpreted at height c(t) for the original radial coordinate, while its actual product height remains t.

`collaredCapUnradial` applies the old explicit radial inverse at c(t), then restores the actual height t. At t < 1 the result is automatically in the capped space; at t = 1, c(t) = 1 and the original inverse's cap membership supplies the required spatial unit-cap condition. Both inverse identities are proved from the old `standardCapEquiv` inverse formulas, with the appropriate modified and original heights distinguished. Both directions are continuous. Thus `collaredCapEquiv` at line 62 is a homeomorphism, rather than an assumed radial coordinate system or a map with an unproved inverse.

On the lower half, the modified radial denominator is one, so `collaredCapRadial_low` is actual equality with the spatial coordinate. During the bottom slide the new height `(1-s)t` remains in this same lower half. `collaredBottomSlide_low` at line 122 therefore proves **purely vertical motion for every s and every lower-half point**, not just stationarity at t = 0. The entire model slide is proper as the conjugate of the already proved compact-time product slide by a genuine homeomorphism.

## Stage A: the inverse homotopy is corrected at the bottom

In `capped_bottom_strong_deformation` at `CappedBottomDeformation.lean:34`, put

```text
μ(t) = min(2t,1),
τ(s,t) = 1 - s μ(t).
```

The range and continuity of τ are proved. The actual inverse homotopy H runs from GF to identity, so `τ(0,t)=1` makes A start at identity. `τ(s,0)=1` fixes **every bottom point** throughout A. At s = 1, its spatial value is H(1-2t,x) below t = 1/2 and GF(x) above that height. The original cylinder height t is retained.

The map `J(s,w) = (τ(s,height(w)),w)` is proper because its composition with the continuous second projection is the proper compact-time projection. The lifted H is proper on the whole cylinder by the existing exact-cap-preimage lemma. Their composite proves whole-cylinder properness of A. No slice-properness inference or injectivity of J is assumed.

## Stage B: exact seam matching and whole-cylinder properness

The lower formula Blo retains spatial value H(τ(1,t),x) and changes height to `(1-s)t`. The upper formula Bhi is the actual proper composite G-lift ∘ collared model slide ∘ F-lift. Both are defined as genuine continuous maps to the literal capped space, using the exact cap-preimage identity for H when necessary.

At t = 1/2, τ(1,t) = 0, hence the lower spatial value is GF(x). The entire lower-half model-slide identity makes the upper spatial value the same GF(x), for **every** s. Both heights are `(1-s)t`. This proves `hseam` on the full seam and justifies continuous pasting. It is not only a match at the start or finish of the homotopy.

The resulting B starts at the actual endpoint K of A. On its lower branch this follows directly from the same H-time; on its upper branch it follows from the model slide starting at identity and τ(1,t)=0. At the bottom, τ(1,0)=1 and all heights remain zero, so every bottom point is fixed for the entire B. Both branches finish at height zero.

The proof of `hB` is genuinely uniform. For compact C in W, take its compact spatial projection Cx. The set

```text
D = snd '' (H⁻¹(Cx))
```

is compact because the **whole** H : I × X → X is proper. A lower-branch preimage of C has spatial coordinate in D and original height at most 1/2. The private `compact_lower_box` proves this box is actually compact in W: its image in X × I is exactly D times the closed lower interval, which lies wholly below the deleted top face. There is no invalid use of a generally nonproper spatial projection from W.

The upper-branch preimages lie in `Bhi⁻¹(C)`, compact by the proper composite model map. Consequently the complete B-preimage is a closed subset of the union of that compact set and the compact-time lower box. This proves properness of B on the full I × W. The argument does not require separately proper time slices or presume that lower and upper pieces of an arbitrary open subspace are compact.

## Exact bottom retraction and relative concatenation

The retraction r is defined as the spatial coordinate of B(1,w). The proven endpoint height zero makes the endpoint exactly `bottom U ∘ r`. `hBfix` gives the exact continuous-map identity

```lean
r.comp (bottom U) = ContinuousMap.id X
```

rather than merely an inverse homotopy.

A fixed-time inclusion w ↦ (1,w) is proper; composing it with the full proper B makes the endpoint map proper. The established Hausdorff criterion then proves proper r from the continuous bottom inclusion and the proper composite `bottom ∘ r`. This does not circularly assume properness of bottom. Bottom properness is independently proved using the continuous spatial projection and its identity composite.

The relative deformation is the actual concatenation A.trans B', oriented identity → K → bottom∘r. Whole-cylinder properness follows from the proved proper concatenation lemma. Both concatenation branches retain all bottom points, giving an actual `HomotopyRel` on the **entire range of bottom** for every time. No HEP, old SDR or desired fixed homotopy is supplied by the caller.

## Original h,p produce both deformations on one actual U,W

`exists_actual_both_strong_deformations` at `ActualBothStrongDeformations.lean:15` accepts only the original Hausdorff charted four-manifold, `h : M ≃ₕ Sphere4`, and p. The local charted/locally compact puncture instances are constructed. It obtains **one tuple U,F,G,H** from the independently accepted stationary-unit-cap producer, including its actual closed four-disk embedding and its exact interior image U. The disk center proves U nonempty.

That same tuple is passed to the new bottom theorem and the previously independently reviewed top theorem. Both outputs therefore use exactly the same literal `CappedCylinder U`, with exact retractions and all-map properness. The top stationarity and cap inverse formulas are produced by that actual original-hypotheses construction, not added at the final endpoint.

These are **two different homotopies**: the bottom one fixes its entire bottom image, and the top one fixes its entire top image. The statement does not claim that one homotopy retracts onto both ends or fixes both ends while ending in only one of them. It also does not identify its chosen cap definitionally with a cap selected independently by some older existential theorem.

## Independent compilation, axioms and provenance

Execution **61081** finished with exit **0**. All three complete sources were compiled in dependency order from a new empty `evidence/objects/`, with empty diagnostic logs and zero warnings. All 18 public definitions/theorems were queried; each uses exactly `Classical.choice`, `Quot.sound`, and `propext`. The one private helper is checked by the full source compilation and was read. The public inventory matches the author inventory exactly.

All three author target objects are excluded from the allowed path and no target-module fallback exists. The **three top predecessor objects** are this reviewer's accepted independent outputs, not author top objects. Together with the earlier independent core/proper/capped prerequisites, **20 already reviewed research objects** are reused at their exact recorded source/object hashes and successful independent build commands. Their selections agree with the successful author's actual old-cache choices. All reused caches remain read-only.

Actual recursive header resolution includes automatic Init: **6076 source headers / 6073 reused old objects**. This is a fresh build of the three targets, not a rebuild of all dependencies. **12217 source/object/configuration/toolchain/control hashes** match before and after. There are no unresolved imports, missing objects, forbidden proof tokens or new-source fallback objects. The final target hashes match the supplied author freeze.

See `evidence/verification.json`, `inventory.json`, `cache-reuse.json`, `freeze-input.json`, `resolved-header-sources.json`, the actual environment, logs and both hash snapshots. Only this assigned peer directory was written; no author source/evidence/freeze, old cache, canonical/reference source or package configuration was modified. No additional agent was started.

## Remaining scope

This closes the actual bottom-fixed strong-deformation construction, and supplies both exact, end-relative, whole-cylinder proper deformations on the same constructed W. It does not construct a compatible smoothing, proper Morse/handle structure, handle exchange/cancellation, W product homeomorphism, Casson standardness, DET or the original Poincare theorem. The HANDOFF states these limits correctly.
