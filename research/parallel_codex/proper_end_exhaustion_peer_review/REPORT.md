# Independent review: simultaneous controlled end exhaustion

**FINAL PASS — two fresh complete sources / all three public declarations.** Both sources and the complete private one-step proof were read. No mathematical or interface defect was found in the frozen statements.

## Frozen sources

| Source | SHA-256 | Public / private |
|---|---|---:|
| `proper_end_exhaustion/ControlledExhaustion.lean` | `d4f6fa585fbf14883f81b1d564d769bc14dc80f711829c12b007a49dca48b689` | 2 / 1 |
| `proper_end_exhaustion/ActualControlledEnds.lean` | `6ee1428480ea61c9b14f8608e44b430c650cf75a5623501874d91b1f5dd231dc` | 1 / 0 |

The public declarations are `Poincare4D.ProperEndExhaustion.StepControl`, `exists_controlled_exhaustion`, and `exists_actual_controlled_ends`. The private helper is `exists_step`.

## Mathematical audit

`StepControl` (`ControlledExhaustion.lean:20`) expresses exactly five conditions between K and L: both full-time maps H/J take points outside L outside K; loops outside L in W contract outside K; loops in P/Q whose actual end images avoid L contract with their end images avoiding K. The path-homotopy conclusions fix the actual loop basepoint. The end conditions are about the actual inclusion images, not about unrelated compact sets in the ends.

The one-step construction (`:31`) really produces these conditions. It applies SCI in W to K, and SCI in P/Q to the compact proper preimages of K. Its compact bad set is the union of K, the required initial-exhaustion set C, the three SCI barriers (the end barriers mapped into W), and both projected sets `snd '' (H ⁻¹' K)` and `snd '' (J ⁻¹' K)`. The last two sets are compact by **whole-cylinder properness** of H/J. They yield simultaneous avoidance for every time; no uniform conclusion is inferred merely from proper slices. Weak local compactness then supplies a compact L whose interior contains that entire bad set. For each end, avoidance of L forces avoidance of the original SCI barrier through its actual inclusion. No embedding assumption is required for this argument, and none is tacitly used.

The recursion (`:69`) starts with the empty compact set and repeatedly applies that step while also including `C n`. The native `CompactExhaustion` fields are all proved: compactness at each stage, `E n ⊆ interior (E (n+1))`, and union equal to the whole space. The latter follows from `C n ⊆ E (n+1)` and the original exhaustion's cover. Thus this is an actual compact exhaustion with consecutive-stage control, not an abstract existence predicate or a choice of separate incompatible sequences for the five conditions.

The actual theorem (`ActualControlledEnds.lean:17`) takes only the original topological/T2/charted M, `h : M ≃ₕ Sphere4`, and p. It calls the reviewed `exists_actual_W_package h p` once and retains its **same U/W**, Euclidean cap homeomorphism, contractibility, both end inverse maps, and all four whole-cylinder proper inverse homotopies. SCI in P is the canonical puncture result; SCI in W is the actual package output. SCI in U (`:43`) is transported in the correct direction, with X=U, Y=W, f=top, g=s, and the **U-side** proper homotopy `T : s ∘ top ~ id U`. The two maps used for tail control are the W-side R and S. Their full properness is retained in the returned data.

Local compactness of P is derived from its actual open-manifold charted structure; local compactness of W comes from its literal openness in `P × I`. Canonical second countability supplies a native initial exhaustion. No smoothing, desired product, desired exhaustion, or extra geometric certificate is an input to this actual theorem.

## Relation to the printed argument and remaining scope

The read-only primary text `research/sources/freedman1982.txt:3446–3463` (printed p.440) arranges uniform control of two proper deformation retractions and contractions of loops in the ambient tail and both end tails at consecutive levels. The new statements provide the corresponding **compact-set tail-control component**, genuinely instantiated on the actual cobordism.

They do **not** construct the paper's proper Morse function, choose regular values or regular frontiers, identify the resulting compact sets with regular Morse sublevels, or produce the later connectivity and handle-exchange improvements. R/S are the proved proper inverse-composition homotopies; they have not been strengthened here to end-fixed strong deformation retractions. The source does not claim otherwise. No proper-product, smoothing, Casson/DET, or unconditional original endpoint is proved by this batch.

## Independent checks and provenance

The independent checker `verify.py` completed in execution session **79705**, exit **0**. `evidence/verification.json` records the final result and exact commands.

- Both sources were recompiled in dependency order from an initially empty `evidence/objects/`, with official Lean 4.35.0. Both whole-source logs have **zero bytes** and zero warnings.
- All three public declarations were individually queried, each using exactly `propext`, `Classical.choice`, and `Quot.sound`. The private one-step proof is also kernel-checked as part of the whole source and consumed by the public theorem.
- All author research object paths were removed. Neither new module has any permitted object fallback. Exactly **21** actual research prerequisites were selected from this reviewer's successful independent outputs: the previously reviewed twenty, plus **only `ActualWPackage`** from the round-four batch. `ActualProductConsumer` is neither imported nor selected. These old objects were not rebuilt or counted as new review scope.
- Every selected predecessor source matches its independent source freeze, and its object comes from a successful prior independent build command. The exact sources, object hashes and evidence paths are in `freeze-input.json`. `cache-reuse.json` identifies every selected transitive object and its actual source.
- Recursive import resolution covers **5928 source headers** and **5926 reused objects**. There are no unresolved imports, missing reused objects, forbidden proof tokens or new-source object fallbacks.
- **11922** actual source/object/configuration/toolchain/control hashes are identical before and after. Both new frozen hashes and the twenty-one prerequisite source hashes remain unchanged. The primary-text file read for the scope check is included in the hash record.

Only this peer-review directory was written. No author source/evidence, canonical or reference source, configuration, or another live branch was changed. No additional agent was spawned.
