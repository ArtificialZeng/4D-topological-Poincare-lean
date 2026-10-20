# Genuine protected global collar of each actual next physical frontier

Task `CX-ACTUAL-GLOBAL-PROTECTED-COLLAR`. This is the actual geometric terminal obtained by applying the proved finite Connelly construction and extraction to DeepSeek's actual finite physical patch supply. The output is a one-sided global collar in the literal physical tail, with protected original support and two simultaneous physical marks.

## Exact same original data

The theorem retains ANY already selected original `F : CofinalFamily R` and its given natural index n. It introduces no replacement F, Q, exhaustion or thinning. Its spaces and support are literally

```
A = physicalTail F (n+1)
B = frontier A
X = A
e = protectedBoundaryInclusion F n : C(B,X)
Oambient = actualBand F n
         = interior (physicalTail F n) \ physicalTail F (n+2).
```

`protectedBoundaryInclusion` is the actual `frontierInclusion (physicalTail_closed F (n+1))`. Its closed embeddedness is proved internally, using the previously proved literal inclusion theorem. The final theorem assumes neither a desired e nor an embedding certificate nor a `CompactSpace` instance for B.

## Actual terminal theorem

Namespace `Poincare4D.ActualGlobalProtectedCollar`, module `ActualGlobalProtectedCollar`. Under the existing original-realization manifold context, the only explicit inputs of `exists_actual_global_protected_collar` are F and n. It constructs

```lean
∃ c : C(frontier (physicalTail F (n+1)) × CollarTime,
        physicalTail F (n+1)),
  IsOpenEmbedding c ∧
  (∀ b, c (b,zeroTime) = protectedBoundaryInclusion F n b) ∧
  (∀ q, c q ∈ range (protectedBoundaryInclusion F n) ↔ (q.2 : ℝ) = 0) ∧
  (range (fun q => (c q : CappedCylinder (U : Set P))) ⊆ actualBand F n) ∧
  (∀ q, (c q : CappedCylinder (U : Set P)) ∈ range (bottom (U : Set P)) ↔
        (q.1 : CappedCylinder (U : Set P)) ∈ range (bottom (U : Set P))) ∧
  (∀ q, (c q : CappedCylinder (U : Set P)) ∈ range (top (U : Set P)) ↔
        (q.1 : CappedCylinder (U : Set P)) ∈ range (top (U : Set P))).
```

`CollarTime` is the existing actual `[0,1)` subtype, and `zeroTime` is its existing zero. The image is open in **X**, as required for a one-sided collar; ambient W openness across both sides of the frontier is not asserted. Both physical laws concern the SAME c.

## Fully supplied construction, without desired geometry inputs

1. Consume DeepSeek DS157's actual theorem `exists_actual_finite_physical_collar_cover F n`. Its ONE returned finite index set, centers, records d_i and cutoff family l_i are retained. No new finite cover or lambda-existence proof is repeated.
2. Use precisely `K_i = d_i.carrier`, `h_i = d_i.collar`, and `V_i = d_i.inner`. Closedness of K_i follows from the actual compact carrier in the Hausdorff frontier. Zero sections, closed embeddedness, relative-open image and the full closed-product support come from those SAME d_i fields.
3. Convert DS157's exact real coefficient-zero boundary law to the required interval-subtype-zero law. This is a subtype equality conversion, not a changed boundary condition.
4. Closed support subordination yields zero cutoff outside V_i through the existing `cutoff_zero_of_not_mem`. Bounds and the actual peak property are the SAME l_i outputs supplied by DS157.
5. Build ONE G using the already compiled `finitePushHomeomorph`. Its internally proved graph law `G(e b) = mappingCylinderProduct e (b,1)` is explicitly retained and passed to extraction. The root's actual support `O_X = Subtype.val ⁻¹' actualBand F n` contains every original h_i image by `d_i.controlled`; the proved finite-push support law gives literal original-point fixation outside O_X.
6. Apply the two actual d_i marker laws to that SAME G, using the two literal preimage subsets of X. They do not trigger independent selections of G.
7. Define ONE `c = extractedCollar e G`. The existing proved extraction supplies its open embedding, original zero-section, exact boundary preimage, common support inclusion and both physical laws. The output is a real continuous map and a true open embedding, not a proposition asserting an assumed collar exists.

## Provenance and checking

- Actual local closed physical collar data: Codex internal source, root commit `c10d3399ee2c74fee53f5be4688e983d1b65ee6a`.
- Actual finite cover with the SAME-index peaked cutoffs: external **DeepSeek** DS157. Its final source/object were author compiled and read-only consumed here; the root host binds its Git identity after the active author's handoff.
- True finite Connelly homeomorphism, original boundary graph, common support and marker laws: Codex internal source, root commit `7022f5089dd11fff26cdf5785f81ade724fee98b`.
- Existing terminal extraction: Codex internal source, root commit `dd1cb04ed877633dda3f3cbace45f4ac65c3c60d`.
- Strict actual tail and protected-band prerequisites retain their existing root/DeepSeek provenance. They are not new work or new assumptions in this packet.

Official Lean4.35.0 `ActualGlobalProtectedCollar-002` compiled with exit0 and an empty log. The first attempt exposed only an incomplete search-path union; paths from the existing frozen finite-push and extraction environments were merged without rebuilding dependencies, and the unchanged mathematical source then passed. The failed receipt is preserved. The ONE all-owned transitive axiom and safety audit, source hashes and actual final receipts are in REPORT.json and READY_FOR_COMMIT.json.

The fresh independent `connelly_global_semantic_review` author was notified immediately after this first real terminal pass to include same-F, original n+1, exact band, zero-section and simultaneous-marker semantics in its existing milestone review. Author compilation alone does not claim that independent acceptance already occurred.

## Scope

The new theorem closes the requested actual local-to-global one-sided protected frontier collar construction. It does not prove a global product of W, a two-sided ambient bicollar, a smooth collar or rounding, an ambient equivalence from the old tail to the enlarged tail, handle exchange, Whitney moves, DET, Casson standardness or the original Poincaré theorem. Only this packet was written; no Git, Engine, UI, DS157 source, earlier proof source or other worktree was modified.
