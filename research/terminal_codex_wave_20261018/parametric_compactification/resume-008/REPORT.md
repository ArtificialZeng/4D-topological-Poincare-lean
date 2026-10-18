# Actual index-four compact-open handle deformation

The source `TopIndexHandleDeformation.lean` proves the actual top-index k=4,n=0 consumer. It starts with continuous injective maps of the literal native cube Q4 into itself, fixing its complete physical boundary. Surjectivity, homeomorphisms, inverse continuity, and the deformation are constructed. The whole source, including a nontrivial witness family, has passed the complete fresh official Lean 4.35.0 native gate with zero diagnostics. Every new compiled declaration passes the native std3 audit; the actual loader and all locked inputs match.

## Exact original space and conclusion

`EdwardsKirbyTopHandle.cube` is `{x : Fin 4 → ℝ | ∀ i, |x i| ≤ 1}`. Q4 is its actual subtype with the native topology. `Emb4Top` is the subtype of `C(Q4,Q4)` with only injectivity and `EqOn e id boundary`, where boundary is literally `{x | ∃ i, |x.val i|=1}`. Its topology is the inherited compact-open topology. No surjectivity, inverse, homeomorphism, deformation, or auxiliary certificate is part of its input data. The inclusion is a concrete element, so this space is explicitly nonempty.

`boundary_preimage_iff` proves the paper's boundary-preimage equivalence directly: if e(x) lies on the boundary, that image point is fixed, and injectivity gives e(x)=x. The converse follows from boundary fixation. Thus this condition is a theorem of the actual original embedding data, rather than a strengthened input.

The main consumer is:

```
EdwardsKirbyTopHandle.exists_top_index_handle_deformation
  (Q : TopologicalSpace.Opens Emb4Top) (hQ : inclusion ∈ Q)
```

It produces an actual open P containing inclusion and an actual continuous map `Ψ : C(P × unitInterval, Emb4Top)` with:

- Ψ(e,0)=e;
- Ψ(e,1)=inclusion on **all** Q4;
- every physical boundary point remains fixed at every time;
- the boundary-preimage iff holds at every state;
- Ψ(inclusion,t)=inclusion for every t;
- Ψ(e,t) belongs to the prescribed Q for every e and t.

All eight faces, their edges, and their corners are included in the fixed boundary. The unit cube is a closed unit ball in the **native sup norm**; no L2 ball is substituted for the cube. `mem_cube_iff` and `boundary_iff` prove the exact native norm identifications.

## Actual surjectivity before homeomorphisms

The preliminary `pasted` map takes the original embedding inside the cube and is identity outside. Its clamp is the accepted all-coordinate clamp, transported by the literal equality of the coordinate cube and `MultiCoordinateBlock.carrier Finset.univ`. This coordinate equality preserves the original points and topology; it supplies no embedding or inverse certificate.

`continuous_pasted` proves joint parameter-and-point continuity by `if_le` closed-seam pasting. At norm exactly one the clamp equals the original point and the original boundary-fix hypothesis makes the pieces equal. `pasted_injective` uses original injectivity inside and the fact that all embedding images are in the original cube; an inside image cannot coincide with a strictly exterior point.

The range of `pasted e` is exactly the union of its image of the compact original cube and the closed set `{x | 1≤‖x‖}`. Both are closed. The native finite-dimensional invariance-of-domain theorem is applied only to this continuous injective map of **full R4 into full R4**, giving an open range. Connectedness and its nonempty range give full surjectivity. No boundaryless invariance-of-domain theorem is applied to the closed cube.

`embedding_surjective` then proves actual surjectivity of e itself: a pasted preimage of a point of Q4 must be in Q4, since any exterior preimage is unchanged. `cubeHomeomorph` is constructed from this proved bijectivity and compact-source continuity/closedness. No homeomorphism is supplied as input.

## Genuine joint inverse continuity and Alexander seam

`continuous_cubeHomeomorph_symm` uses canonical `CompactEmbeddingFamily.inverse` on the actual total graph of the compact-source family. The total graph contains every parameter/image pair by the just-proved surjectivity. Its actual inverse equals the constructed cube homeomorphism's inverse by injectivity, giving joint continuity in the original embedding parameter and point. This is not a discontinuous independent selection of inverses.

Only after that proof does `whole` invoke root-accepted `MultiCoordinateBlock.identityExtension` at `I=Finset.univ`. Its input homeomorphism is the one just constructed from the original embedding. The extension agrees literally with e on Q4; `whole_fixed` proves fixation of the complete closed exterior `1≤‖x‖`. `continuous_whole` proves both joint forward and inverse continuity. The common displacement bound 2 is derived from unit-ball support, without a bound input.

`alexander e t` is the literal existing `(whole e).rescale (1-t)`. Canonical `ParametricAlexander.continuous_parametric_rescale` and its inverse theorem give actual joint continuity, including rescale time zero. Their uniform squeeze uses `‖rescale(s,x)-x‖≤|s|*2`, independent of the embedding parameter. Reversing time puts this genuine shrinking seam at deformation time one. The proof does not discard that endpoint or assume an isotopy.

The rescaled homeomorphisms fix the full native unit exterior for every unit-interval time. Injectivity then keeps Q4 invariant. Restricting them gives `deformationEmbedding`, always in the original Emb4Top. `continuous_deformationEmbedding` proves continuity into its compact-open topology from genuine joint evaluation continuity. The global map `deformation` starts at the original embedding, ends at inclusion on the whole cube, and fixes inclusion throughout.

## Arbitrary open Q and the concrete finite-handle consumer

The neighborhood P is the actual set of embeddings whose complete trajectory under `deformation` lies in Q. It is open by the compact-open `MapsTo` theorem with compact time interval. Inclusion belongs to P because its entire trajectory is inclusion. Restricting the global map to P gives the stated Ψ; no desired deformation or range-control certificate is an input.

The primary source is Edwards–Kirby, *Deformations of Spaces of Imbeddings*, printed pp71–73 (local synchronized primary text and rendered images). Its Theorem 5.1 proof constructs a finite handlebody cover, orders handles by index, and applies handle deformation steps; the compact-time neighborhood shrinking to arbitrary Q is explicit on printed p71. The present theorem supplies exactly the missing terminal index k=4,n=0 cube step in dimension four. It does not redo the accepted lower indices, prove the finite-cover/handlebody construction or the whole patching induction, or claim Theorem 5.1 globally. Root owns that globalization and canonical integration.

## Explicit nonvacuity

`exists_nontrivial_embedding` constructs a genuine boundary-fixed embedding from an actual translation by `(1/2,…,1/2)`, the existing radial compactification, and a rescale by 1/2. Its center image is `(1/4,…,1/4)`, so it is provably different from inclusion. It fixes the whole closed unit exterior before restriction to Q4. Its surjectivity is supplied by the general embedding theorem, not assumed.

`exists_nontrivial_homeomorphism_family` applies the proved deformation to that embedding and constructs an actual family of Q4 homeomorphisms with jointly continuous forward and inverse evaluations. Its initial homeomorphism differs from identity, its final homeomorphism is identity, and the whole physical boundary is fixed throughout. The result therefore is not an identity-only deformation on an empty or singleton parameter space.

## Scope and native gate

This is an author proof/verification of the actual top-index handle producer. It introduces no smoothing hypothesis and no topological4D Poincare conclusion as an input. It proves no finite-handle globalization, global Edwards–Kirby theorem, S2, Freedman product/DET, or original unconditional Poincare theorem. That original target remains incomplete. No independent peer review or root integration is claimed here.

**Author native verification PASS.** The official Lean 4.35.0 arm64 Darwin binary, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled the entire frozen mathematical source into a genuinely empty fresh output prefix with explicit `-o`. The whole-source compiler log is empty. No reference module was missing a native object, so no unchanged reference or library was rebuilt. No development object or previous own target output was on the fresh loader path.

Native `Lean.collectAxioms` selected every constant by its owning fresh module, using `setExporting false` with no declaration-name filter. All **78 declarations** passed, including **44 internal/generated entries**, of which **26 have private names**, and **34 noninternal public entries**. Only `propext`, `Classical.choice`, and `Quot.sound` occur. The gate rejects axiomatic, unsafe, partial, and `implemented_by` declarations, plus `sorryAx` and every other nonstandard axiom dependency. The loader/audit command files execute without emitting object modules.

The native loader and the recursive literal source-header inventory agree at **5547 modules**: one fresh target and **5546 reused prerequisites**. Every reused source and complete object artifact family matches exact root-accepted receipts: the canonical index-one promotion baseline (759 modules / 17975 compiled names), the independently reviewed multi-coordinate operator, and its accepted radial prerequisite. This gate does not claim to freshly rebuild or independently re-prove those earlier libraries. The actual reused source/artifact receipt coverage is **57509 distinct paths**. The current before/after lock has **57562 identical SHA-256 entries**, covering source, object/private/server/IR/ilean families where present, tools, configurations, and named receipts. The new target's actual loader path selects its new regular fresh object and the same hash as the successful compile record.

The exact source SHA-256 is `fee9ae8d2ce209f89b51abb3d95a2b2bf05d9f7d51e9b4b59df064ef469b54cc`. `SOURCE_FREEZE.json`, `source-sha256.json`, `verification.json`, and `fresh/` preserve source bytes, prerequisite provenance, native command/log records, all-declaration owner census, output hashes, and before/after input locks. There were 8 development compile attempts, including 6 failed elaboration attempts; all original logs and their source hashes are preserved under `development/` and indexed in `fresh/development-attempts.json`. These development failures are not hidden or counted as final diagnostics. The final frozen source and fresh source compile have zero diagnostics.

All writes stayed in resume-008. No canonical, author, vendor, dependency, toolchain, or earlier worker source/evidence was changed. Model: gpt-6.1-sol; reasoning effort: max. Root owns independent review and canonical acceptance.
