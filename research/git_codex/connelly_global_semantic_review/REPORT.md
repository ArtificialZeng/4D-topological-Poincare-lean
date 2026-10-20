# Bounded independent semantic review: actual finite Connelly construction

Date: 2026-10-21. Reviewer: fresh internal Codex semantic reviewer, not an author of the reviewed mathematics.

**Decision: PASS for the generic finite local-data → actual G → collar-extraction chain.** I found no substantive mathematical or interface defect in the source inspected. This is a bounded semantic decision, not a new compiler/axiom gate and not acceptance of an original-W terminal application or of Freedman's theorem.

## Scope and evidence

I read the actual mathematical sources of:

- `connelly_single_patch_extension/source/`, assigned frozen source commit `99423db3264d80bc4fa4ebb1843d2c23676b6650`;
- `connelly_expanded_regions/source/`, assigned commit `a0c0c996c6451b33267b18aaa124a285edf3ae22`;
- all four mathematical modules in `connelly_finite_push_assembly/source/`, subsequently reported frozen by root at `7022f5089dd11fff26cdf5785f81ade724fee98b`;
- `connelly_collar_extraction/source/`, assigned commit `dd1cb04ed877633dda3f3cbace45f4ac65c3c60d`;
- the direct fiber formula, finite lowering, peaked cutoff, actual adjoined-H, quotient-open-patch, and closed-region-pair pasting sources needed to check their substantive uses.

I also read the saved primary-source account `relative_collar_gluing_source/REPORT.md`, the local `AGENTS.md`, and the project goal/collaboration/milestone-validation policies. No new literature search was necessary. The assigned commit identities above are provenance supplied by root; I did not use Git to revalidate them.

For the downstream connection I read `actual_frontier_closed_collar_data/source/ActualFrontierClosedCollarData.lean`, `MarkedClosedCollarPatch.lean`, the actual `ClosedCollarPatch` construction, DS156's `ActualProtectedCollarSupports.lean`, the definitions of `physicalTail`/`physicalRefinement`, and the current DS157 `ActualFinitePhysicalCollarCover.lean` including CP1–CP3. This application material is distinguished from the frozen generic decision below.

No mathematical source was edited. No Lean process, rebuild, hash census, Git, Engine, UI, or external session was operated. This report is my only written artifact.

## Exact accepted generic input boundary

In namespace `Poincare4D.ConnellyFinitePushAssembly`, the actual final constructor is `finitePushHomeomorph` (`FinitePushHomeomorph.lean:85`). Its inputs are arbitrary topological B and X, an actual continuous closed embedding `e : C(B,X)`, a finite family of closed base subsets `K i`, actual continuous maps `h i : C(K i × I,X)`, and:

```lean
∀ i (b : K i), h i (b,0) = e b.val
∀ i, IsClosedEmbedding (h i)
∀ i (q : K i × I), h i q ∈ range e ↔ q.2 = 0
∀ i, IsOpen (U i)
∀ i, U i ⊆ K i
∀ i, IsOpen (h i '' {q | q.1.val ∈ U i ∧ (q.2 : ℝ) < 1})
l : Fin n → C(B,ℝ)
∀ i b, l i b ∈ Icc (0:ℝ) 1
∀ i b, b ∉ U i → l i b = 0
∀ b, ∃ i, l i b = 1
```

The output is literally `X ≃ₜ DifferentialGeometry.Topology.MappingCylinder e`. There is no desired global G, region homeomorphism, collar, seam-fixing certificate, global image certificate, terminal-depth assertion, global support law, or global marker law among these final inputs. A finite family of genuine h_i and actual peaked cutoffs is a legitimate finite collaring input; producing that family from the original physical geometry is a separate node.

## Interface decisions

| Interface | Decision | Substantive check |
|---|---|---|
| Signed adjoined H and quotient seam | PASS | Negative signed time s maps to attached height -s; nonnegative time maps to original(h(b,s)); h(b,0)=e(b) proves equality at zero. |
| Actual H closed embedding | PASS | Injectivity excludes positive-time hits on e(B) via the original h boundary law; closedness is proved by the two actual closed-half images. No desired H embedding is supplied. |
| Open local H region | PASS | Openness is derived by quotient preimages from the original open h-image. Compatibility `e ⁻¹' V = U` is proved using the boundary law and injectivity of e. |
| Expanded-region/image/graph invariant | PASS | The literal set is original X union product points `u ≤ -a(b)`; the actual signed H-preimage is `a(b) ≤ s`. The graph is attached `(b,-a(b))`, with the same base b. |
| Local affine homeomorphism/inverse | PASS | The exact old fiber is `[a,1]`, the new fiber is `[lowered a l,1]`; the proved stretch/unstretch are continuous inverses with positive denominators. |
| Actual seam and off-patch gluing | PASS | Seam points have zero cutoff or top height 1. Both cases fix the explicit stretch. Region equality outside the actual H interior is proved from changed-fiber control. |
| Pair-paste inverse and continuity | PASS | Closed-region pair pasting proves both inverse identities; inverse seam fixation is derived. Continuity is finite closed-set pasting on the original source subtype. |
| Finite dependent recursion and SAME depth | PASS | `composePrefix` is genuine `Nat.rec`, composing the previous prefix with step k. Stage depth is definitionally the real value of the already proved `finiteBoundedDepth`. |
| Terminal stage and graph | PASS | Peak coverage implies the recursive depth reaches -1 by step n and stays there. The last region is proved to be the whole same cylinder; e(b) goes to literal `(b,1)`. |
| Exact common-support identity | PASS | The whole H image retracts into O, including its negative half via e(b)=h(b,0). Every stage fixes a point whose retract is outside O; the finite prefix propagates the literal equality. |
| Arbitrary marker, both H halves, SAME G | PASS | A single G independent of E preserves retract-marked membership iff. H's negative half retracts to e(b); the positive half uses the actual whole-product h marker law. |
| Positive-cylinder extraction and open image | PASS | The reflected clock is `1-t` on `[0,1)`, strictly positive. Its image is exactly the complement of original X, and hence open. |
| Original zero section and time-zero boundary characterization | PASS | The graph law gives c(b,0)=e(b); injectivity of the extracted open embedding yields `c(b,t) ∈ range e ↔ t=0`. |
| Extracted support and marker laws | PASS | Outside-O identity excludes a collar point outside O by positive/original disjointness. The arbitrary marker iff descends along the literal cylinder retract. |

## Key mathematical checks

`expandedRegion e a` uses attached positive height u and the inequality `u ≤ -a(b)`. Thus the initial signed depth a=0 gives exactly original X, while a=-1 gives the full cylinder. This orientation agrees with `graphPoint e a ha b`, the negative H clock, the affine lower boundary, and the reflected extraction clock. There is no interchange of an actual negative normal coordinate in W with the new formal negative collar.

`epigraphRegionHomeomorph` is obtained from the actual H-coordinate embedding and an independently proved range equality. `localRegionHomeomorph` conjugates the explicit fiber homeomorphism by those actual coordinate homeomorphisms. It does not assume an equivalence between local regions. The formulas have no endpoint singularity: `1-a>0` for a≤0, and `1-lowered(a,l)>0` for the lowered depth in [-1,0]. The fixed height is the top signed slice 1; the bottom a maps to the actual lowered graph.

The delicate outside-agreement proof is substantive. A point newly added to the global expanded region must be over a base where lowered depth differs from old depth. A base outside U has zero cutoff, so a changed base lies in U. Its negative H-coordinate has signed time at most zero and therefore strictly below 1, placing it in the proved open H patch. Consequently no new-region discrepancy can occur outside the H interior. This supplies precisely the hypothesis needed by the closed-pair pasting theorem.

In `ActualFinitePatchSteps`, `Stage_eq_boundedDepth` is rfl. The target correction in `oneStepAt` is only a `Homeomorph.setCongr` from the already proved recursive successor formula; it does not modify the ambient point. `actualStep` uses the actual finite-index step below n and the original zero-extension identity after n. `composePrefix` has the correct successor formula `step k (previous z)`. No unrelated stage sequence or assumed terminal region is substituted.

For support, `adjoined_range_retract_mem` explicitly handles the entire H range: h_i values are in O by the supplied common local control, and the negative half retracts to e(b)=h_i(b,0), also in O. The global theorem is the exact identity

```lean
finitePushHomeomorph ... hpeak x = mappingCylinderOriginal e x
```

for x∉O, rather than just an image inclusion or pointwise identity after retract. For markers, `finitePushHomeomorph_marked_iff` gives, for the same G,

```lean
mappingCylinderRetract e (G x) ∈ E ↔ x ∈ E
```

from `∀ i q, h i q ∈ E ↔ e q.1.val ∈ E`. E is arbitrary and absent from the construction of G. Hence both physical markers may be applied to one G without choosing separate witnesses.

The extraction `extractedCollar e G` is literally `G.symm(product(b,1-t))`. `range_positiveProduct` is proved using actual quotient representatives and the existing product/original seam characterization; openness is obtained as the complement of the original summand's closed range. It is not inferred from a whole-product closed embedding alone. `extractedCollar_boundary_iff` follows from zero-section equality and injectivity, so there is no supplied desired boundary-image law hidden in the extraction.

## Current actual-geometry connection, separate from the generic PASS

**Source-level PASS:** `Poincare4D.ActualFrontierClosedCollarData.exists_actual_closed_physical_collar_patch` has the faithful type

```lean
(D : FiniteStageGeometry R low mid deep hmd)
(Q : FinitePhysicalRetainedFamily (stageFamily D))
(x : frontier (actualTail D Q))
(O : Set (CappedCylinder (U:Set P)))
(hO : IsOpen O) (hxO : (x : CappedCylinder (U:Set P)) ∈ O) →
∃ d : ClosedCollarPatch (actualTail D Q) (actualTail_closed D Q) O x,
  (∀ z, d.collar z ∈ range (boundaryInclusion D Q) ↔ (z.2:ℝ)=0) ∧
  (∀ z, d.collar z ∈ bottomMark D Q ↔
    boundaryInclusion D Q z.1.val ∈ bottomMark D Q) ∧
  (∀ z, d.collar z ∈ topMark D Q ↔
    boundaryInclusion D Q z.1.val ∈ topMark D Q)
```

One controlled-band collar supplies all marks at once. The generic marked lemma is instantiated with Bool-indexed bottom/top sets before choosing d. The actual atlas cases use the same D and Q, including the complementary physical-marker emptiness in the bottom/top chart cases. The whole closed collar product, not just its zero slice, has both marker laws. `ClosedCollarPatch` supplies a compact carrier, open inner patch, inner⊆carrier, actual closed h-embedding, actual zero, original-side openness and control in O.

**Source-level PASS, packaging status separate:** DS157's current exact terminal identifier is
`Poincare4D.ActualFinitePhysicalCollarCover.exists_actual_finite_physical_collar_cover`.
It supplies finite centers and ONE finite family d of these actual patches for `physicalTail F (n+1)`, with common O=`actualBand F n`, all inner patches covering the actual frontier, both literal ambient bottom/top iff laws, and SAME-index cutoffs l with closed supports in the chosen inner sets, values in [0,1], and a peak 1 at every frontier point.

CP1 fixes `D := F.stage (n+1)` and `Q := physicalRefinement D`. The definitions show `actualTail D Q` is exactly `Aphys D = physicalTail F (n+1)`. It uses the exact DS156 theorem `physicalFrontier_next_subset_actualBand F n` and exact open set `actualBand F n`; no new cofinal family or support is chosen. CP2 chooses one patch at each frontier point, then restricts those same witnesses to a finite subcover. CP3 obtains cutoffs on that same finite family from `exists_peaked_cutoffs_of_compact_finite_cover`. Thus the raw-field match to the accepted generic constructor is faithful; the support-to-zero condition follows from the existing `cutoff_zero_of_not_mem`.

I read DS157 build001/build002 JSON, which both record exit code 0. Root separately reported successful CP1/CP2 development runs and ongoing final packaging/CP3 work. I did not establish which frozen source each receipt finally binds, rerun the compiler, or perform DS157's final author audit. Consequently this paragraph accepts the inspected source-level connection and does not upgrade an unfinished author packet to an accepted actual terminal.

**MISSING / not reviewed as an application artifact:** at the final directory check, `research/git_codex/actual_global_protected_collar/source/` did not yet exist. Therefore no actual-W terminal Lean identifier/type is available here to quote or accept; I do not invent one. The still-to-be-reviewed concrete consumer must instantiate ONE actual G with the DS157 SAME F, SAME tail `physicalTail F (n+1)`, SAME O=`actualBand F n`, and both literal physical markers, then invoke the extraction theorems for that G. This is a pending application artifact, not a missing hypothesis in the accepted generic G construction. A later append may review only this new consumer without repeating the unchanged dependency review.

## Compilation and acceptance limits

I inspected source proofs independently of author reports. The existing finite-assembly receipts I read record successful mathematical compiles `FiniteExpandedComposition-002`, `ActualFinitePatchSteps-002`, `ActualFinitePatchSupport-001`, and `FinitePushHomeomorph-002`, plus an exit-0 `Audit-001`; the sources were not rebuilt by this reviewer. Frozen predecessor author reports separately state their official Lean 4.35.0 and standard-three-axiom results. This review does not replace root's coordinated terminal transitive-axiom/frozen-source milestone check.

No desired G/collar/seam/region-image/terminal-depth assumption is present in the final generic constructor. No concrete defect or missing generic Lean interface was found. Actual compact-family production/final packaging, the actual-W application, rounding, relative exchange, Whitney/DET, proper product, and the original Freedman/Poincaré theorem remain distinct from this bounded PASS.

## Append: actual protected physical-tail application

This append is part of the same bounded milestone review. It supersedes only the earlier application-artifact MISSING/pending status. The generic PASS and its unchanged dependency review are retained without a repeated build or census.

**Actual scoped decision: PASS.** I read the complete newly available `actual_global_protected_collar/source/ActualGlobalProtectedCollar.lean`, its author report, and its `Audit.lean`. I also read the existing primary002 and Audit001 receipts/logs. No substantive semantic defect or missing application interface was found. The actual local-to-global protected one-sided collar is now an actual theorem in this inspected source, rather than a conditional extraction waiting for a supplied G.

Root identifies the actual DS157 supplier packet by host commit `361834535f3aec1041245dd3ccc69eb8dc7d9f21`. Its final packaging and audit are now reported complete, superseding the earlier packaging-status reservation. The actual-terminal author supplied source identity `4cc3594423813c723d59a700c544a2c36f5ec8d0b7a82db16e8e67391413770c`; this identity is reported provenance, not a hash recalculated by this reviewer. The source was read directly in the assigned worktree.

The exact terminal identifier is `Poincare4D.ActualGlobalProtectedCollar.exists_actual_global_protected_collar`. Under the existing original-realization manifold context its only explicit input binders are `(F : CofinalFamily R) (n : ℕ)`. Its type is:

```lean
∃ c : C(frontier (physicalTail F (n+1)) × CollarTime,
        physicalTail F (n+1)),
  IsOpenEmbedding c ∧
  (∀ b, c (b,zeroTime) = protectedBoundaryInclusion F n b) ∧
  (∀ q, c q ∈ range (protectedBoundaryInclusion F n) ↔ (q.2:ℝ)=0) ∧
  (range (fun q => (c q : CappedCylinder (U:Set P))) ⊆ actualBand F n) ∧
  (∀ q, (c q : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
        (q.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
  (∀ q, (c q : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
        (q.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)))
```

| Actual application interface | Decision | Evidence in the actual proof |
|---|---|---|
| SAME originally selected F and original index | PASS | The proof calls `exists_actual_finite_physical_collar_cover F n`; no `exists_cofinal_family`, replacement family, new Q, exhaustion or thinning is chosen. |
| Literal next physical tail and boundary | PASS | All target subtypes are `physicalTail F (n+1)`. `protectedBoundaryInclusion F n` is definitionally `frontierInclusion (physicalTail_closed F (n+1))`, and its closed embedding is internally supplied. |
| SAME finite patches and cutoffs | PASS | The one DS157 tuple is unpacked once. K/h/V are exactly each returned d's carrier/collar/inner; l, bounds, support and peak are exactly the returned family. Carrier closedness follows from its compactness in the Hausdorff actual frontier. |
| Faithful real/interval zero law | PASS | `hb` converts DS157's `(q.2:ℝ)=0` to `q.2=0` with `Subtype.ext`, and converts back with `congrArg Subtype.val`. It does not weaken or replace the boundary condition. |
| Cutoff seam internally supplied | PASS | `hsupport` follows from the same closed support inclusion `hs i` via `cutoff_zero_of_not_mem`; it is not a new premise. |
| Actual G and original graph | PASS | ONE G is constructed by `finitePushHomeomorph` from those actual fields. `hgraph` is the proved pointwise identity `G (e b)=product(b,1)` on the original b and is passed directly to extraction. |
| Typed support and ambient whole-range control | PASS | `OX : Set (physicalTail F (n+1))` is exactly `Subtype.val ⁻¹' actualBand F n`. Every h-image is in OX by d.controlled. The proved finite-G outside identity gives hfix. The extraction support theorem yields all c-values in OX, which is precisely the stated ambient range inclusion. |
| BOTH physical markers on SAME G and c | PASS | Eb/Et are the two literal ambient bottom/top preimages in the same X. hEb/hEt come from the same d tuple; hGb/hGt are the same G's two instances of arbitrary-marker iff. One `c := extractedCollar e G` supplies both final laws. |
| True one-sided open collar and original zero/boundary laws | PASS | The final witness is the actual continuous c. Its open embedding, exact original zero section, and range-e iff clock zero are supplied by the already reviewed extraction with that actual G and hgraph. |

The support conclusion is correctly typed as the range in ambient W of the composite `q ↦ (c q : W)`, while `IsOpenEmbedding c` is in X=A. Thus the theorem proves a one-sided collar of the actual physical frontier inside the literal closed tail. It makes no unsupported claim that this image is open across both sides in ambient W. `CollarTime` and `zeroTime` are the same previously reviewed `[0,1)` and its zero; no new clock is introduced at the application step.

I directly read primary `ActualGlobalProtectedCollar-002.json`, which records exit 0, and its empty log. `Audit-001.json` also records exit 0. Its existing log lists all four declarations owned by `ActualGlobalProtectedCollar`, including the generated inclusion proof, with only `propext`, `Classical.choice`, and `Quot.sound`; the audit source rejects owned axioms, unsafe, partial and implementedBy declarations and runs three explicit axiom queries. These are the existing author compiler/audit results, read without another Lean invocation. Mathematical acceptance here follows from the independently inspected actual statement and proof connections as well as that existing author evidence, not compilation alone.

The previously pending actual scoped target is therefore semantically closed: ANY already selected original F and n internally supply one true global protected one-sided collar of `frontier (physicalTail F (n+1))`, with its whole image in the SAME `actualBand F n`, exact original zero/boundary behavior, and BOTH literal end markings on that SAME collar. No desired G, finite-cover existence, desired collar, `CompactSpace` input, separate global support certificate, or separate marker certificate is left as a terminal premise.

This PASS is limited to that actual one-sided collar milestone. The original Freedman/Poincaré theorem is still incomplete. No outside bicollar, two-sided ambient extension, smooth rounding, ambient tail equivalence, relative handle exchange, Whitney/DET, Casson standardness, or proper product is proved or accepted by this review. This append changed only this review report; no author source, Git state, Engine or UI was touched, and no old dependency was rebuilt or re-audited.

Frozen actual-terminal source anchor supplied by root after this append: `b3014165e7f2a564ee1bc59675722a2b45cd4904`. The actual scoped PASS above is anchored to that frozen source packet and DS157 `361834535f3aec1041245dd3ccc69eb8dc7d9f21`.
