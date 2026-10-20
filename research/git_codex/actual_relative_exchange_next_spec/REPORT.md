# Next actual relative-exchange consumer: complete same-Q frontier pair atlas

**Specification only; no new mathematical result or acceptance.** The current chain does not yet prove Freedman's back-and-forth relative handle exchange, levelwise π₀ isomorphisms, or a global relative bicollar. This report recommends one concrete predecessor task: **a true local-flat pair atlas at EVERY frontier point of the actual coherent Aphys of the SAME selected Q**. It does not recommend immediately asserting a uniform bicollar.

## Original consumer and correction of the candidate

Freedman1982, provided local text3465–3507, printed440–441: the second improvement makes both physical-end component maps isomorphisms at every n. The exchanges are handle PAIRS of index1 and dimensions(5,4), traced back and forth along actual arcs. Surjectivity also uses the end-space map and deletion of compact W-components. A local source normalization, a relative SDR, or one-step pro-kernel control is not that conclusion.

The correct carrier is the NEW coherent physical Aphys built from Q.family in the SAME literal W. OriginalPhysicalStageRefinement defines physicalRefinement D, physicalFamily D, and Aphys D; Aphys D is only proved contained in D.Aplus, with exact equal physical traces. It is not definitionally D.Aplus. For an already selected Q, a downstream theorem must keep that Q instead of selecting physicalRefinement D again. No opaque arbitrary S clock law may be inferred for a chart outside its old closed domain.

A global product bicollar of this actual frontier would require a separate local-to-global collaring argument. The inspected Handle/Collar reference tools do not supply it automatically: Handle.bicollar has source Corner k l×Ico01×Ico01 and target the STANDARD handle minus core/cocore; it is not a collar of an arbitrary embedded frontier. The direct Collar.Thickening theorem154–160 begins with IsBicollared(frontier N), plus regularity, connectedness and compactness. Its use as a producer here would assume the missing result, and the actual frontier may have several components. Attachment/Complement/Superlevel also consume already constructed collars. Therefore the previous bicollar proposal is explicitly withdrawn as the immediate task.

## Proposed Lean type

Under the existing OriginalStageFamilyBinding ambient P/U/R manifold context, open OriginalFinitePi0Augmentation, OriginalFiniteProperCollapse, ActualFinitePhysicalHalfhandleFamily and ActualWholeHalfhandleTailAdjunction. The following is a proposed signature, **not a compiled declaration and not an opaque Prop certificate**:

```lean
theorem exists_actual_physical_frontier_pair_atlas
    (D : FiniteStageGeometry R low mid deep hmd)
    (Q : FinitePhysicalRetainedFamily (stageFamily D)) :
    let A : Set (CappedCylinder (U : Set P)) :=
      Aplus R mid (fun i => (Q.family.Sb i).calibrated)
        (fun j => (Q.family.St j).calibrated)
    let B : Set (CappedCylinder (U : Set P)) := range (bottom (U : Set P))
    let T : Set (CappedCylinder (U : Set P)) := range (top (U : Set P))
    (∀ x ∈ frontier A, x ∉ B → x ∉ T →
      ∃ φ : OpenPartialHomeomorph (ℝ × (Fin 4 → ℝ))
          (CappedCylinder (U : Set P)),
        x ∈ φ.target ∧
          ∀ y ∈ φ.source, (φ y ∈ A ↔ y.1 ≤ 0) ∧
            φ y ∉ B ∧ φ y ∉ T) ∧
    (∀ x ∈ frontier A, x ∈ B →
      ∃ φ : OpenPartialHomeomorph ((ℝ × (Fin 3 → ℝ)) × Set.Ici (0 : ℝ))
          (CappedCylinder (U : Set P)),
        x ∈ φ.target ∧
          ∀ y ∈ φ.source, (φ y ∈ A ↔ y.1.1 ≤ 0) ∧
            (φ y ∈ B ↔ (y.2 : ℝ) = 0) ∧ φ y ∉ T) ∧
    (∀ x ∈ frontier A, x ∈ T →
      ∃ φ : OpenPartialHomeomorph ((ℝ × (Fin 3 → ℝ)) × Set.Ici (0 : ℝ))
          (CappedCylinder (U : Set P)),
        x ∈ φ.target ∧
          ∀ y ∈ φ.source, (φ y ∈ A ↔ y.1.1 ≤ 0) ∧
            (φ y ∈ T ↔ (y.2 : ℝ) = 0) ∧ φ y ∉ B)
```

This is an actual atlas statement: each requested point belongs to a real open target; every equivalence holds on the whole actual open source. There are no desired chart/collar/rounding hypotheses. The interior model is R5. At the physical boundary the model is R4×[0,∞), and the tail contributes the independent first inequality. Literal own-end membership is exactly the half-line boundary, and the opposite physical end is excluded. This does not replace W by a product or identify I with R.

Take Q=physicalRefinement D only in the corollary for the existing canonical Aphys D. A cofinal physical family supplied elsewhere can apply the generic theorem to its already saved Q at each n, preserving all choices.

## Exhaustive frontier coverage, including the untouched old frontier

1. **x is outside the finite union of the coherent Q whole images.** Use finite closedness to shrink to an actual W neighborhood avoiding ALL whole images. On that neighborhood Aphys equals the ORIGINAL retained tail. Use exists_actual_retention_neighborhood, then the original regular-level data to construct the ordinary interior or physical-boundary relative submersion chart. Cover EVERY old frontier point, not only old points near selected feet.
   Existing input: Q.family.isClosed/old_subset, compact saved whole images; ActualRetainedNeighborhood.exists_actual_retention_neighborhood.
   Boundary: Explicit old-frontier atlas consumer still required; no desired boundary chart hypothesis.

2. **x=Q member.map q, 0<t<1, normal norm<r and native clock<1/2 (including native clock0).** Use bottom/topFreeWholeNeighborhood to put an OPEN W neighborhood inside the whole image, hence inside Aphys. Thus such x cannot be a frontier point; do not leave it as an uncovered case.
   Existing input: FinitePhysicalLocalCharts.bottomFreeWholeNeighborhood/topFreeWholeNeighborhood.
   Boundary: Existing single-branch API; consume as an exclusion, not a new result.

3. **x=Q member.map q, t=0 or1, normal norm<r and native clock<1/2.** Build a strict inactive neighborhood in the SAME selected foot chart. The old retained halfspace and inward whole-box halfspace cover that full open neighborhood, at both foot orientations and at physical clock0. Such x is interior to Aphys. Closed-foot coverage alone is insufficient for this exclusion.
   Existing input: Same-Q bottom/topWholeFoot_spec plus wholeBox and retained_iff; underlying OpenFootPairChart has real open normal/roof margin.
   Boundary: Concrete missing coverage lemma, not assumed by the atlas statement.

4. **0<t<1 and at least one actual normal side is active or native clock=1/2.** Use all six normal side cases, all their intersections, the full roof, and physical-zero corners. Promote the SAME branch image formula to the FULL finite Aphys by the other-image closed-isolation result owned by another writer. Reindex finite active/inactive coordinates into the fixed R5 / R4×halfline models, retaining the physical clock.
   Existing input: bottom/topFreeInteriorCharts, bottom/topFreeZeroCharts; actual ActiveFoot signed-slot producer and finite concave straightening.
   Boundary: Other-image isolation already assigned elsewhere; do not duplicate it or claim current branch-only formulas are full Aphys formulas.

5. **t=0 or1 and some normal side is active or native clock=1/2.** Use the SAME selected Q foot charts and foot physical-corner charts, then FULL finite-union isolation. Positive-clock points have genuine R5 charts; zero-clock points require actual literal physical two-face charts, not just a parameter=0 formula.
   Existing input: bottom/topWholeFoot_physical_corner; PhysicalFootCornerAdapter.exists_physical_corner_charts and ActualCornerChartConsumer.
   Boundary: Existing single old-union-whole corner APIs; finite Aphys promotion pending from the existing owner.

The point classification must first use closedness of the literal finite union: a frontier point lies in Aphys, hence in the old retained tail or a saved whole image. Pairwise disjointness gives a unique selected branch when an image is used. Every closed whole parameter has axial foot or axial interior, and normal/roof boundary or strict inactive coordinates. These alternatives cover the complete domain; strict whole/foot cases must be ruled out as interior, rather than omitted.

The finite OTHER-image isolation and its full-Aphys local formulas already have an author. This report does not assign a second writer to that work. The remaining old-frontier constructor can use [ActualRetainedNeighborhood.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_open_halfhandle_foot_pair_chart/ActualRetainedNeighborhood.lean): Poincare4D.ActualOpenHalfhandleFootPairChart.exists_actual_retention_neighborhood internally supplies an OPEN V containing retainedSet R m, with actual retained membership iff the original raw superlevel on V. It is not legitimate to replace the old retained set by a raw superlevel globally. Original regular-level data must then supply the interior and physical-boundary relative submersion charts; no desired old-frontier chart certificate is to be added.

## Exact reuse and boundaries

- OriginalFinitePi0Augmentation — `73359acd001275bec065b26c0073bda0890d6855`: Actual same-D finite geometry, paths and all-deep-point finite control; no repeat proof or audit.
- CofinalFiniteAugmentation — `3214e2d80c643d21007d32e5aa6c230424e705c5`: Nested literal tails, compact escape and one-step kernels only. Root owns the new coherent-physical cofinal specialization.
- ActualCompactHalfhandleSupport / ActualProperHalfhandleHomotopy: Actual compact support and proper SDR on the enlarged subspace. No ambient W isotopy. Root supplied ALL195 scoped acceptance identity; aliases under integration milestone source are not new geometry.
- ActualFinitePhysicalHalfhandleFamily: FinitePhysicalRetainedFamily Q is internally supplied from any selected DS141 family; Q.family uses the SAME coherent refined members. Its Aplus is a NEW subset of the old one, with exact same physical traces. No new Q chosen inside the proposed atlas.
- OriginalStageFamilyBinding: Exact same-D/same-G DS141 binding; four rfl identities. Existing primary002/ALL29 packet, not a new proof here.
- OriginalStageDerivativeSigns / FinitePhysicalLocalCharts / FiniteSelectedFootPhysicalCorners / OriginalPhysicalStageRefinement: Actual physicalRefinement D, physicalFamily D, Aphys D and same-Q foot/free chart interfaces. API-only reading; source packet currently reports ALL66. Aphys(D) equals the proposed A only when Q=physicalRefinement D. Never identify Aphys(D) with D.Aplus.
- ActualRetainedNeighborhood: Actual open neighborhood of all original retained points, with retained iff raw superlevel on that neighborhood; required for untouched old frontier.
- ActualFootCornerPullback / PhysicalFootCornerAdapter: Existing topological halfspace / physical two-face charts around full-foot edges and roof. PhysicalFootCornerAdapter requires the already proved coherent physical record, not an opaque arbitrary S clock law. Generic ordinary S gives weaker parameter statements.
- ActualHalfhandleSourceMarks / ActualHalfhandleMarkedPair / ActualHalfhandlePhysicalTracePair: Independent actual markings of the SAME 5D gluing quotient and exact original physical trace pair; not an ambient exchange.
- ActualPhysicalBaseComparison / ActualPhysicalBaseQuotient / ActualPhysicalBasePairSquare — `91191e15f867e7485aa6d036a18404fd7bc00aa2`: ALL104 independent actual 4D two-feet quotients with bottom/top_ambient_square into the SAME 5D quotient. Preserve these pair diagrams in later tracing.
- ActualStandardCalibratedHalfhandle — `2a19854d5d12db23a7cb67ad43647ac027cbffa5`: ALL100 TOP standardization of the SAME actual calibrated map via the true inverse; exact entire flat physical disk/full feet. No smooth-standard or open ambient extension claim.
- FiniteClosedRegionPairPasting: Reusable finite seam-fixed pair-homeomorphism assembly ONLY AFTER actual local pair homeomorphisms and seam identity are proved. Its h/hfix inputs cannot be recast as a desired exchange certificate.
- ActualCofinalPhysicalHalfhandles — `1cb323e4af1420e0460fa9f961f2d49fe3cee43b`: Root-reported new same-Q physical cofinal/proper/kernel consumer, independent semantic review pending. Do not duplicate its nesting/proper/kernel task in the atlas writer.

The original physical pair quotient and104-owned physical base adjunction already identify the independent actual4D two-foot quotient with the SAME5D quotient in literal W (bottom_ambient_square / top_ambient_square). They should be retained in later tracing, not renamed or re-proved. The ALL100 standardTOP packet is useful for closed marked-source normalization only. Its radial sup-to-Euclidean map is direction-dependent and need not be differentiable at0: it fixes individual tangential axes but scales their equal-coordinate sum by1/√2, inconsistent with a linear derivative. Thus the smooth-embedding hypothesis of Handle.exists_compact_ambient_isotopy_closedCell_dilation is not supplied by TOP normalization. A genuine compatible smooth rounding would be a separate proof if the next tracing theorem needs C∞ geometry.

## Invalid specifications and later real gaps

A physical-end-preserving ambient homeomorphism sending Aold onto the new Aplus is generally the wrong target: it would preserve the component counts of their physical traces, while attaching a genuine4D base1-handle can join two old trace components. Exchange changes the decomposition/handle trace; it cannot be specified as that impossible pair equivalence.

The proper SDR is also not an ambient equivalence. Even H(t,x)=(1−t)x on [-1,1], fixed at0, becomes discontinuous at1 for t>0 if pasted with identity outside. Free-face fixing is a real missing condition, not a consequence of properness. Likewise, constant maps from two points to one point with constant bonding maps have one-step kernel death without levelwise injectivity.

After the all-frontier atlas, a genuine relative collar or a concrete seam-compatible tracing neighborhood remains to be constructed; point charts do not automatically glue to a uniform product. Thereafter one still needs actual back-and-forth(5,4)index1 traces with same-W pair diagrams and support/seam laws, then the complete injectivity/surjectivity argument for each level. Root's new coherent physical cofinal/proper/kernel consumer is a distinct existing task and is not duplicated here. Nothing in this report claims smooth rounding, relative exchange, globalπ₀, DET, product or the original theorem.

Read scope and current file hashes are recorded in REPORT.json. Search was bounded to the named Handle directory, its directly relevant Collar signatures, directory-name-filtered actual pair scopes, and the explicitly named physical/standard/corner dependencies. No whole-library scan, compiler, new audit, other model call, Git/index, Engine or author-source modification was performed. Only REPORT.md and REPORT.json are written in this exclusive specification scope.
