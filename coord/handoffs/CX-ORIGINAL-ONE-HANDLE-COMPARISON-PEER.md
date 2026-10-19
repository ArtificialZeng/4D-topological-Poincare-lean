# CX-ORIGINAL-ONE-HANDLE-COMPARISON — bounded assembled semantic review

Date: 2026-10-19. Reviewer: Codex `/root/boundary_consumer_packet`.

**Verdict: PASS within the exact local index-one scope below.** No concrete semantic defect was found in the eight new modules or the directly consumed interfaces. This is a source-level review of an assembled milestone, not a new full-library build or a claim that the final Freedman theorem is complete.

- Proof commit: `8befad26b7b87479681fff62fb7dec21402e5628`.
- Author handoff: `75c2f00d0f7804ce781da7abc9f86aea9f8e986e`.
- Packet: `research/git_codex/whole_attaching_formal_comparison/` in the Codex worktree.
- Terminal: `LashofOriginalOneHandleComparison.exists_original_relative_comparison`.
- This review makes no mathematical source, queue, status, or Git-index changes. Root will commit this handoff.

## Exact result and retained inputs

For an arbitrary simplicial set `K`, the terminal takes the original regular map `f₂` over the entire original attaching trace, the original formal map `φ₁` over the original one-handle core, and a prescribed homotopy `h₂` from the actual differential of `f₂` to the restriction of `φ₁`. It constructs a regular core map `f₁` and a core comparison homotopy `h₁`, with the strict equalities

```lean
f₁ ≫ LashofRegularGermSSet.restriction attaching_subset_core = f₂
h₁.h ≫ LashofFormalGermSSet.restriction attaching_subset_core = h₂.h
```

The second equality is equality of the full simplicial homotopy maps, not just their endpoints, vertices, or homotopy classes. The given `φ₁` and compatible `h₂` are legitimate data of this relative comparison problem. The theorem does not assert unconditional extension of an arbitrary attaching map without those data. Its docstring's “unconditional” correctly concerns the absence of an additional unproved comparison, equivalence, RLP, or filler premise.

Here `K` is the arbitrary simplicial parameter object, not a compact spatial carrier. No finiteness, finite-dimensionality, compactness, or nonemptiness assumption on `K` appears. In particular the construction does not silently require one representative neighborhood common to all simplices of an infinite `K`.

## Checks of the eight new modules

1. **FormalTotalOpen.** The coordinates identify the actual family total space with `((P × U) × M)` and prove that the actual total-space inclusion induced by an open spatial inclusion is open. The physical tangent-microbundle point remains part of the data; it is not replaced by a linear tangent vector or an abstract equivalent object.

2. **DisjointOpenPasting.** The continuous maps are pasted on an actual disjoint open cover using `ContinuousMap.liftCover`. Compatibility is obtained from disjointness, with both literal restriction formulas. There is no use of a closed cover as though it were open.

3. **FormalUnionExt.** Equality of the two restrictions determines the original uniform formal germ on the union. The agreement neighborhood is built from the union of actual open transported agreement sources. It contains the whole zero section uniformly in the original parameter. This extensionality result itself does not need a disjointness hypothesis.

4. **FormalDisjointRepresentatives.** Spatial rebasing preserves actual total points, with both inclusion/shrink identities proved. The glued representative has an open source containing the entire zero section, actual continuity on that source, and the original section/projection laws. Fibre injectivity is justified because a fixed base lies in exactly one of the two disjoint spatial pieces, so same-fibre points use the same original injectivity proof. The arbitrary definition outside the source is permitted by the original representative definition and is not used as a continuity or injectivity shortcut.

5. **FormalSeparatedGerms.** Normal separation supplies disjoint open neighborhoods of the actual closed disjoint carriers, subsequently intersected with the representative domains. Genuine representatives are glued and compared using original uniform agreement; uniqueness uses the preceding union extensionality. No desired union germ or extension is assumed.

6. **FormalSeparatedSSet.** The chosen glued germ is natural under every continuous reparametrization by its proved uniqueness. This establishes degreewise compatibility for arbitrary `K`, without a common neighborhood for all degrees. Whole homotopies are glued as maps from the actual simplicial cylinder, and both endpoint equations and the full restriction equations are proved. The ordinary homotopy structure's empty distinguished-relative-set field does not remove any of these obligations.

7. **WholeAttachingDifferential.** The original negative and positive thin disks from DS042 are closed, disjoint, and cover the literal whole attaching trace. Their actual differential inverses and both homotopies come from the compact-convex chain. The inverse on the whole trace is obtained by original regular-germ gluing; the two composite homotopies are obtained respectively by regular and formal gluing. The actual differential/restriction squares are used. Neither attaching component is omitted or replaced by a model carrier.

8. **OriginalOneHandleComparison.** Both restriction fibrations are produced internally by the already proved actual regular index-one and formal closed-subset theorems. Both differential homotopy equivalences, including both inverse homotopies, are produced internally. The actual naturality square is supplied by `differential_restriction`. The general comparison theorem then returns the required strict original map and full homotopy equalities. No such equivalence, fibration, RLP, or desired comparison is a caller hypothesis.

## Directly consumed interfaces checked

- `comparison_lifting/GeneralComparison.lean`: read the actual comparison proof. Its internal-Hom construction retains the original edge corresponding to `h₂`; conversion back uses the whole-edge map equality. The output is the strict full homotopy equality used above.
- `formal_kan/FormalRestrictionFibration.lean`: read the actual closed-spatial formal restriction instance. The lifting input is discharged through the existing original formal horn machinery, not demanded from the terminal caller.
- `germ_simplicial/RestrictionFibration.lean`: read the actual `index_one_restriction_fibration`, including its use of the proved index-one standard-face lifting theorem rather than the generic wrapper's optional input. The compatible-face machinery explicitly handles its empty low-dimensional overlap case.
- `relative_handle_comparison/OneHandleTraceAssembly.lean`: read the actual original whole-trace map and homotopy gluing interfaces and proof. These consume the original DS042 union/disjointness equations.
- The compact-convex actual differential/core/thin-disk chain at `0bbffcd63e164f161fc89c5331168d5b4d71e9db` was previously reviewed in `CX-COMPACT-CONVEX-DIFFERENTIAL-PEER.md`; that prior scoped review is reused rather than repeating its dependency closure.

The differential throughout is the existing topological tangent-microbundle differential of the original family: near the physical diagonal it uses the actual images of the two physical points. It is not a Fréchet derivative, a smooth tangent map, or a proof that a smooth structure exists.

## Verification evidence and review independence

The author records in `author-verification.json` and the eight final build receipts were read. Each final receipt reports official Lean **4.35.0**, exit code **0**. The eight final logs contain **21** public axiom queries in total, no warning/error diagnostics, and only `propext`, `Classical.choice`, and `Quot.sound`. In particular the terminal's `OriginalOneHandleComparison-002.log` and the whole-trace equivalence's `WholeAttachingDifferential-001.log` record those standard axioms only. These are **author compilation and axiom evidence reused by this review**, not a new independent compiler run. Preserved failed development probes were not counted as final validation.

The reviewer did not author the eight new modules. Independence is bounded: the reviewer previously examined the disk and compact-convex differential chains and supplied three small boundary helper templates (`yonedaEquiv_face_boundaryMap`, `boundaryMap_of_faces`, `boundaryMap_reparam_inclusion`) in an earlier transitive dependency. Consequently this is an independent review of the new assembly and its directly consumed signatures, not a claim that every inherited line has been independently rederived. This is also not human-expert certification of the full literature correspondence.

Attribution: Codex supplied the new formal gluing and relative comparison assembly; the actual DS042 and DS043 carrier geometry is reused from DeepSeek. Existing fibration and general comparison results are reused, not newly proved by this packet or reviewer.

## Scope and immediate next consumer

The spatial source and target are **Euclidean four-space**, and the actual handle is **index one**. Its attaching trace consists of the two original disjoint thin three-disks. The terminal does not establish arbitrary target-manifold chart transport, all handle indices, a global relative smoothing statement, Casson standardness, DET, or the final topological Poincaré theorem.

For indices two and three the whole attaching sphere cannot be handled by treating two overlapping closed hemispheres as disjoint. The next precise consumer needs original regular/formal germ descent for closed carriers that agree on their intersection, preserving the actual uniform neighborhood and full homotopy restriction data. That is a genuinely additional overlap result, not already supplied by this packet's disjoint gluing theorem. The author may continue that task immediately; this PASS introduces no waiting gate or duplicate proof task.
