# Original finite kinky block mapping cylinder: bounded assembly review

Task: `CX-ACTUAL-KINKY-BLOCK-MC-ASSEMBLY-REVIEW`.
Verdict: **PASS_WITH_SCOPE**. No concrete defect was found in the reviewed assembly.

Proof: `dbd9f7237b4abe6dd075ef2f7838fe348f081f9b`.
Author handoff: `fa794273fb764459cbf212fa83f3dd7549273932`.
Reviewer: Codex C (`original_clearing_milestone_review`).

## Scope and independence

This is a source-level review of B's complete single-block assembly and its exact original consumer. I authored the earlier `c14ad62aa` target/consistency package, `bf16a16b7` corner package, and `457b8b907` signed local plumbing cylinder. I did not author the block assembly reviewed here or root's `9b07639f` Outside cylinder. The findings are therefore an independent check of B's assembly decisions, **not a fully independent verification of the entire supply chain or Freedman's theorem**. No mathematical file was edited, no library was rebuilt, and no additional proof or compiler probe was needed.

Path abbreviations used in the evidence table:

- `B/` = `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_kinky_block_mapping_cylinder/source/`.
- `R/` = `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_reembedding_contract/source/`.
- `O/` = `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_outside_normal_cylinder/source/`.
- `S/` = `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/`.

## Exact accepted statement

`Poincare4D.ActualKinkyBlockMappingCylinder.actualBlockMappingCylinderTarget_holds` proves

```lean
∀ (n : ℕ) (sign : Fin n → Bool),
  Nonempty (Poincare4D.ActualReembeddingContract.BlockMappingCylinderPresentation sign)
```

The original structure is `R/ReembeddingCoreTarget.lean:58–67`. Its actual carrier is the existing `FiniteKinkPlumbing.Space sign`; positive boundary is literally `closure (FiniteKinkBoundary.boundarySet sign \ negativeFace sign)`; core is `range (FiniteKinkCore.coreDisk sign)`; negative face is the entire corrected marking range. The structure asks for a continuous projection and genuine mapping-cylinder homeomorphism, pointwise core/free-end equations, the corner equation, edge-to-core-edge property, and equality of the entire negative-cylinder image with the original negative face.

It does not assert that the core parametrization is injective or that the presentation is piecewise smooth. The negative-face output is the exact requested set equality, not a new pointwise normal-coordinate marking theorem.

## Semantic findings

| Check | Finding | Source evidence |
|---|---|---|
| Frozen original target and no success premises | PASS. The new target is definitionally the old proposition. Main constructs every field; its final theorem quantifies only `n` and `sign`. Conditional positive-ray hypotheses occur only in internal descent lemmas and are actually discharged by Main. | `B/KinkyBlockCylinderTarget.lean:9–12`; `B/KinkyBlockCylinderMain.lean:16–38`; `B/KinkyBlockCylinderRaw.lean:7–9`. |
| Positive boundary retains closure and rim | PASS. The old closure definition is unchanged. Local membership is exactly the original local boundary. Outside membership is exactly normal norm = normalRadius. Outer-rim closure points are included using the earlier actual-corner proof, not discarded by replacing the closure with an open boundary difference. | `R/ReembeddingCoreTarget.lean:25–44`; `B/KinkyBlockCylinderBoundary.lean:15–60`. |
| Original quotient and boundary interpretation | PASS within inherited definitions. `Space sign` is the original ordinary adjunction of actual local and Outside ports; inclusions and mixed seams are those of this quotient. The inherited boundarySet is identified with the manifold boundary for the existing boundary-compatible charted space; this old theorem was read at its interface, not re-proved. | `S/FiniteKinkQuotient.lean:16–79`; `S/FiniteKinkBoundaryDefs.lean:26–28,82–115`; `S/FiniteKinkBoundaryAtlas.lean:52–70`. |
| Actual core fibers on pieces | PASS. The actual core range is the marked quotient of local axes and the Outside zero section. Both exact inverse-image characterizations use the original trace predicate normal = 0, with injective original port maps. No replacement core is introduced. | `B/KinkyBlockCylinderCoreSets.lean:14–57`; `S/MarkedAdjunctionBoundary.lean:19–54`. |
| Same original homotopy and zero-end descent | PASS. The projection is the literal time-one original homotopy restricted to the actual positive boundary; the ray is the same homotopy reversed. Its zero end equals that projection and its free end equals the boundary inclusion. `mappingCylinderDesc` then descends through the original mapping-cylinder quotient. No false constancy of projection along homotopy trajectories is assumed. | `B/KinkyBlockCylinderMap.lean:14–52`. |
| Positive-time coverage and exclusion of core | PASS. Actual signed local and Outside cylinder homeomorphisms give all non-core points and prove every positive ray avoids the actual core. Coverage first uses the exhaustive original quotient inclusions; it is not coverage merely of a parametrized candidate subspace. | `B/KinkyBlockCylinderPositive.lean:26–70`. |
| Mixed positive-ray injectivity | PASS. An equality of local and Outside images is converted into an actual original adjunction trace witness. Its nonzero normal follows from the Outside non-core subtype. The original trace-normalization theorem supplies a boundary trace and common time. Original local/outside port homotopy laws and their actual cylinder injectivity recover both endpoints and times; `port_coherence` identifies the boundary representatives in the original block. | `B/KinkyBlockCylinderInjection.lean:43–87`; `O/OutsideCylinderPorts.lean:25–43`; remaining local/local and outside/outside cases at `Injection:89–113`. |
| Zero fibers, global bijection and topology | PASS. Zero/zero product representatives agree exactly via the projection and original mapping-cylinder seam. A positive ray cannot coincide with a core point. Positive/positive equality uses proved injectivity. Core/core equality uses the actual subtype inclusion. Surjectivity treats core and complement separately. Compact domain, Hausdorff actual block, and continuity promote the bijection to a homeomorphism. | `B/KinkyBlockCylinderDescent.lean:26–100`; `B/KinkyBlockCylinderBoundary.lean:75–79`; `S/FiniteKinkQuotient.lean:44–51`. |
| Entire negative attaching face, both directions | PASS. Edge rays remain in the actual negative face and zero core-edge points do also. Conversely a zero-normal original outer point is represented at the core end; every nonzero normal outer point is recovered with the actual Outside inverse, whose preserved original base coordinate places the recovered boundary point in the original edge. Thus equality, not only inclusion, is proved. Corrected/raw ranges are identified by an existing theorem, not by changing the marking. | `B/KinkyBlockCylinderNegative.lean:15–86`; Main consumes it at `:26–28`. |
| Zero kinks and all signs | PASS. Final quantification is every `n : ℕ` and every `Fin n → Bool`, with no positivity or nonempty-index premise. The proof's local-piece branches require an actual `Fin n` witness; for zero kinks the Outside branch still covers the quotient. Both local signs are handled by the pinned signed supplier. | `B/KinkyBlockCylinderTarget.lean:9–12`; `B/KinkyBlockCylinderBoundary.lean:62–73`; `B/KinkyBlockCylinderPositive.lean:51–70`. |

## Existing mechanical evidence checked

I read all 11 final modules and their final source-bound receipts. For each final module I checked equality of the current source bytes, pinned proof-commit source bytes, receipt source hash before/after, and captured source snapshot. I also checked each existing receipt hash, log hash, output-object hash, zero exit, no timeout, and zero warning result. This is a bounded check of this packet, not another hash census of the library. The original target file also matches its `c14ad62aa` committed bytes.

The existing audit log records `ALL 64 / PRIVATE 0 / GENERATED 13` and `KINKY_BLOCK_CYLINDER_FULL_RAW_STD3_SAFETY_PASS`. `AuditKinkyBlockCylinder.lean:7–15` checks elaborated equality of the original/frozen/Main/Raw types. Lines 24–40 enumerate owned declarations including private/internal declarations, check their transitive axiom closure against `propext`, `Classical.choice`, `Quot.sound`, and reject owned axiom/unsafe/partial/implementedBy declarations. This is not a fresh transitive safety audit of all suppliers, and the standard-axiom result alone is not the semantic verdict above. The key final Main and Raw logs also contain the requested `#print axioms` results.

Exact receipt bindings and checks are recorded in `EVIDENCE.json`. There were no mismatches or failures to quarantine.

## Acceptance boundary and next consumer

The previously frozen **single-block topological** `actualBlockMappingCylinderTarget` is now discharged. This review does not accept piecewise smoothness on p.379, any complete reembedding theorem, Casson standardness, embedded Whitney disks, DET, actual handle cancellation, or the final proper product.

The next genuine consumer is the existing actual finite tower, not a new capped model. `actual_corrected_infinite_casson/source/CorrectedFiniteStagesTarget.lean:15–31` defines the actual unfilled quotient `Stage T n`; `:49–59` provides each actual `stageBlock`. Each original block now has `blockPresentation (T.sign d v)`, but this package has **not** assembled compatible connecting mapping cylinders along actual child core-boundary attachments in that Stage. A next contract should retain the original parent attachment coordinates, the same block projection/realization, and the entire marked seam. It must construct the two-block/multi-stage core-plus-connecting-cylinder subset and its actual Stage map before claiming the p.379 multi-stage spine. Merely composing `stageBlock` with the new homeomorphism does not prove that missing geometric compatibility.

Further missing inputs remain explicit: the original multi-stage physical boundary and piecewise-smooth realization; relative controlled six-to-seven/thirteen-stage reembedding and complement π₁ control; design/shrinking and its limit; correspondence to arbitrary geometric zero-framed Casson handles; prescribed-framing embedded Whitney/DET; actual cancellation and the same-W proper product. None is supplied by this review.
