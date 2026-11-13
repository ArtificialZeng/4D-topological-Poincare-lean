# REPORT — LEAD-CL-H2-EXPORT-R5: §10 H2, the blueprint export on triad contract R5.1

Author: Claude (Fable 5.2), under the lead Claude Opus 5.5, 2026-11-13. Directory:
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5`.

**The original theorem `poincare_4d_topological` is INCOMPLETE. This package proves nothing about it.** It is a design: frozen
definitions and statements, two sanity inhabitants, a compiled re-indexing of the consumers, and a proof plan. No chunk, blueprint or export
of Freedman's proof is constructed. `H2TargetR5` is OPEN.

Labels: **COMPILED** = official receipt in `build/` (Lean 4.35.0, exit 0). **ARGUED** = a mathematical argument, no Lean proof.

## 0. Revision 2.1 (2026-11-13) — the review's changes and the slab decision

The package passed independent review (`lead_review_h2_r5/REVIEW.md`, PASS_WITH_SCOPE). This revision applies its changes R1–R5 and the
lead's slab decision. The frozen `source/H2R5Target.lean` is unchanged (sha256 prefix `a247ee73e771…`, as reviewed). The new frozen file is
`source/H2R5TargetR21.lean`. **Nothing new is proved about Freedman's proof; `H2TargetR21` is OPEN; the original theorem is INCOMPLETE.**
Sections 1–8 below describe revision 1 and remain accurate for it.

| Item | Status | Where | Evidence |
|---|---|---|---|
| R1: two missed uses of the deleted lemma | done | `REINDEX.md` §3 (`Section10SkeletonAuditR3.lean:103`, probe `RegressionGuardsR3.lean:37`) with replacements | replacement statements COMPILED (`characteristic_trace_nonemptyR21`, `…_coreR21`); the two files themselves are read-only and unedited |
| R2: `middle_eq` at the time-one map | done | `PresentationExportR21.middle_eq : Q.middle = equivalence.middleLevel` | COMPILED: `middleLevel_subset`, `middleLevel_side`, `ascendingTube_mem_middleLevel`, `descendingTube_mem_middleLevel`, `export_middle_sideR21`; sanity `slab_middleLevel_meets_side`, `slabCore_middleUpper_height` |
| R3: the equivalence alone is not a tie to Freedman's chunk | done | `SPEC.md` §2 (after D1) and §3 row "Chunk identity" | documentation |
| R4: carved slab convention | done | `BoundaryCollar`, `CarvedSlab`, `SlabConventionR21`, `slabConventionR21`, `slabFacesTargetR21`, `inTailTarget5R21` | COMPILED sanity: `collar`, `slabCarved`, `slab_pushedCore_incidence`; `CarvedSlab.faces_disjoint`, `inTailTarget5R21.bracket` |
| R5: `middleLevelRegularTarget`, outside H2 | done | `MiddleLevelRegular`, `middleLevelRegularTarget` | COMPILED sanity `productChunk_middleLevelRegular`; audit separation pin |
| 6: port re-proved, audit | done | `h2TargetR3_of_h2TargetR21`, `h1_h2_chainR21`, `blueprintMeaningR21` (`H2R5ReindexR21`); `H2R5AuditR21` | COMPILED |

Official builds of this revision, all exit 0, one receipt each: `H2R5TargetR21-001`, `H2R5LemmasR21-001`, `H2R5SanityR21-001`,
`H2R5ReindexR21-001`, `H2R5AuditR21-001`. Audit: 68 447 closure constants, 256 roots, axioms `propext`, `Classical.choice`, `Quot.sound`
only; no `sorry`. The package now has 25 receipts for 23 modules, none failed, and every latest receipt matches its current source.
Hand-written Lean added: 988 lines.

**Choices I made that the lead should know.**
1. `H2TargetR21` has the same two conjuncts as the reviewed `H2TargetR5` (class-to-tail and provenance). `slabConventionR21`,
   `slabFacesTargetR21`, `inTailTarget5R21` and `middleLevelRegularTarget` are separate open Props. The decision said the slab Props
   "stay"; it did not say to make them load-bearing, so I did not.
2. The consumer interface `BlueprintCore` and the twelve generated consumer copies did not change. The statement of the port did change
   (it mentions `BlueprintR21`), so it is re-proved as `h2TargetR3_of_h2TargetR21`.
3. "Only the slabs of Diagram 10.6 are legacy slabs" is a convention about what the producer lists in `raw.slabs`. No Lean field can
   check it. It is recorded in the docstring of `SlabConventionR21` and in `SPEC.md` §6.
4. `CarvedSlab` lets the lower face sit at either collar height, because the text does not fix which face of a slab is `∂⁻`.
5. `inTailTarget5R21` is existential over a tail provenance. It is not tied to the provenance witnessing
   `chunkMorseProvenanceTargetR21`; a producer would use the same one.

**Limits of this revision.**
- `MiddleLevelRegular` uses sign labels, like the existing `SignedIntersectionsR2`. It does not state that the signs agree with local
  orientations, and its transverse charts are not linked to the smooth four-piece structure. It is a necessary statement for H3, not a
  complete one.
- With R2 the legacy `Relative23.smooth` is asked on the time-one image, which near the side is the image of a topological map. The
  producer chooses `push`, so I believe this is harmless; it is ARGUED only.
- The sanity instances are still the no-handle product chunk over `[0,1] × S³`. `middleLevelRegularTarget`, `slabConventionR21` and
  `inTailTarget5R21` themselves have no instance: they need a `BlueprintR21`, which needs an `OriginalRealization`.
- The supplier defect of §6 (dangling constants in `PlacementGeometryR2`) is unchanged. I did not re-run `H2R5PortAudit`; its sources and
  inputs did not change.

Conduct in this revision: writes only inside this directory; Lean only through the two scripts; probe runs 046–056, of which 050–052 failed
while drafting the sanity file. A draft lemma with a misleading docstring (`inTailTarget5R21_of_bracket`) was removed before the first
official build of `H2R5LemmasR21`.

## 1. Result

| Deliverable | Status | Files |
|---|---|---|
| 1. Specification | done | `SPEC.md` |
| 2. Frozen target, sanity, false variant | done, COMPILED | `source/H2R5Target.lean`, `H2R5Lemmas.lean`, `H2R5Sanity.lean` |
| 3. Re-indexing of every consumer | done; all twelve consumer files COMPILED as generated copies; adapters COMPILED | `REINDEX.md`, `source/H2R5Port*.lean` (generated), `H2R5Reindex.lean`, `dev/port/gen.py` |
| 4. Proof DAG, throwing audit, report, handoff | done; audits COMPILED | `PROOF_DAG.md`, `source/H2R5Audit.lean`, `H2R5PortAudit.lean`, `REPORT.md`, `HANDOFF.md` |

Official builds: 20 receipts for 19 modules, every one exit 0, none killed by the watchdog. `H2R5Reindex` and `H2R5Audit` have two receipts
each because I changed them after their first build (a narrower import; a stricter check). No official build failed, so no strike was used.
Every receipt's source hash equals the current file. Hand-written Lean: 1 245 lines. Generated Lean: 1 405 lines.

One finding concerns another package and needs the lead's attention: the supplier environment has dangling constants (§6).

## 2. What is frozen (`H2R5Target.lean`)

| Name | Kind | Content |
|---|---|---|
| `CanonicalPresentationR5 U` | structure | `OneTriad51` on bundled spaces, `final : C(X, W U)`, `final_embedding`. Derived: `carrier`, `lower`, `upper`, `side`, `middleMap`, `middleUpper`, `twoTrace`, `threeTrace`, tubes, `handleSupport`, centres. |
| `CollarSlabEquivalence C Z` | structure | The explicit equivalence with a legacy chunk `Z : RelTriad U`: an isotopy `push` of closed embeddings inside `Z.carrier`, from `final`, stationary on the handle cells, ending at a homeomorphism of triads onto `Z` that matches carrier, lower, upper, side and side coordinates. |
| `ChunkPresentationR5 Z` | structure | a canonical presentation with its equivalence to `Z` |
| `LiteralIdentity C Z` | Prop | the deliberately false variant: `Z` literally equals the image of `C` |
| `SmoothRealizationR5 C` | Prop | `final` is smooth and immersive at every point, from the corner model of `X` to the capped charts of `W U` |
| `ChunkMorse C` | Prop | the triad's `regular.height` is a relative Morse function with critical points exactly at the cell centres, indices 2 and 3 |
| `PresentationExportR5 Q` | structure | canonical presentation, `smooth`, `equivalence`, index equivalences, literal middle level, spheres, tubes and incidence |
| `BlueprintCore E` | structure | the consumer interface: `raw`, `BhandleTrace`, `selectedIndex`, `selected_strict`, `index_eq` |
| `BlueprintR5 O` | structure | over `O : H1Output R`: `raw`, `Bexport5`, `Xexport5`, selected indices. `BhandleTrace5` and `core` are derived. |
| `classToTailTarget5 B` | open Prop, in H2 | homology comparison through an enlarged pair with an `H₃`-bijective inclusion |
| `chunkMorseProvenanceTarget B` | open Prop, in H2 | `ChunkMorse` for every B and X triad, and `ChunkTailProvenance` (cores between improved frontiers whose indices go to infinity) |
| `inTailTarget5 B`, `slabFacesTarget5 B` | open Props, NOT in H2 | the two at-risk statements, separated |
| `H2TargetR5At O`, `H2TargetR5 R` | open Props | `∃ B : BlueprintR5 O, classToTail ∧ provenance`; and that for every `O : H1Output R` |
| `ExchangedBoundaryIdentificationTargetR5` | open Prop | the R3 statement on the new export type |

The design reasons are in `SPEC.md` §2. The central one: an R5.1 triad cannot be Freedman's literal chunk (its faces are smooth and
disjoint), so the canonical presentation is a smooth core and the chunk is the core plus a collar, tied by an explicit isotopy.

## 3. How each earlier finding is answered

| Finding | Answer | Evidence |
|---|---|---|
| R4 export F3 (BLOCKER): chunks have sides | The triad is the sided `OneTriad51`. The export reads `sides.side`, `sides.product`, `product_bottom`. `side_empty` is gone. | COMPILED `productChunk_side_nonempty`; type of `CollarSlabEquivalence` |
| R4 export F1: smoothness dropped silently | Stated as `SmoothRealizationR5` and required by `PresentationExportR5.smooth`. | COMPILED statement; audit pin. No instance (§5). |
| R4 export F4.1: `classToTailTarget` too strong | Homology comparison through `(T, D) ⊇ (tail, ∂⁻tail)`. The R4 form implies it. | COMPILED `classToTailTarget5_of_literal` |
| R4 export F4.2, F4.3: `in_tail`, `slab_faces` at risk | Separate Props outside `H2TargetR5` and outside `BlueprintR5`. | audit separation pins |
| R4 export F4.4: `in_stage` vacuous, no Morse provenance | Removed. `chunkMorseProvenanceTarget` replaces it. Its tie to `R` is a sandwich between two levels of `R.function`. | COMPILED `ChunkTailProvenance.level_sandwich`, `eventually_disjoint` |
| R4 export F6: re-indexing list incomplete | All twelve files re-indexed and compiled; the two missed lemmas and the audit pins are treated in `REINDEX.md` §3. | 12 port receipts, `H2R5Reindex`, both audits |
| Triad R5 S1: identity only up to collar/slab | `CollarSlabEquivalence`; the literal variant is refuted. | COMPILED `slabEquivalence`, `literalVariant_false` |
| Triad R5 S2: R5 is a sided §10 contract | Recorded: every exported legacy chunk has disjoint faces. | COMPILED `CollarSlabEquivalence.faces_disjoint`, `chunkExportTarget5_false_of_meet` |
| Triad R5 M1: normalized side product | `side_chart_eq` reads `sides.product`, which R5.1 normalizes by `product_bottom`. | COMPILED `imageTriad_side_chart` |
| Triad R5 F3: homology relative to the lower face | `classToTailTarget5` uses `(X, faces.lower)` only. | statement |
| H1 R1: state H2 over `H1Output R` | `BlueprintR5 O`, `H2TargetR5 R := ∀ O, …`; chained with H1 without choice-and-cast. | COMPILED `h1_h2_chain` |
| H1 R4: band provenance is only a level sandwich | The provenance target asks for no more. I did not state that chunk handles are handles of `R`: Freedman chooses a fresh handle structure (F:3577, 3663, 3712). | SPEC §2 D6 |

## 4. Sanity (COMPILED, `H2R5Sanity`)

The triad is the supplier's no-handle sided product `noHandles51` on `([0,1] × S³) × [0,1]`.

- `productChunk`: realized by the identity onto `W ⊤`. It inhabits `CanonicalPresentationR5` and satisfies `ChunkMorse` (its height is a
  submersion, so there is no critical point).
- `slabCore`: the same triad realized as the middle half `P × [1/4, 3/4]`. `slabEquivalence` is a collar/slab equivalence between this
  core and the legacy triad of `productChunk`. The isotopy is not stationary: it sweeps the two end slabs.
- False variant: `literalIdentity_false` refutes `LiteralIdentity` for that same core and chunk, and `literalVariant_false` refutes the
  rule "a collar/slab equivalence is a literal identity".
- General statements: `literalIdentity_false_of_meet` (no presentation is literally a chunk whose faces meet, as Freedman's literal `∂^±`
  do), and `trivialEquivalence` (every presentation is equivalent to the triad it carries).

## 5. Limits and risks, stated plainly

1. **No instance with handles.** The only inhabitants have no handles. The supplier's R5.1 package has no handle instance either.
2. **`SmoothRealizationR5` has no instance.** The sanity base `[0,1] × S³` has a boundary, so its `W ⊤` has no capped smooth structure.
   That the chamfered core of a real chunk is smooth at every point is ARGUED (`SPEC.md` D1). If it fails at the opened junction, the
   field must be restricted to the complement of the edges.
3. **The legacy triad must be the opened chunk.** `CollarSlabEquivalence` forces disjoint legacy faces. This is a choice. It is consistent
   with the legacy `RelTriad` (which has a side with a product chart) and the producer chooses `raw`. A reviewer who wants the legacy
   chunks to carry Freedman's literal meeting faces must weaken the equivalence so that the side may collapse.
4. **`ChunkMorse` pins `regular.height`.** It assumes the R5.1 producer uses the Morse function as the regular height, and that the
   critical points sit at the centres of the characteristic cells. ARGUED.
5. **The middle level's smooth structure** (`Relative23.smooth`) is still unrelated to the triad, as in R3 and R4. The characteristic
   middle face is creased along the feet of the three-handles; the smooth model is the regular level. I state nothing about this.
6. **`H2TargetR5` is necessary only.** Spec 0, 1, 5 and the slab identities are not stated. Diagrams 10.4–10.8 are absent from the text, so
   every claim about them is ARGUED.
7. **`BlueprintCore` has a free trace field.** A consumer target quantified over all cores would be about junk (COMPILED
   `core_trace_is_free`). Targets must be used at `BlueprintR5.core`; `blueprintMeaning` is the proposed link.
8. **No adapter to the old `BlueprintR3`.** The task named `h2TargetR3_of_h2TargetR5`. I deliver it against the re-indexed `H2TargetR3`
   (over `BlueprintCore`). An adapter into the old record would need the old corner tangents, which R5.1 does not supply.
9. **The generated copies are not edits of the consumers.** The consumer packages are unchanged. A worker must apply `REINDEX.md` there.
   The copies differ from an in-place edit by namespace artefacts listed in `REINDEX.md` §2.

## 6. Supplier finding: dangling constants in the loaded environment

While walking the closure of the re-indexed request bridge, my audit met constants that no loaded module defines. Probe run 042 confirms it
on the ORIGINAL modules (`RequestBridgeTarget`, `OneChunkTarget`), without any file of mine:

- `PlacementContractR2.FiniteFraming` and its auxiliary declarations (module `PlacementGeometryR2`) refer to
  `Poincare4D.PlacementContract.EdgeFilled`, `EdgeFillSource` and `edgeFillRel`. There are 63 such references and 3 missing names.
- Likely cause: `PlacementGeometryR2.olean` was compiled against a version of a dependency that the unified environment no longer contains.
  I did not verify the cause.
- Consequences: no closure walk over the request bridge or H6 can succeed; `#print axioms` for declarations depending on `FiniteFraming`
  does not cover the three missing constants.

What I did: the core audit `H2R5Audit` walks the full closure of the target, lemmas, sanity, adapters and the four skeleton copies, and
throws on any unknown constant (95 752 constants, 614 roots, only the three standard axioms). The separate `H2R5PortAudit` covers the eight
request-bridge and H6 copies; it allows exactly those three names, only when referred to from `PlacementGeometryR2`, and throws if they are
no longer reached. I could not fix the supplier (read-only).

## 7. Evidence

| Module | Receipt | Exit |
|---|---|---|
| `H2R5Target` | `build/H2R5Target-001.json` | 0 |
| `H2R5Lemmas` | `build/H2R5Lemmas-001.json` | 0 |
| `H2R5Sanity` | `build/H2R5Sanity-001.json` | 0 |
| `H2R5PortPhases`, `…Action`, `…Target`, `…Skeleton`, `…PostPassRaw`, `…PostPassTower`, `…BridgeTarget`, `…Bridge`, `…Transport`, `…OneChunk`, `…Trajectory`, `…Reductions` | `build/H2R5Port*-001.json` (12) | 0 each |
| `H2R5Reindex` | `build/H2R5Reindex-001.json`, `-002.json` (current) | 0, 0 |
| `H2R5Audit` | `build/H2R5Audit-001.json`, `-002.json` (current) | 0, 0 |
| `H2R5PortAudit` | `build/H2R5PortAudit-001.json` | 0 |

Audit output (`build/H2R5Audit-002.log`): `EXACT_TYPES PASS`, `OPEN_STATEMENTS_ARE_UNPROVED_DEFINITIONS PASS`,
`SHAPE_AND_SEPARATION_PINS PASS`, `REINDEXED_CONSUMERS_FREE_OF_OLD_EXPORT PASS`, `ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS`; axioms
`propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `admit`, `unsafe`, `partial`, `implemented_by`, `native_decide` or new axiom
in any source file.

## 8. Conduct

- I wrote only inside this directory. Everything else was read-only. No Git command that changes state, no install, no network, no
  sub-agent.
- Lean ran only through `environment/build.py` and `dev/probe/run.py`. There were 45 probe runs (001 is the environment test).
  - Failed while drafting: 002 (wrong names in an API query), 004–005 (namespace of `sigNeg`), 009, 012 (lemma drafts), 015–016 (sanity
    drafts), 024–029 and 034–035 (a namespace artefact of the generated copies, then missing imports that followed from it), 040 (the audit
    throwing on the supplier defect of §6).
  - Killed, not evidence: 033 (RSS watchdog at 8.5 GiB; the cause was unknown identifiers after relocating a namespace, fixed by one
    `open`), 044 (my own two-minute shell limit; rerun as 045).
- During drafting, `source/H2R5Lemmas.lean` briefly held a `sorry` and a placeholder definition. I removed both before the first official
  build of that module.
- One command of mine named a path under `/tmp` as an output directory. The directory did not exist, the script failed, and nothing was
  written there (checked).
- I deleted my own probe objects `dev/probe/objs/H2R5*.olean` after the official builds, so that later probes use the official objects.
