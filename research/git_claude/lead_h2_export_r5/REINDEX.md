# REINDEX — moving every consumer of the R3 blueprint to the R5 export

LEAD-CL-H2-EXPORT-R5. **The original theorem is INCOMPLETE.** This file is for the worker who edits the consumer packages. I could not edit
them (read-only). Instead I generated re-indexed copies of all twelve consumer files inside this package and compiled them. Every claim
below marked COMPILED has an official receipt in `build/`.

Paths: `SK` = `codex-4/research/git_codex/lead_section10_skeleton/source`, `RB` = `codex-4/research/git_codex/lead_section10_request_bridge/source`,
`H6` = `claude-q/research/git_claude/lead_h6_one_chunk/source`. Line numbers are those of the current files there.

> **Revision 2.1 (2026-11-13).** The consumer interface `BlueprintCore`, the one-token edit and the twelve generated copies are unchanged.
> Only the producer side moved: use `BlueprintR21`, `BlueprintR21.core`, `BlueprintR21.BhandleTrace`, `PresentationExportR21` and the
> adapters of `H2R5ReindexR21` wherever this file says `BlueprintR5`, `BhandleTrace5`, `PresentationExportR5`, `H2R5Reindex` (§7). Two
> lines missed in revision 1 are added in §3 (review R1).

## 1. The rule

The consumers read four things from a blueprint `B`: `B.raw`, `B.BhandleTrace`, `B.selectedIndex` and `B.index_eq` (review of the R4
export, F6). `H2R5Target.lean` freezes exactly this as a record:

```lean
structure BlueprintCore {R : OriginalRealization U} (E : Section10SkeletonR2.ImprovedEndsR2 R) where
  raw : Blueprint R E.raw
  BhandleTrace : ∀ i, Fin (raw.Bhandles i).three → Set (W U)
  selectedIndex : ℕ → ℕ
  selected_strict : StrictMono selectedIndex
  index_eq : ∀ i, raw.tailIndex i = E.selected.index (selectedIndex i)

def BlueprintR5.core (B : BlueprintR5 O) : BlueprintCore O.ends   -- BhandleTrace := B.BhandleTrace5
def coreOfR3 (B : BlueprintR3 E) : BlueprintCore E                 -- H2R5Reindex; the old chain keeps working
```

**The edit is one token.** In every consumer, replace the binder type `BlueprintR3 E` by `BlueprintCore E` and import `H2R5Target`. No
field name changes: `B.raw`, `B.BhandleTrace i k`, `B.selectedIndex`, `B.index_eq` keep their spelling. `E` stays an `ImprovedEndsR2 R`, so
no consumer needs to mention `H1Output`.

**Where R5 enters.** A consumer statement about Freedman's blueprint is used at `B.core` for `B : BlueprintR5 O`. A bare `BlueprintCore`
has a free trace field (COMPILED `core_trace_is_free`: every core has a sibling with empty traces). So a geometric target must not be
quantified over all cores. The link is the relation `RemainingGeometryR3.blueprint`; §4 gives its proposed meaning.

## 2. Every file and line (review F6 table, re-targeted)

"n×" is the number of binder replacements the generator made. Each generated module is the source file with only the edits of §1, a new
namespace, and the exceptions noted. All twelve are COMPILED (official exit 0, receipts `build/H2R5Port*-001.json`).

| Source file | Lines to edit | Generated module | Notes |
|---|---|---|---|
| `SK/Section10PhasesR3.lean` | 24, 55, 61, 89, 98, 107 | `H2R5PortPhases` (6×) | import `H2R5Target` instead of `Section10CanonicalR3` |
| `SK/Section10ActionR3.lean` | 20, 32, 64, 84 | `H2R5PortAction` (4×) | line 68 `B.BhandleTrace i k` is unchanged text; it now reads the core field |
| `SK/Section10SkeletonTargetR3.lean` | 25, 28, 29, 31, 33, 43, 47, 52, 58, 62, 67 | `H2R5PortTarget` (11×) | `RemainingGeometryR3` fields and `H2TargetR3`…`H6TargetR3` |
| `SK/Section10SkeletonR3.lean` | 26, 37, 64; delete 17–18 and 20–23 | `H2R5PortSkeleton` (4× before deletion) | see §3 |
| `RB/PostPassRawTarget.lean` | 18, 51, 62 | `H2R5PortPostPassRaw` (3×) | |
| `RB/PostPassTowerTarget.lean` | 16 | `H2R5PortPostPassTower` (1×) | |
| `RB/RequestBridgeTarget.lean` | 16 | `H2R5PortBridgeTarget` (1×) | |
| `RB/RequestBridge.lean` | 14 | `H2R5PortBridge` (1×) | |
| `RB/RequestTransport.lean` | 15 | `H2R5PortTransport` (1×) | |
| `H6/OneChunkTarget.lean` | 131 | `H2R5PortOneChunk` (1×) | `ExchangedChunk` (160–175) follows with no further edit |
| `H6/ChunkTrajectoryBridge.lean` | none | `H2R5PortTrajectory` (0×) | recompiled because it imports `OneChunkTarget` |
| `H6/OneChunkReductions.lean` | 18 | `H2R5PortReductions` (1×) | |

Namespace artefacts of generating copies next to the originals (the worker editing in place does NOT need them): the copies live in
`Poincare4D.H2R5Port`, `H2R5PortBridge`, `H2R5PortH6`; `Placement.` is written `Section10RequestBridge.Placement.`; the H6 copies open the
original `Poincare4D.Section10H6` for `TopChunkTarget`. The generator is `dev/port/gen.py` (reads the sources, writes the copies; rerunning
it reproduces `source/H2R5Port*.lean` byte for byte).

Files that are replaced or retired rather than re-indexed:

| File | Lines | Action |
|---|---|---|
| `SK/Section10CanonicalR3.lean` | 24–28, 30–40, 42–57, 60–61, 71–77, 81–85, 90–98 | superseded by `H2R5Target.lean`: `CanonicalPresentationR5`, `reindexedIncidenceR5`, `PresentationExportR5` (+`.boundary`), `BlueprintR5`, `BlueprintR5.BhandleTrace5`, `ExchangedBoundaryIdentificationTargetR5`. Keep `selectedTailR3` (63–65): the ports still use it. |
| `SK/Section10SkeletonAuditR3.lean` | 60, 68–69 | re-pin, §3 |
| `RB/RequestBridgeAudit.lean` | 33–61 | name-based; re-run only. It never walks the closure (see §5). |
| `codex-3/…/lead_triad_contract_r4/source/Section10AdapterTarget.lean` | 17–22, 24–37, 47–64 | mark superseded (pins the old types) |
| `claude-q/…/lead_section10_export_r4/source/S10R4ExportTarget.lean` | whole file | superseded; `emptySideTarget`, `H2ExportTargetR4` retired (believed false, review F3) |
| `integration/research/git_codex/{lead_section10_skeleton, lead_section10_request_bridge, lead_triad_contract_r4}`, `integration/research/git_claude/lead_h6_one_chunk` | same lines | re-sync after the edits |

## 3. The two lemmas the R4 review found missing, and the audit pins

**`nonsingular_of_normalizationR3` (SK `Section10SkeletonR3` 36–38) and `action_moves_intersectionR3` (63–66).** Both port with the binder
edit only; their proofs are unchanged. COMPILED in `H2R5PortSkeleton` (generated lines 31 and 58) for every core, and at an R5 core as
`nonsingular_of_normalization_core`, `action_moves_intersection_core` (`H2R5Reindex`).

**Two lemmas of that file do NOT port and must be deleted there.**
- `export_boundary_eqR3` (17–18) is about the old `PresentationExportR3`. Replacement: `export_boundary_eqR5` (`H2R5Lemmas`, COMPILED).
- `characteristic_trace_nonemptyR3` (20–23) is false for an arbitrary core. Replacements, both COMPILED: `characteristic_trace_nonemptyR5`
  for `B : BlueprintR5 O`, and `characteristic_trace_nonempty_core` for `B.core`.

**`Section10SkeletonAuditR3` line 60 and 68–69.** The old pins say that `BlueprintR3.BhandleTrace` is a derived definition which uses
`CompactTriadInterface.RelativeLayer.cells`. Replace them by these, which are checked by my throwing audit (`H2R5Audit`, COMPILED):

```lean
-- line 60: derived definitions, not fields
ns5 ++ `BlueprintR5.BhandleTrace5, ns5 ++ `PresentationExportR5.boundary, ns5 ++ `BlueprintR5.core,
ns5 ++ `CanonicalPresentationR5.threeTrace          -- plus the existing WhitneyActionR3.removed/.added
-- lines 68–69: the trace is the cell of the SAME R5.1 triad
(ns5 ++ `BlueprintR5.BhandleTrace5, ns5 ++ `CanonicalPresentationR5.threeTrace),
(ns5 ++ `CanonicalPresentationR5.threeTrace, `Poincare4D.TriadContractR3.Layer.cells),
(ns5 ++ `BlueprintR5.core, ns5 ++ `BlueprintR5.BhandleTrace5),
(ns5 ++ `reindexedIncidenceR5, `Poincare4D.TriadContractR51.OneTriad51.boundary),
(ns5 ++ `ExchangedBoundaryIdentificationTargetR5, ns5 ++ `PresentationExportR5.boundary),
(ns ++ `WhitneyActionR3.movedTrace, ns5 ++ `BlueprintCore.BhandleTrace)      -- ns5 = `Poincare4D.H2R5
```

**Two further uses of the deleted lemma (review R1; missed in revision 1).**

| File | Line | Content | Replacement |
|---|---|---|---|
| `SK/Section10SkeletonAuditR3.lean` | 103 | `#print axioms Poincare4D.Section10SkeletonR3.characteristic_trace_nonemptyR3` | It stops elaborating once the lemma is deleted. Replace by `#print axioms Poincare4D.H2R5.characteristic_trace_nonemptyR21` (or delete the line). |
| `codex-4/…/lead_section10_skeleton/dev/probe/RegressionGuardsR3.lean` (a probe, not a source) | 37 (the `example` at 34–37) | proves `B.BhandleTrace i k ≠ ∅` for `B : BlueprintR3 E` from the deleted lemma | Restate for `B : BlueprintR21 O`: `B.BhandleTrace i k ≠ ∅ := Set.nonempty_iff_ne_empty.mp (H2R5.characteristic_trace_nonemptyR21 B i k)`. For a bare core the guard is false (`core_trace_is_free`), so it must not be restated over `BlueprintCore`. |

Both replacements are COMPILED as statements: `characteristic_trace_nonemptyR21` (`H2R5LemmasR21`) and
`characteristic_trace_nonempty_coreR21` (`H2R5ReindexR21`). I did not edit either file (read-only).

`BlueprintCore.BhandleTrace` is a field by design. The pin that matters is the third one: the only core a target may use is
`BlueprintR5.core`, whose trace is the derived `BhandleTrace5` (COMPILED `core_trace : B.core.BhandleTrace = B.BhandleTrace5 := rfl`,
`movedTrace_core`).

## 4. The H2 statement in the re-indexed skeleton

After the edit, `H2TargetR3 R D E` reads `∃ B : BlueprintCore E, D.blueprint E B` (COMPILED as `H2R5Port.H2TargetR3`). Statements for the
skeleton owner, all COMPILED in `H2R5Reindex`:

```lean
def blueprintMeaning (R) (E) (K : BlueprintCore E) : Prop :=
  ∃ (O : H1.H1Output R) (B : BlueprintR5 O) (h : O.ends = E),
    h ▸ B.core = K ∧ classToTailTarget5 B ∧ chunkMorseProvenanceTarget B

theorem h2TargetR3_of_h2TargetR5 (D : H2R5Port.RemainingGeometryR3 R)
    (hD : ∀ O (B : BlueprintR5 O), classToTailTarget5 B → chunkMorseProvenanceTarget B → D.blueprint O.ends B.core)
    (h : H2TargetR5 R) (O : H1.H1Output R) : H2R5Port.H2TargetR3 R D O.ends

theorem h1_h2_chain (D) (hE : ∀ O, D.protected_exchanges O.ends) (hD : …)
    (h1 : H1.H1Target R) (h2 : H2TargetR5 R) : ∃ E, D.protected_exchanges E ∧ H2R5Port.H2TargetR3 R D E

theorem h2TargetCore_of_h2TargetR3 …   -- the OLD R3 statement also gives the re-indexed one, through coreOfR3
```

Proposed instantiation: `D.protected_exchanges := H1.protectedExchanges R` (review of H1, R1) and `D.blueprint := blueprintMeaning R`. Then
`hE` is `fun O => ⟨O, rfl⟩` and `hD` is `blueprintMeaning_core`.

**What is not provided, on purpose.** There is no adapter from `H2TargetR5` to the old `H2TargetR3` over `BlueprintR3`. `BlueprintR3`
contains `PresentationExportR3`, whose `CompactTriad` demands a smooth immersive cell at every handle corner. An R5.1 triad does not supply
that, and the corner obstruction says it cannot (`lead_triad_one_pair/REPORT.md`; conditional transfer in `lead_section10_export_r4`). The
adapter named in the task is therefore delivered against the re-indexed `H2TargetR3`, not the old one.

## 5. H6

- `OneChunkTarget` reads the blueprint through `B.raw.z i` (carrier, `side`, `side_chart`), `B.raw.Xhandles i`, and `I.removed`/`I.added`,
  which are moved images of `B.BhandleTrace`. All of this is in the core. The port is the one binder at line 131 (COMPILED).
- At an R5 core, the removed traces start inside the legacy chunk: `trace_in_chunk_core` (COMPILED). This uses the collar/slab equivalence
  (`core_subset`) and `Blueprint.B_in`.
- H6 compares side coordinates of the chunks `z i`. Those are legacy `RelTriad` data. The R5 export fixes the side coordinates of the
  legacy `B i` and `X i` through `CollarSlabEquivalence.side_chart_eq`, normalized by `product_bottom`. Nothing in H6 reads them today.

**Supplier defect found while auditing (not caused by this package).** The environment loaded by `RequestBridgeTarget` and `OneChunkTarget`
contains dangling references: `PlacementContractR2.FiniteFraming` (module `PlacementGeometryR2`) refers to
`Poincare4D.PlacementContract.EdgeFilled`, `EdgeFillSource` and `edgeFillRel`, and no loaded module defines them (probe run 042, on the
original modules only). Consequences: a closure walk over the request bridge or H6 cannot succeed, and their `#print axioms` output does
not cover those three constants. My `H2R5PortAudit` pins exactly these three names, requires that only `PlacementGeometryR2` refers to
them, and throws if they stop being reached. The owner of the unified environment should rebuild or re-sync `PlacementGeometryR2`.

## 6. How to type-check a port

```
python3 dev/port/gen.py source          # regenerate the twelve copies from the read-only sources
python3 environment/build.py H2R5PortPhases   # then Action, Target, Skeleton, PostPassRaw, PostPassTower,
                                              # BridgeTarget, Bridge, Transport, OneChunk, Trajectory, Reductions (this order)
python3 environment/build.py H2R5Reindex
python3 environment/build.py H2R5Audit ; python3 environment/build.py H2R5PortAudit   # about 80 s each
```

## 7. Revision 2.1 names

| Revision 1 | Revision 2.1 | Module |
|---|---|---|
| `PresentationExportR5` (+`.boundary`, `.toChunk`) | `PresentationExportR21` (+`.boundary`, `.toChunk`); `middle_eq` now at the time-one map | `H2R5TargetR21` |
| `BlueprintR5`, `.Bexport5`, `.Xexport5`, `.BhandleTrace5`, `.core` | `BlueprintR21`, `.Bexport`, `.Xexport`, `.BhandleTrace`, `.core` | `H2R5TargetR21` |
| `classToTailTarget5`, `chunkMorseProvenanceTarget`, `ChunkTailProvenance` | `classToTailTargetR21`, `chunkMorseProvenanceTargetR21`, `ChunkTailProvenanceR21` | `H2R5TargetR21` |
| `inTailTarget5` (literal; false under the carved convention) | `inTailTarget5R21` | `H2R5TargetR21` |
| `slabFacesTarget5` | `slabFacesTargetR21`, with `slabConventionR21` | `H2R5TargetR21` |
| — | `middleLevelRegularTarget` (for H3) | `H2R5TargetR21` |
| `H2TargetR5At`, `H2TargetR5` | `H2TargetR21At`, `H2TargetR21` | `H2R5TargetR21` |
| `ExchangedBoundaryIdentificationTargetR5` | `ExchangedBoundaryIdentificationTargetR21` | `H2R5TargetR21` |
| `blueprintMeaning`, `h2TargetR3_of_h2TargetR5`, `h1_h2_chain`, `movedTrace_core`, `…_core` | `blueprintMeaningR21`, `h2TargetR3_of_h2TargetR21`, `h1_h2_chainR21`, `movedTrace_coreR21`, `…_coreR21` | `H2R5ReindexR21` |

The audit pins of §3 keep their shape with these names; `H2R5AuditR21` checks them (COMPILED). One new consumer-side fact: at an R2.1
core, `T.N i 0 = (B.Bexport i).equivalence.middleLevel` (`rawMiddle_first_coreR21`, COMPILED). The first level of the raw middle phase is
therefore a set inside the legacy chunk that reaches its side, and it still contains the marks at their literal positions.
Build order for revision 2.1, after the revision 1 modules: `H2R5TargetR21`, `H2R5LemmasR21`, `H2R5SanityR21`, `H2R5ReindexR21`,
`H2R5AuditR21`.
