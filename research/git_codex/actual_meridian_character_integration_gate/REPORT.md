# Actual circle detector and meridian infinite-order assembly kernel gate

PASS_FRESH8_ALL210_STD3. This is a mechanical kernel gate by the original proof author. Independent semantic review is supplied separately by the two already frozen PASS reports; this run does not claim fresh semantic independence. Human expert: NOT_REVIEWED. The original Freedman theorem remains NOT_COMPLETE.

The scope is the actual one-kink core-deleted raw boundary `Exterior (oneSign s)` for both signs, its actual circle-valued `wholeDetector`, normalization at `peripheralBase (oneSign s)`, and the actual meridian loop and character proving injectivity of all integer meridian powers. The longitude candidate modules are excluded from the assembled source set and are explicitly rejected by the gate if present among imports.

## Frozen mathematical inputs

- First four modules: parent/review supplied commit `d57769cb7dc2b52d56779efe181d5724f9dd03ae`.
- Whole detector descent two modules: `1ab1c108b21ea26018c5890e7304d01e8f528bf1`.
- Meridian evaluation and character two modules: `8ed7eb7f0e533fccc118679359cb0d2aeb2b168d`.

All eight source files were copied byte for byte from the frozen author scope into this isolated `source/`; hashes agree with both independent semantic review manifests, before copying and at finalization. No Git command was used; commit identities are provenance supplied by the parent and frozen review manifests. No author proof source was changed. The separate semantic evidence is `../actual_boundary_detector_semantic_review/READY_FOR_ROOT.json` and `../actual_meridian_character_semantic_review/READY_FOR_ROOT.json`, both semantic_decision PASS, with source and review artifact hashes recorded in `source-manifest.json`.

## Fresh assembly and coverage

The new `objects/` was initially empty. The inherited dependency `LEAN_PATH` excludes the old author's eight-module object directory; there were no inherited object collisions for these module names. Only the eight mathematical modules below were freshly compiled, in their actual import order, then the single owned gate. Every mathematical compile succeeded on attempt 001 with an empty log. No ancestor library, old proof bank, Mathlib or differential-geometry source was rebuilt.

| Mathematical module | Actual environment module index | All owned declarations | Compile exit/log |
|---|---:|---:|---|
| `ActualPuncturedBoundary` | 6901 | 31 | 0, empty |
| `ActualOutsideDetector` | 6902 | 23 | 0, empty |
| `ActualLocalDetector` | 6903 | 34 | 0, empty |
| `ActualDetectorSeam` | 6904 | 22 | 0, empty |
| `ActualDetectorPortCompatibilityProof` | 6905 | 27 | 0, empty |
| `ActualWholeDetector` | 6906 | 42 | 0, empty |
| `ActualMeridianDetector` | 6907 | 22 | 0, empty |
| `ActualMeridianCharacter` | 6908 | 9 | 0, empty |
| Total | exact eight modules | 210 | all eight pass |

`IntegrationGate-002` passes. It iterates the non-export-filtered environment and identifies ownership only by the exact `getModuleIdxFor?` index and `env.header.moduleNames`. Each expected module name must occur exactly once. Every one of the 210 declarations, including private/generated names, has transitive axioms contained in `propext`, `Classical.choice`, `Quot.sound`; every owned axiom/unsafe/partial/implementedBy declaration is rejected. Thus `sorryAx` and custom axioms are rejected by the axiom allowlist, rather than by source-text search. The module indices and every declaration/axiom row are recorded in the successful gate log.

The same gate prints 19 full explicit terminal types with `pp.all`, `pp.deepTerms` and a high formatting step bound. The successful complete log is 946922 bytes and has no ellipsis character, error or warning. Types include the literal actual outer/meridian quotient formulas, whole-rim compatibility, `wholeDetector` and both restriction equations, the genuine whole-detector existence producer, pointwise actual meridian evaluation, normalized based circle map, exact equality to the native standard once-positive loop, the actual fundamental-group character, its meridian value and all-integer-power injectivity/identity criterion. The terminal transitive axiom lists are also printed.

`direct-import-resolutions.json` records the actual direct imported objects selected by the exact `LEAN_PATH`; every import of one of these eight modules resolves to this fresh assembly's object. The only fresh objects are the eight mathematical objects and the one gate object.

The first gate attempt failed because its engineering counter `hits` lacked an explicit `Nat` annotation, causing a Lean meta-message inference error. Its complete log and exact source snapshot are preserved. Only the gate source was corrected, then the gate was recompiled with `gate-only`; the eight mathematical modules were not recompiled again. There was no mathematical naming conflict and no change to author proofs.

## Exact commands and environment

Compiler: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

Initial command, from `/Users/zeng/Lean4D-worktrees/codex`:

```text
python3 research/git_codex/actual_meridian_character_integration_gate/build.py
```

Gate-only repair command:

```text
python3 research/git_codex/actual_meridian_character_integration_gate/build.py gate-only
```

Each actual Lean command, working directory, complete `LEAN_PATH`, source before/after hash, compiler version, exit code, elapsed time, log hash and output object hash is retained in its receipt. `environment.json` pins the inherited read-only ancestor environment; `source-manifest.json` pins every original/copied source and both prior semantic reports. The final `manifest.json` records every successful artifact plus the preserved failed engineering gate. The driver never invokes Lake, Git, state editing, UI, or ancestor compilation.

## Scope boundary

The proved assembled endpoints are `wholeDetector : C(Exterior (oneSign s), Circle)`, its actual outside/local value laws, the actual normalized meridian being exactly the standard positive loop, and `meridianCharacter` on the actual exterior fundamental group with `χ(μ) = Multiplicative.ofAdd (1 : ℤ)`. Its real consumer `meridian_zpow_injective` gives infinite order of the actual meridian.

This gate does not include the two longitude modules, prove any λ/μ peripheral relation, identify preferred Kirby framing, refute a pointwise trace interface, recognize a Casson handle, prove Theorem 5.1, or complete the original theorem. Existing ancestor proofs are inherited as compiled dependencies; their closed proof bank is not freshly rebuilt here.

Elapsed scope time at finalization: 4.73 minutes. Ready evidence: `READY.json`.
