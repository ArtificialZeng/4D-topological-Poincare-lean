# LEAD-CX-TOPCHAIN A — BLOCKED before target freeze

2026-11-10. Codex proof engineer under Claude. The original theorem is INCOMPLETE.
No proof of A was written. B and C were not started, in accordance with the ordered task's stop-on-block rule.

## Candidate statement, not a successful freeze

`source/OriginalRealizationProductTarget.lean` proposes the following definitions in
`Poincare4D.OriginalRealizationTerminal`:

- `OwnRealizationProduct`: for each Type-0 original homotopy sphere `N`, its homotopy equivalence `h`,
  a puncture `p`, a selected puncture atlas `c`, its `IsManifold` proof `hc`, and an open `U` carrying an
  `OriginalRealization U`, provide the unmarked homeomorphism from that literal `CappedCylinder U`
  to the same puncture times `unitInterval`. The solver receives `h`, `p`, `c`, `hc`, and the entire realization.
- `originalRealizationProductTerminal.{u}`: that solver implies the original homeomorphism conclusion
  for every `M : Type u` with the original topological/atlas/homotopy-sphere hypotheses.

This requests no product for an unrealized `U` and permits every field of the producer's realization as input.
**Neither definition has been successfully elaborated by Lean. Neither is a frozen target or a theorem.**
The current candidate source SHA-256 is
`8c75d1d7322948501622137a4a796aa929aa290acaf59da2cb83607714b926d7`.
The earlier candidate, with a canonical adapter import, has SHA-256
`b7497cf773a9103ec17af5189b6709a1d746da55c24b06d831c8c336d9e7bd17`.
The only source change was choosing the existing short adapter module; no proof was written before freezing.

## Obstruction and evidence

Every target attempt fails at line 1 during import loading, before checking these definitions.
The initially reused `compact_block_stage_gluing` environment cannot resolve `RelativeAgree`.
Appending the newer `actual_original_immersion_cap_pair` cache finds an unrelated module of that name;
loading then fails on a duplicate declaration:

```
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandleLink failed,
environment already contains 'EdwardsKirbyDerivedHandlePair.actualLowerUpperJoin' from DerivedHandleLink
```

The original realization's own historical environment, combined with the universe-lift cache, exhibits
the same failures. Its `Contract` resolution selected `top_cell_shell_contract/build/Contract.olean`,
which imports canonical `ActualOpenChart`, while another branch imports the corresponding short names.

The official diagnostic module `InspectObjectImports` reads object import headers without importing
the broken mathematical closure. It identifies this branch (intermediate names are retained in its log):

```
OriginalCountableMorseDecomposition
 → UniverseActualPunctureSmoothing → SmoothAtlasTransport → …
 → ShellFormalComparison → ShellPointTime → ShellIsotopyEndpoint → FinalAssembly
```

`FinalAssembly` resolves to
`/Users/zeng/Lean4D-worktrees/deepseek/.lake/collaboration/DS-027-FINAL-ASSEMBLY/20261018T214649Z/objects/FinalAssembly.olean`
and imports `RelativeAgree` and `Contract`. The historical `RelativeAgree` is at
`/Users/zeng/Lean4D-worktrees/deepseek/.lake/collaboration/DS-027-RELATIVE/20261018T213826Z/objects/RelativeAgree.olean`;
its header imports **`Relative2`**. Selecting that object and the historical DS-026 `Contract` instead
produces the final error: **unknown module prefix `Relative2`** (target receipt `-006`).

An exact-filename search under `/Users/zeng/Lean4D-worktrees` and the original project root found no
`Relative2.olean` or `Relative2.lean`. This is a bounded filesystem observation, not a claim that no copy
exists elsewhere on the machine. The final worktree search result is retained in
`build/exact-cache-search.txt` (the sole match is the separate top-cell-isotopy `Spec.olean`).

Restoring a coherent historical cache closure is required before this candidate can be frozen. Merely
adding the modern same-named `RelativeAgree` is not a repair. Dependency recompilation is explicitly
forbidden by this dispatch, so no dependency was rebuilt and no other worktree was changed.

## Official compiler and complete attempt record

`environment/compiler-version.txt` records official Lean **4.35.0 Release**,
commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64-apple-darwin24.6.0.
`environment/build.py` is copied unchanged from `compact_block_stage_gluing/environment/build.py`.
It imposes a 240-second / 4-GiB RSS watchdog and writes a source snapshot, log, receipt, source hashes,
environment snapshot/hash, wrapper hash, exit code, and peak RSS for every attempt.
All dependency paths are read-only; outputs are inside this scope's `objects/`.

| Module / build receipt in `build/` | Exit | Result |
|---|---:|---|
| `OriginalRealizationProductTarget-001.json` | 1 | Missing `RelativeAgree`; initial reused environment |
| `OriginalRealizationProductTarget-002.json` | 1 | Missing `RelativeAgree`; added universe-lift environment paths |
| `OriginalRealizationProductTarget-003.json` | 1 | Duplicate `DerivedHandleLink`; added newer cap-pair environment paths |
| `OriginalRealizationProductTarget-004.json` | 1 | Missing `RelativeAgree`; historical realization environment and short adapter import |
| `OriginalRealizationProductTarget-005.json` | 1 | Duplicate `DerivedHandleLink`; added only modern cap-pair object directory |
| `OriginalRealizationProductTarget-006.json` | 1 | Missing `Relative2`; selected historical `RelativeAgree` / `Contract` |
| `InspectObjectImports-001.json` | 0 | Bounded object-header trace; initial traversal bound insufficient |
| `InspectObjectImports-002.json` | 0 | Larger bounded traversal; traces both short and canonical branches |
| `InspectObjectImports-003.json` | 0 | Also records historical candidate headers and constant names |

All watchdog reasons are null. No killed job was rerun. The diagnostic exit-0 results are **not proofs
or successful target builds**. Every prior source/environment version remains in the build snapshots
and `environment/archive/`; the `*.console.txt` files are supplementary captures.

## Axioms, consumption, and source comparison

`#print axioms` output for a new terminal: **unavailable, because no terminal was defined or compiled**.
There is no consumption-gate success claim. No new mathematical theorem consumes any prior theorem.
The existing source ingredients inspected for the proposed proof were:

- `OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition`;
- `UniverseTopologicalReduction.poincare4d_of_type0`;
- `compactSpace_of_homotopyEquiv_sphere4`;
- `contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4`;
- `ActualProductConsumer.endRespectingProduct_of_unmarked`;
- `ActualProductConsumer.capToBaseOfProduct`;
- `OriginalRealization.cap_euclidean` (a structure field);
- `nonempty_homeomorph_sphere_of_euclidean_puncture`.

The two named integration source files `OriginalCountableMorseDecomposition.lean` and
`PoincareUniverseLift.lean` were compared byte-for-byte with their `codex` cache-provider sources and agree.
This does not certify the transitive cache closure, which is precisely what failed here.

The skeleton's quantifier-mismatch observation is correct on source inspection. Its list of source
ingredients does not establish that their cached import closure currently loads; the statement that H9
is a small remaining step must be distinguished from a buildable result. No mathematical contradiction
or counterexample to the proposed terminal has been found.

## Files and limits

The candidate target and diagnostic are in `source/`; all receipts/logs/snapshots are in `build/`;
compiler/configuration/wrapper snapshots are in `environment/`. `STOP_RECORD.json` indexes every
compiler attempt and records the obstruction. No Git-state-changing command was run. No existing file
outside these new reporting scopes was edited. No dependency rebuild was run.

NOT CLAIMED: a target freeze, a proof of A, an axiom audit of A, a consolidated endpoint B,
any topology result C, the actual proper product, or the original Poincare theorem.
