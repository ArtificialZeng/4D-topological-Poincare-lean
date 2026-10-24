# Probe provenance: CL-RESUME-C3-OUTSIDE-TIME-ZERO

Every probe run is kept, failed ones included, as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Probes use the same `lean` and LEAN_PATH as `environment/build.py`, but write no receipt and no olean.

## The runner

- `build/probes/probe.py` has a 6 GiB RSS / 240 s self-watchdog.
- **Raised-limit diagnostics.** Runs `011`, `013` and `014` were made with an uncommitted scratchpad copy of the same runner (`probe12.py`). Its RSS limit was raised (12 GiB for `011`, then 9 GiB) to see whether the blow-up ends. The copy archives into THIS `runs/` directory in the same format, so these runs are kept like all the others.

## Runs

| run | file | exit | reason | peak | note |
|---|---|---|---|---|---|
| 001 | OutsideSeamTarget | 0 | – | 4.03 GB | first freeze; byte-identical to the `OutsideSeamTarget-001` source |
| 002 | OutsideSeamReadout | -9 | RSS | 6.59 GB | first readout attempt; killed |
| 003 | BisectChild | -9 | RSS | 6.93 GB | child clause only; killed |
| 004 | BisectSmall | -9 | RSS | 6.78 GB | one small lemma; killed, so the proof was not the cause |
| 005–007 | BisectA/B/C | -9 | RSS | 6.73–6.81 GB | further bisection; all killed |
| 008, 009 | BisectImport, BisectImport2 | -9 | RSS | 6.52, 6.73 GB | imports only, NO proof; killed |
| 010 | RecheckTarget | -9 | RSS | 6.55 GB | the three frozen imports alone; killed |
| 011 | BisectImport2 | -9 | RSS | 13.10 GB | 12 GiB limit: no plateau, so runaway, not merely large |
| 012 | ImpSeamChart | 0 | – | 3.81 GB | `import SeamChart` alone is fine |
| 013 | ImpTruncatedC3Incidence | -9 | RSS | 10.22 GB | 9 GiB limit; `import TruncatedC3Incidence` alone runs away |
| 014 | ImpIncomingAtlas | -9 | RSS | 10.19 GB | 9 GiB limit; `import IncomingAtlas` alone runs away |
| 015 | CrossGerm | -9 | RSS | 6.79 GB | previous task's germ imports, under THIS scope's path; killed |
| 016 | ImpTruncatedC3Incidence | 0 | – | 4.03 GB | same file as `013`, with `objects/OutsideSeamTarget.olean` MOVED ASIDE: the cause is confirmed |
| 017 | C3OutsideTimeZeroReadout | 0 | – | 4.09 GB | after the re-freeze; byte-identical to the official `C3OutsideTimeZeroReadout-001` source |
| 018 | C3OutsideTimeZeroImmersion | 0 | – | 4.08 GB | immersion target, without the zero-branch corollary |
| 019 | C3OutsideTimeZeroImmersion | 1 | – | 4.08 GB | the zero-branch corollary added; two `motive is not type correct` rewrite errors (lines 100, 102) |
| 020 | C3OutsideTimeZeroImmersion | 0 | – | 4.08 GB | `ht` via `change … = 0; rw [hd, neg_zero, zero_div]`, plus `change` with the explicit circle argument before `rw [ht]`; byte-identical to the official `C3OutsideTimeZeroImmersion-001` source |

## Diagnosis (the import cycle)

- **Cause.** My first module name `OutsideSeamTarget` is ALSO the name of the atlas-library module in `claude/…/actual_three_stage_smooth_atlas/objects`. My objects directory comes first on LEAN_PATH.
- **Effect.** Once my `OutsideSeamTarget.olean` existed, the transitive imports of `TruncatedC3Incidence`/`IncomingAtlas` resolved `OutsideSeamTarget` to MY module. My module imports `TruncatedC3Incidence`, so this was a cycle.
- **Evidence.** `012` (an import that does not reach `OutsideSeamTarget`) passes; `013`/`014` run away; `016` passes with my olean moved aside.
- **Repair.** See `FREEZE.md`: the byte-identical rename to `C3OutsideTimeZeroTarget`, removal of the shadowing olean, then a rebuild. After the repair each owned module name occurs exactly once on the 845-entry LEAN_PATH. `OutsideSeamTarget` again resolves only to the atlas library.
- The proof bodies were never the cause. The precautionary rewrites (`rfl`/`change` in place of a heavy `simp`, an explicit anonymous constructor for `h0`) were kept because they are clearer.

## Cross-scope diagnostics (moved here)

While diagnosing, I ran two control probes in my PREVIOUS scope `actual_child_core_native_germs`, using that scope's own runner and environment. The point was to show the same imports are fine on a path without my shadowing olean.
- `008-RecheckGerm`: the previous frozen target rechecked; exit 0, 4.05 GB, std3.
- `009-CrossImp`: `import TruncatedC3Incidence` alone; exit 0, 4.03 GB.

These four files and their two probe sources were never committed there. To keep that scope unchanged (as I must not write other scopes), they were COPIED byte-identically (`cmp`) into `build/probes/cross_scope_from_child_core_native_germs/`. The untracked originals were then removed. `git status` of `actual_child_core_native_germs` is clean again. Lean probes write no oleans, so nothing else was created there.
