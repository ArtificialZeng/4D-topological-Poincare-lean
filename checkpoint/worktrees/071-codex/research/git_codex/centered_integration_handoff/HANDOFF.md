# Terminal integration recompile: exact accepted-bank inputs

Planning only. No gate was rerun, no source/object was changed and no Git action was taken.

`TERMINAL_RECOMPILE_INPUTS.json` is the machine-readable handoff. It gives exact tool/source/bank/receipt paths and hashes, expected native import flags, ledger schemas, the target-family exclusion and expected counts. `environment.accepted-bank.json` is the existing driver's actual environment schema: required `LEAN_PATH` string, optional `scope` string. The Lean executable itself comes from the trusted local configuration, not a task payload.

The complete accepted bank is:

`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects`

Its FINAL is `f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b`, combined verification `49cdeddc5655b5b9ed2b6148b293308e7f8518173afd33c1d21a20ac0ebeb9e0`. The two exact ledgers are `fresh_gate_02/inherited-source-object-pairs.json` (6,364 rows with list-encoded families) and `fresh_gate_02/fresh-source-object-pairs.json` (12 rows with dictionary-encoded families).

For strongest terminal isolation, compose a **new** prerequisite prefix from their union, omitting the complete `PunctureCenteredTube` family. Do not delete anything in the accepted bank. `TERMINAL_PREREQUISITE_MODULES.json` gives the exact 6,375-module allowlist: **11 other freshly rebuilt targets + 277 source-produced references + 6,087 unaffected old modules**. All paths/hashes come from those two ledgers; do not search another cache for missing files. Give the new filtered prefix as `LEAN_PATH`; the integration driver must prepend its new empty output prefix.

The supplied existing-bank environment file can also locate the full read-only bank, but it contains the prior terminal object. A caller using it directly must always compile the committed integration source into its own fresh output and prove that the native audit selects that new object. The filtered recipe above removes this fallback ambiguity entirely. Neither an author/development object nor an earlier failed prefix is needed.

Terminal identity is the **flat** module `PunctureCenteredTube`. Its unchanged source hash is `dacc4bfddfbd46efcbf603cde6be3af01b4aae21ff429210e6c51b0bfe15231c`; its exact original source and frozen source snapshot paths are in the input JSON. The root must supply and hash-check the actual committed integration source. Expected imports are the same flat `PunctureRaySeedPrimitive`, `OneStep`, `AnchoredTubeRecenter` and qualified `Mathlib.Topology.Metrizable.Uniformity`, plus native implicit Init entries. Relocating a file while preserving this module identity is different from rewriting these imports into canonical module names. A canonical rename/rewrite would need the corresponding module/source/object production bindings; the flat objects must not simply be renamed or mixed with canonical identities.

A successful terminal-only gate should obtain a newly compiled original source, actual selected terminal in its fresh prefix, **5** owned declarations (all private/generated included), unchanged strict flags/std3 checks, and the original three signatures/axioms. Expected full loader set is the same **6,376** modules. The old reference strict FAIL remains paired with the exact root disposition `06bb278bd2cff40305d0102037e7661876865b5c`; this is not a claim of one uniform strict PASS for the whole bank. Input family/source/main hashes must remain fixed and all output hashes must be recorded.

The DS010 source-level risk assessment is in `DS010_SEMANTIC_RISK.md`. It proposes a genuine finite induction, but does not assert that this new producer has been implemented or compiled.
