# DS-013 — original end-center coordinate control

**Status:** `AUTHOR_KERNEL_PASS_PENDING_PEER`
**Task:** `DS013-END-CENTER-CONTROL`
**Proof engineer:** DeepSeek proof engineer `<deepseek@local.invalid>`
**Branch/worktree:** `agent/deepseek-4` in `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-013-end-center-control`
**Gate completed (UTC):** 2026-10-18T18:00:35Z

This is an author kernel gate. It is **not** peer acceptance, root integration, or a
claim of full theorem completion.

## Result

The frozen 341-line source `EndCenterControl.lean`
(sha256 `ae948aa61ff0511667edcc83c470cf2b997e40e1058e8a2826afd4c76f870a5b`)
was actually compiled into an initially empty target prefix with Lean 4.35.0
(commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

- Source compile exit `0`; **0 errors**, **3 linter warnings**, preserved below.
- All-owned audit: **21 stored = 21 indexed** declarations; 0 private, 5 internal;
  no `unsafe`, `partial`, or `implemented_by`; axioms only
  `{propext, Classical.choice, Quot.sound}`.
- Actual loader: **5,569 modules** = the owned target plus **5,568 frozen
  fresh_gate_02 bank modules**; **33,408** bank source/main/native-family files
  were hash-bound. The target object is the empty-prefix object
  (sha256 `a2565c399bb52eec11c8af12c1c2803830c1b72140df30ccc2952204ee24fe0e`).
- Bookend: **38,988** controlled input hashes are identical before and after.
- All six literal signature checks pass, including the arbitrary-index finite bad
  set, the actual lift coordinates with actual local finiteness and finite
  positive superlevels, the `Fin 2` calibration, and the `Empty` boundary.
- No reference recompile was performed; the frozen bank was used read-only.

## Source warnings (all three, preserved and not silenced)

```text
EndCenterControl.lean:134:13: warning: Variable name `hR` is not explicitly referenced.
EndCenterControl.lean:311:8: warning: `simp` already closes the goal
EndCenterControl.lean:312:8: warning: `simp` already closes the goal
```

The first is `linter.unusedVariables`; the latter two are
`linter.unnecessarySimpa` (hints: `simp [hqval0]` and `simp [hqval1]`). No
`set_option linter ... false` or other linter suppression occurs in the source.

## Substantive terminal

For an original compact Hausdorff `M`, an original open embedding `u : E4 → M`,
and an original injective locally finite singleton family `f` in the puncture:

- the complement in the puncture of `u '' ball 0 r` is compact (`r > 0`);
- the actual bad set `{i | f i ∉ u '' ball 0 r}` is finite for arbitrary index;
- if all original centers lie in `u '' ball 0 R`, there are actual coordinates
  `q` with `punctureMap u hu (q i) = f i`, `q` injective, `q` locally finite in
  the puncture, `‖q i‖ < R`, and every positive norm superlevel finite.

`q` and the finite-superlevel conclusion are outputs of the terminal. No
properness, Newman, or supplied-`q` assumption is used. The `Fin 2` calibration
has a genuine bad center at radius 1, and the `Empty` boundary instantiates the
same terminals.

## Gate attempts (source unchanged throughout)

The prepared `dev/run002/final_gate.py` was executed first, exactly as prepared.

1. **Attempt 1 — prepared gate, mechanical failure preserved.**
   Full compile, loader, and all-owned audit succeeded; the script then failed at
   `json.loads` because Lean renders the axiom list as
   `[propext, Classical.choice, Quot.sound]`, not JSON. Evidence:
   `dev/run002/final.attempt1-prepared-failed/`.
2. **Attempt 2 — parser repair, mechanical failure preserved.**
   `final_gate.attempt2.py` added a Lean-list parser. All checks through the six
   signature checks passed; the remaining fallback assertion incorrectly applied
   `/deepseek` exclusion to the owned target object itself, whose path necessarily
   contains `/deepseek-4`. Evidence:
   `dev/run002/final.attempt2-failed-pathcheck/`.
3. **Attempt 3 — path-check repair, PASS.**
   `final_gate.attempt3.py` restricts the fallback check to non-target bank
   modules. It was run from a genuinely absent `final` prefix and passed. Evidence:
   `dev/run002/final/`.

The source hash was identical in all three attempts. No source, proof, or
statement was changed to obtain the pass.

## Preserved prior work

`dev/run001/EndCenterControl.run001.lean` (sha256
`adcfc241d59b1f69d1e41dc069ac8c493a67d046d543cbffc52656951256c90d`) and
`dev/compile.log` (sha256
`0075970a5d1db2517c37b5d2a69372992898df9397977b8c6085964ee220cbcf`) are retained,
including the recorded `:271:24` maximum-recursion failure. They were not
overwritten.

## Evidence retention

`EVIDENCE_SHA256.tsv` indexes the retained evidence by SHA-256 and byte size.
Large raw ledgers (compile/loader/audit logs, loader ledger, bank binding,
before/after ledger, and target objects) are kept on disk and intentionally not
committed as blobs; `FINAL_FREEZE.json` lists the seven largest with hashes.

## Boundaries

- Author verification only; independent peer review and root integration remain.
- No integration-registry or other worktree edit.
- No full Poincaré, global tube, or \(S^2\) claim.
- No source weakening, `sorry`/`admit`/`axiom`, `unsafe`/`partial`, or global
  linter disabling.
