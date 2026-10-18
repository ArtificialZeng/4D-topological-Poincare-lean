# DS-022 recovered author-compiled handoff

Status: actual main-source build succeeds; usable development candidate, not independent milestone acceptance. DeepSeek authored the geometric proof. Codex recovered the stopped receipt and replaced the duplicated precomposition implementation by an alias to the existing proof; it did not redo the geometry.

## Exact result

`DSOriginalPerforatedSource.exists_original_perforated_source` uses the original compact metric E4-charted manifold M, original p, contractible original puncture, arbitrary index type, and original charts c with the specified radius-two source containment, pairwise separation and local finiteness. It proves the union of the SAME radius-one closed holes is closed; constructs its literal open complement U, a jointly total-regular ψ starting at identity, slice open embeddings, and an endpoint open embedding j:P→U with the exact endpoint formula. No supplied normalization, ray family, Ψ, Countable instance or replacement holes enter the statement.

`precomposeOpen` is now an abbreviation for `LashofSourceTransport.precomposeOpen F j hj`; `precomposeOpen_eval` retains the exact formula for every parameter a and original point x. `exists_localHomeomorph_of_original` supplies the direct consumer from an actual local homeomorphism on the produced complement. The partial regular family/local homeomorphism on U remains an explicit input; this does not construct that missing realization, full S2, or the original Poincare theorem.

## What happened to the bounded run

The runtime `DS-022-609fe497719f46a29c541251b3b0d32d` stopped with STEP_LIMIT (counter 41, configured maximum 40), runner exit 130, after 675.58 seconds. It had already compiled the main source successfully. Its actual final tool result records `EXIT=0 START=2026-10-18T19:38:09Z END=2026-10-18T19:38:12Z`, zero log bytes. Original source SHA: `99d74229164a7c013758feead5e89d9613981e82cc18e1eeaac84e79b7dc7d4b`. The empty original `build/compile.log` and original `objects/` are unchanged.

Relevant tool calls/results were copied verbatim (without model reasoning) to `build/retained-author-compile-events.json`. They include the earlier successful compile and four printed theorem-axiom results containing only propext, Classical.choice and Quot.sound. That combined check command's final shell exit was 1 because its trailing search found no prohibited token; its Lean output explicitly records EXIT 0. These are preserved author evidence, not a new all-owned audit of the repaired source. No audit was rerun.

The original source before the alias repair is retained as `build/OriginalPerforatedSource-before-alias.txt`. No experiments or optional horn consumer were added. The repair changed only one import, the precomposition definition into an abbreviation, and its attribution comment.

## Actual recovery builds

Official executable: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

1. Existing unchanged `FlatSourceOpenTransport.lean` from `C/research/git_codex/cubical_index_one_handle/` was compiled once into this task's private `recovery-objects/`, SHA `d7949ab4a60ca242c66cbffa4f99d16e476b2d7e90dc3ded49dfecdc19eebea9`, exit 0, zero diagnostics. It imports the same single `LashofHandleContract` selected by the existing union. Reference proof credit remains with the prior source.
2. Changed `OriginalPerforatedSource.lean` was compiled once, exit 0, zero diagnostics, 3.064 seconds. Final source SHA: `d68ddae83440d9ca22430829e0fe20e2108947c1a64df4f7b8ab89dffbffdb90`. Source bytes stayed unchanged during compilation.

Both exact argv arrays, cwd, LEAN_PATH, UTC timestamps, source hashes, exit statuses and log hashes are in `build/command.json`. The main log is `build/compile-recovery.log`; the reference log is `build/compile-reference-recovery.log`. Both genuinely contain zero bytes. The repository ignores `.log` files, so the manifest transports their identical bytes as `build/compile-output.txt` and `build/compile-reference-output.txt` (and the original author log as `build/author-compile-output.txt`). The receipt records the original capture path; no log contents were invented. No old library was rebuilt or recounted. The original author's namespace union was reused read-only.

Actual consumer LEAN_PATH:

```text
/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-022-perforated-source-transfer/recovery-objects:/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-022-perforated-source-transfer/objects:/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-022-perforated-source-transfer/overlay:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_whole_holes/objects:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/objects:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/overlay:/Users/zeng/Lean4D-worktrees/codex/research/git_codex/local_formal_regular_realization/evidence/accepted-objects
```

The new main and reference objects are in `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-022-perforated-source-transfer/recovery-objects`. The old author's objects and all external providers were preserved. Objects and overlays are local build products, excluded from the commit manifest.

## Host action and remaining work

`READY_FOR_COMMIT.json` lists the exact source and small evidence files. Base HEAD observed before recovery: `89de061d15a29c0306d0efa4b30b8ebf93ac76d1`, branch `agent/deepseek-4`; no staged changes were present. Codex did not commit, push, register a candidate, modify scheduler state, or restart DeepSeek. The prior lease was already released; the root must record this recovered candidate through its explicit administrative path, not replay the released claim token.

Next mathematical consumer: build the actual partial regular/local-homeomorphism family on this SAME complement with the required formal comparison, then use this source-transfer theorem. Source omission and source transfer alone do not supply it.
