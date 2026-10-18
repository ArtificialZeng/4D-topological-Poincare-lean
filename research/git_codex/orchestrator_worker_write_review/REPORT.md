# Automatic proof-worker Git write review and repair

Final bounded result: implementation plus local, zero-model smoke PASS. No LLM
was started; no user/system configuration, permissions, original mathematics,
Claude worktree, integration ref or public remote was modified by this task.
Only the allocated workers.py/tests and this evidence directory were edited.
The explicitly authorized detached smoke trees remain available; nothing was
removed. The final smoke commit changes exactly `permission-smoke.txt`.

## Findings and implemented scope

Inspected actual integration `tools/proof_orchestrator/workers.py` (original
SHA91916626520627525c8590f9a439ad2fbd105dc9968795e41e2e4ce8ccdcab2a),
local `codex exec --help`, `codex sandbox --help`, CLI0.163.0 and Claude2.1.302.
Both automatic worktrees point into the original repository's common `.git`.
Their actual branches are `auto/codex` and `auto/claude`.

The old Codex proof invocation used workspace-write/never. Its actual linked
Git metadata is protected/read-only; normal `git add` therefore failed before
any commit. This agrees with the official [protected-path specification](https://learn.chatgpt.com/docs/agent-approvals-security#protected-paths-in-writable-roots).
Simply treating the source worktree as writable did not authorize its external
index and shared objects. No full-access/bypass workaround was introduced.

Proof mode now requires trusted `git_common_dir` plus the existing exact
agent `branch`. It resolves and validates worktree/.git, commondir, the reverse
worktree backlink and the actual branch HEAD, rejecting mismatches and metadata
symlinks escaping the trusted common directory. It generates only invocation
`-c` overrides for a named profile extending `:workspace`. As required by the
[permission-profile rules](https://learn.chatgpt.com/docs/permissions), proof
mode no longer also passes --sandbox. Review/diagnostic retain --sandbox
read-only and receive no Git write profile.

The common directory remains read-only, except objects and the exact own branch
ref/reflog plus their lock files. Only own worktree index, HEAD, COMMIT_EDITMSG,
logs/HEAD and their lock files are writable. The .git pointer, commondir,
backlink, common config/hooks, all other refs, and other worktree metadata stay
read-only. The workspace and normal temporary-directory policy otherwise
inherits :workspace; command networking is explicitly disabled. No writable
ancestor of the repository/worktrees is granted. One inline TOML filesystem
table is used: splitting an absolute dotted path across separate -c keys did
not parse correctly on this CLI.

Claude's old `Bash(git commit *)` does not cover the required attributed form
with -c options before commit. Added only this fixed prefix, with its wildcard
strictly after the subcommand:

`Bash(git -c user.name=Claude-proof-engineer -c user.email=claude@local.invalid commit *)`

It supplies machine attribution without global identity changes or a dangerous
`Bash(git *)` grant. Review mode rejects this custom write rule too. The actual
matching/dontAsk behavior follows [Claude's permission documentation](https://code.claude.com/docs/en/permissions#wildcard-patterns).
This remains a CLI allowlist, not an OS sandbox; it does not make arbitrary
interpreter or editable build-driver execution a filesystem security boundary.
No Claude model call was made to test its policy dynamically.

## Actual tests

`python3 -m unittest tests.test_workers`: 16 tests PASS, including wrong repo,
branch, backlink, detached smoke, escaping symlink, readonly-mode and fixed
attribution cases. Full output is `unit-tests.log`.

Final detached smoke tree: `/Users/zeng/Lean4D-worktrees/orchestrator-permission-smoke-20261018T040936`.
Commit: `84fe433704703347c37463bc6f70377aed492b65`. The index was populated with the original HEAD using read-tree
without checking out/replacing old files; the commit retained every original
indexed mathematical source. Recorded diff-tree contains only the new smoke
file. `smoke-results.json` records every argv/output/exit:

- Built-in :workspace actually denied index.lock creation (exit128).
- Custom invocation profile actually permitted git add and commit (both0).
- Write creation in integration was denied and its sentinel does not exist.
- Opening common config or integration branch ref for writing was denied.
- No network/model call or sandbox/approval bypass flag was used.

This tests detached HEAD updates. Configured production branch grants are
unit-checked precisely, but this task did not write any existing auto branch
or pretend to have run a live automatic proof worker. Root must add the trusted
common Git path to scheduler config; missing it fails closed. New grants should
not be broadened if a future Git backend needs another path: diagnose it first.
The two unsuccessful setup/CLI-table attempts remain separately preserved as
smoke-results-attempt1/2.json. Their failure is not counted as the final denial
test; the final actual sandbox results above are distinct.

## Final files and evidence

- workers.py SHA `8b7123c7dbe5397dda0434c3b65940ae7b343d9e655361ba6cb5d5db63dbca17`
- tests/test_workers.py SHA `cbd0895f51049934d051966d2944ba4c3b4393c327defe7e1333ec20626cc9af`
- smoke-results.json SHA `30b34d419250f07d52d2858605ebefbc095befe710e76e5a35ae3648a48dba5a`

No Git commit of the implementation was made. Root retains integration and
acceptance authority. The implementation is ready for independent review.
