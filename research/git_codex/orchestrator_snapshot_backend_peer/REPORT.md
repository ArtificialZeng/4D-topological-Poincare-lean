# Snapshot backend: independent review PASS

**Revision2 passes this scoped internal software review. No deployment or mathematical task acceptance is included.** The reviewer did not author the new backend patch; earlier unchanged audit-alias and worker-reuse code in the same files was authored by the reviewer and retains its own independent evidence. This is not a Claude opposite-owner mathematical review.

The exact production hashes are:

- validation.py: `fb5067ae2e51ac1b606bbaa8699fbd474aea9936dc27e7c74ce1c42a1eb2740f`
- core.py: `21874e12f29c472d589b2d2b91c8a8c492687fdfdca2b3494208fcf67d25212f`
- new test_snapshot_backend.py: `11cfcfaeb1e976cd62d58b53b05946246b97e5d63519ebd84fe73e8d08e96b9b`

Complete source/diff/design review found no remaining blocker. Exact immutable candidate blobs and tracked environments are materialized into a fresh physical snapshot, with Git mode/blob/size/hash inventory and a separately immutable manifest. Every source still compiles; complete native owned/private/generated axiom/safety auditing, fresh target loader checks, raw evidence binding and duplicate audit checks remain. V1/worktree is still the default. Snapshot selection is trusted opt-in with explicit common-store count/byte/free-space budgets and one nonblocking lease. No old worktree cap is raised and no evidence is deleted.

Separate-index assembly performs cached patch operations against a new index, without checkout or real-index/ref writes. It retains conflicts and rejects changed integration HEAD/index. It still requires a distinct assembled-union kernel gate, opposite-owner semantic review, dependency acceptance and the old final fast-forward guards. Independent AST comparison confirmed Engine, `_accepted`, readiness/dispatch and the native audit reader/parser, source planner, environment allowlist and validate_candidate are unchanged; the small core change only recognizes the explicit v2 receipt binding. See SEMANTIC_REVIEW.md and evidence/independent-ast-boundary.json.

**Actual independent tests: 87 PASS, zero skips:** original validation36, snapshot20, reviewer adversarial9, core/scheduler22. Official Lean4.35 actually compiled/audited the snapshot fixture (one owned theorem) and the old three-source/two-zero-owned-reader fixture. These temporary software fixtures were cleaned by unittest; they are not durable mathematical acceptance receipts. Full author suite170 PASS and all26 frozen author artifacts plus three live source hashes were independently hash/log checked; the reviewer did not repeat all170 tests. Input hashes before/after the final independent tests are unchanged.

A real bug was found before acceptance: clean git status could refresh actual index bytes before its original fingerprint was captured. The original version returned PASS despite this metadata change. Author self-review identified the issue and independent Git2.39.5 reproduction confirmed it. Revision2 captures identity first and uses `--no-optional-locks` only in v2. The actual mtime regression now passes. Old passing tests, exact old bytes, raw before/after index and the resolved finding are preserved; see INDEX_REFRESH_FINDING.md and attempts/01-pre-index-refresh-fix/. No mathematical contents or HEAD were lost by that old reproduction.

Other independent negatives cover source changes after compilation and during native audit, a rewritten manifest with a newly created Git blob, owner-review misuse, genuine concurrent HEAD/index changes (rejected without reverting the external change), common-budget contention, and process output exceeding the byte budget (retained FAIL that blocks later allocation).

Limits remain explicit: byte accounting is at process boundaries, not an OS quota or sandbox. Absolute historical caches remain inherited; this is not an L3 rebuild or full cache recertification. Retained candidate, manifest object and evidence must stay available. The reviewer changed no author/production file, live state/config/ref, worktree or cache and called no model. Root must separately accept/deploy and run any meaningful actual candidate plus its assembled-union gate.
