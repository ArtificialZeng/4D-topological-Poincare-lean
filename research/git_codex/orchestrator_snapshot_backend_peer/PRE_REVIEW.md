# Preliminary independent review — not a final acceptance

Scope: trusted opt-in Git-blob snapshot validation and separate-index assembly, read-only author inputs. The reviewer did not author this backend. All writes and future temporary tests are confined to this peer directory; no shared state, production worktree, config, refs, cache or author source is modified.

The initial read covers the complete current validation/core diff, the existing whole-source/native audit and receipt path, the 19 new tests, and the design. Final source/test hashes and author evidence are pending. No final PASS is issued.

Current disposition: no demonstrated blocker. The default worktree/v1 path is retained. V2 binds every declared source and tracked environment to its exact candidate Git blob and physical snapshot, rechecks after the native audit, retains whole-source logs and all native owned/private/generated output, and requires the primary target loader. Assembly uses a private index and must still receive a distinct assembled-union kernel receipt. Review identity and dependency acceptance are unchanged.

Independent checks planned after freeze: immutable manifest rewriting even with a fresh blob; actual in-process source drift; snapshot size/count and common-store contention; separate-index preservation under conflicts and HEAD/index race; opposite-owner review; default/v1 compatibility; actual official 4.35 source/native fixture. No mathematical theorem is accepted by these software fixtures.

Boundaries to retain: no OS sandbox or disk quota; byte budgets are checked process boundaries, not in-process hard limits. Absolute inherited caches remain accepted prerequisites and are not recursively rebuilt or fully hash-locked by this gate. No external auth/model calls, live task registration or deployment are included.
