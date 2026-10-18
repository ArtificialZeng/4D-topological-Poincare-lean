# Opt-in snapshot backend: author software result

**Final revision 2: tests PASS; independent acceptance/deployment remains with
root. No live configuration was changed and no mathematical milestone is
claimed.**

The default worktree/v1 gate is retained. Trusted configuration may explicitly
select `git_blob_snapshot`, with required count and aggregate-byte budgets in
the common Git control store. This provides new bounded evidence capacity
without deleting, resetting, reusing, or relabeling any retained worktree or
receipt. Child runtime directories cannot reset the new shared budget.

The v2 input snapshot consists of exact committed regular task sources and
tracked environment files, with path/mode/blob/SHA256/size inventory. The
manifest is also anchored to an immutable Git blob. Current trusted local
configuration must match its candidate blob. Missing relative dependencies fail
closed. Every source still compiles, including every audit alias; complete
native all-owned/private/generated axiom and safety checks use fresh target
objects. Raw logs, readers, sources, environment, manifest, native outputs and
objects are receipt artifacts, checked again during candidate validation.
Absolute dependency caches remain inherited prerequisites; no L3 rebuild or
whole historical-cache recertification is claimed.

The opt-in assembly path applies the complete patch through a private Git
index and creates an unreferenced assembled commit. It performs no checkout or
ref update. Conflicts retain the patch and private index. Physical integration
index bytes/mode, HEAD and symbolic branch are checked across the probe. It
still requires a distinct assembled-union gate and all existing coordinator
review, acceptance and fast-forward guards. Core changed only `_kernel_binding`
to recognize the explicit v2 receipt markers. Manual L1 receipts and reviewer
identity requirements are not migrated or relaxed.

## Actual verification

- `full-final-suite.log`: **170 tests PASS**, 204.508 seconds, no skips; includes
  all 36 original validation tests, workers, recovery, intake and hardening.
- `core-final-suite.log`: **22 tests PASS**, no skips.
- `focused-final.log`: **20 new tests PASS**, 59.379 seconds, no skips. This is a
  subset of the full suite, not 20 additional distinct full-suite tests.
- Pinned official Lean **4.35.0**, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, actually compiled the v2 snapshot
  fixture and ran complete native auditing (one owned theorem). Existing v1
  actual three-source/two-zero-owned-reader fixtures also passed. These are
  temporary software test repositories, cleaned by unittest, not durable proof
  acceptance receipts.
- Adversarial cases cover forged SHA/manifest/hash/path, source omission,
  bytes/mode changes, leaf/parent symlinks, missing tracked environments,
  relative dependency fallback, target-object fallback, raw-log/object/command/
  loader mismatch, audit aliases, failed compilation/audit, shared count/byte/
  free-space/lease budgets, conflicts, failed assembly, inherited index
  poisoning, dirty integration, candidate/union receipt separation, and exact
  physical index preservation.
- `STRUCTURAL_COMPATIBILITY.json` confirms all previous top-level validation
  definitions except the four intended gate/receipt/Git/probe functions have
  identical AST, and all core definitions except `_kernel_binding` have
  identical AST. The original `tests/test_validation.py` is byte unchanged.
  Python 3.9 syntax checks pass.

## Retained failure history and limits

The first focused run accidentally rediscovered the 36 imported fixture tests
and failed one new loop after a previous deliberate symlink corruption
correctly blocked another allocation. That test now restores its fixture
between cases; the fail-closed scanner was retained. The first 169-test full
suite passed but belongs to the superseded pre-index-fix implementation.

A real Git 2.39.5 probe proved that ordinary `git status` can refresh a clean
index's stat bytes. Revision 2 captures the fingerprint before status and uses
`--no-optional-locks` only for v2. The exact old source/test/freeze and failed
physical-index probe remain in `before-index-fix/` and
`index-status-probe.log`. Final tests reproduce the same-metadata case and
prove index bytes stay unchanged.

Byte accounting is checked before/after processes and before PASS. A process
that exceeds the budget fails and its output is preserved, preventing further
allocation; this is not an OS filesystem quota or arbitrary-code sandbox.
Retained evidence and its manifest Git object/candidate commits must not be
externally pruned; later artifact validation fails if that anchor is missing.
Old acceptance histories, queued candidates and live resource settings were
not modified. Root must review and activate the trusted backend separately.
