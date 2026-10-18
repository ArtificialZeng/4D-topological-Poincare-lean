# Confirmed preservation blocker in first frozen revision

The first author-frozen source is not safe to deploy. On the installed Git
2.39.5 (Apple Git-154), an `assume-unchanged` tracked file can lose actual local
edits during the new divergent-history reuse merge, even when Git reports a
failed merge and the worker HEAD, integration HEAD, and index tree remain
unchanged. This is a physical file preservation defect, not a mathematical gate.

The actual probes locked core.py SHA256
`11683ebc27b4c5013b419c2ec3ce08642102b35a7ef18f154e2f01162125659f`
and test_worker_reuse.py SHA256
`c01d1de75ac25a1d2bc3099920f3e01b30427e7ccd19f77c5961879d093fe525`
before and after each complete probe. All Git, state, and receipt changes were
inside disposable fixture repositories under this review directory. The sealed
acceptances were synthetic software fixtures, not real Lean acceptance records.

## Actual observations

| Route | Index flag | Incoming operation | Native merge | Physical hidden WIP |
| --- | --- | --- | --- | --- |
| Divergent reuse | assume-unchanged | replace | Return code 2 | Lost: restored to old HEAD blob |
| Divergent reuse | assume-unchanged | delete | Return code 2 | Lost: restored to old HEAD blob |
| Divergent reuse | skip-worktree | replace | Return code 2 | Preserved |
| Divergent reuse | skip-worktree | delete | Return code 2 | Preserved |
| Existing fast-forward | assume-unchanged | replace | Refused | Preserved |
| Existing fast-forward | assume-unchanged | delete | Refused | Preserved |
| Existing fast-forward | skip-worktree | replace | Refused | Preserved |
| Existing fast-forward | skip-worktree | delete | Refused | Preserved |

Every case began with empty `git status --porcelain` and actual physical bytes
different from HEAD. For the two losses, Git's error said local changes would be
overwritten, but its failed merge had already restored the original tracked
file. Thus checking the error, HEAD, or index afterward is insufficient. The
fast-forward probes did not reproduce physical data loss on this Git version;
the findings must not be generalized beyond those observations.

## Source mechanism and required repair

In the first frozen core.py lines 496–507, the head-to-preview write scan skips
deletions when the preview tree has no entry and permits any existing tracked
regular leaf based on clean Git status. Both assumptions miss index-flag-hidden
physical edits. A conservative pre-mutation guard must compare every changed
tracked leaf, including deletions, with its actual HEAD blob using raw bytes
without clean filters, check its physical type and executable mode, and reject
unsafe parent paths. Apply that guard to the existing fast-forward path as well
so preservation does not depend on a particular Git strategy's behavior.

The parent and author were notified immediately. The author is preparing a
separate revision and retaining the original frozen evidence. The original
freeze remains evidence of the rejected version; it is not an accepted peer
result. Independent final suites will run only after the revised source freezes.

The original two bodies were copied byte-for-byte under
`evidence/pre-fix-body-snapshots/` while their hashes still matched the locked
version. A later check of all 18 entries in the original author manifest found
the 16 old supporting artifacts unchanged and the two live source/test paths
already changed by the explicitly authorized repair. That later manifest check
therefore correctly records `all_match: false`; it is not a renewed validation
of the old live paths. The original source snapshots, probe before/after hashes,
and original manifest are retained separately.

## Reproducible records

- `probe_hidden_index_wip.py` and
  `evidence/hidden-index-wip-probe/observations.json` contain the four actual
  divergent-reuse outcomes, command arguments, stderr, before/after HEAD/index
  identities, and physical file hashes. Each case retains the actual raw file
  content before and after.
- `probe_fast_forward_wip.py` and
  `evidence/fast-forward-hidden-wip-probe/observations.json` contain the four
  actual fast-forward outcomes and preserved raw files.
- No actual project branch, worker worktree, orchestrator state, service,
  account, model, mathematical source, or acceptance receipt was modified.
