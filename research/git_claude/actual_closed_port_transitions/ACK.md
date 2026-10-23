# ACK — CL-ACTUAL-CLOSED-PORT-TRANSITIONS

Contract: integration `5b933549d`, `coord/lead/tasks/CL-ACTUAL-CLOSED-PORT-TRANSITIONS/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_closed_port_transitions/`.

Task:
- define, for every finite sign, `k` and `b`, the global affine change from local `closedRealization` coordinates to
  outside physical coordinates, `T(sign,k,b) = localChange(sign k, b) + (center (k,b), 0)`;
- prove it smooth, with a smooth inverse and an injective derivative;
- prove (1): every actual equality `localInclusion sign k q = outsideInclusion sign r` gives a `b` with
  `pair r = T(sign,k,b)(closedRealization q)`, on full closed ports and with no strict normal restriction;
- prove (2): the consumer laws on MY frozen 19-piece `physicalMap`/`outsideF` (`ad9765a2d`) at `t = 1/2`, and at
  `t = 0/1` (local `(0,w)` against outside `(1,w)`), for the whole closed normal disk.

This is closed-port compatibility only. It is NOT full Stage PS, generator-disk GP, K4, DET or the theorem.

Preserved:
- the PASS_WITH_SCOPE review `a66b204d9`/`b69bfbe2c` and its K1/K3 correction;
- the canonical interior affine atlas, signedCount and the K1 cap are not repeated;
- root's `actual_finite_concave_collar_ps` is not touched.

Order: ACK; inspect the original port, `localChange` and periodic-endpoint definitions (the Bool side convention is
checked against the original `rightParameter`/`localPorts` before freezing); freeze Target/Raw; prove in an
auto-archiving probe; official build; std3 gate with `@exactRaw`; pins; proof commit; separate handoff.
No new agents or models, no push, no full-repository rescan.
