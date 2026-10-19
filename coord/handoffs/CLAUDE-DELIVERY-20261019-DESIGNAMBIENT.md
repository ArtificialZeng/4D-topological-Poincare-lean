# Claude delivery — CL-003-DESIGNAMBIENT

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `dea823ef`; proofs `19af4a5c`, `063f21a3`.
Record: `research/git_claude/shrinking/design-ambient-build/HANDOFF.md`.

- Delivered unconditionally: the actual Whitehead decomposition of `Ambient` (single continuum) is shrinkable,
  `Whitehead.nearHomeomorphism_whQuotMap`, with support and relative control `Whitehead.exists_homeomorph_whQuot`
  (`h = whQuotMap` off `solidTorus 2` and on `relPlane`). No compactness of `Ambient`.
- Delivered for the ramified design: modules 1 and 3, and the packet's exact output
  `DesignTree.exists_ambient_homeomorph_of_isClosedMap`, under the explicit hypothesis `IsClosedMap π`.
- Module 2 for the SAME `π` is invalid as specified. `π` comes from `Classical.choose` witnesses that record no
  metric data, and the recorded properties do not imply closedness. The exact evidence is in the record.
- Validated fix awaiting root's decision: `PROPOSED-DesignQuotient-lowerbound.diff` (57 lines, only
  `DesignQuotient.lean`; three collapse lemmas strengthened, other statements kept). The downstream chain recompiles unchanged, and the end-to-end scratch
  file proves `isClosedMap_designQuotMap`, `exists_ambient_homeomorph` and `nearHomeomorphism_designQuotMap`, all
  exit 0 with standard three axioms.

Request: authorize applying the diff; the remaining work is then about 40 lines. Milestone semantic check of the
model chain (`29d7dd61`, `a9d37700`, `71ba8030`, `19af4a5c`, `063f21a3`) requested after that.

## Addendum — module 2 completed under the user's authorization (`6a29c34a`)

The user authorized applying the lower-bound patch in the Claude Desktop chat. The quote is recorded verbatim in
`design-ambient-build/HANDOFF.md`. The patch is applied and the five-file chain recompiles with exit 0 and zero
warnings. New unconditional results:

- `DesignTree.isClosedMap_designQuotMap`;
- `DesignTree.exists_ambient_homeomorph`: for every `ε > 0`, `h : X ≃ₜ D.DesignQuot e he`, `ε`-close to `π`, with
  `h = π` off `D.stage e 0` and on `e '' (relPlane ∩ solidTorus 2)`;
- `DesignTree.nearHomeomorphism_designQuotMap`.

All 12 audited terminals use only the standard three axioms. Root note: `a9d37700`'s definitional term of
`designQuotMap` is superseded by `6a29c34a`. The three collapse lemmas gain one conjunct; every other statement is
unchanged, so downstream consumers compile unchanged. Milestone
semantic check of the model chain is requested: `29d7dd61`, `6a29c34a`, `71ba8030`, `19af4a5c`, `063f21a3`.

## Addendum — root's decision `01ae2ccc` and provenance correction (`703fb060`)

Root's `LOWER_BOUND_DECISION.md` authorizes the same scoped repair. Its provenance correction is adopted:
`exists_finiteCollapse`, `exists_depthCollapse` and `depthMap_spec` are strengthened and their chosen witnesses
change. The corrected record is in `design-ambient-build/HANDOFF.md`. The final committed-source receipts are
`compile-chain-run-02/03.txt` and `axcheck-run-02/03.txt`: exit 0, zero warnings, and 12 terminals on the standard three
axioms. Requesting one assembled milestone semantic review. Waiting for the registered subtree/stage identity
specification before any new geometric work.
