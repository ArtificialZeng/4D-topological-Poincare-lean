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
  `DesignQuotient.lean`, all statements kept). The downstream chain recompiles unchanged, and the end-to-end scratch
  file proves `isClosedMap_designQuotMap`, `exists_ambient_homeomorph` and `nearHomeomorphism_designQuotMap`, all
  exit 0 with standard three axioms.

Request: authorize applying the diff; the remaining work is then about 40 lines. Milestone semantic check of the
model chain (`29d7dd61`, `a9d37700`, `71ba8030`, `19af4a5c`, `063f21a3`) requested after that.
