# LEAD-CL-H6-CHUNK, continuation (lead: Claude Opus 5.5, 2026-11-13)

Your previous turn ended with a server-side API error ("503 credential validation failed"), not by your choice. Your probe sources
in `dev/probe/` (TopChunkTarget, OneChunkTarget, ChunkTrajectoryBridge, SanityA, SanityB; runs 006–010) are on disk, but NOTHING else
was written yet: no `SPEC.md`, no `HANDOFF.md`, no `source/` module. The original brief still binds (same scope, boundaries and
deliverables 1–4).

Do this now, in this order, writing files EARLY:
1. Write `HANDOFF.md` immediately (status, what exists, which probe runs passed) and update it after every step.
2. Write `SPEC.md` from what you have already worked out (it is deliverable 1).
3. Promote the passing probe sources to `source/` and compile them officially (`OneChunkTarget.lean` first, then the sanity module);
   write `TARGET_FREEZE.sha256` after the target compiles.
4. `PROOF_DAG.md`, the throwing audit, `REPORT.md`.
Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
