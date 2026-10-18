# DS-012 ambient radialization — how to rebuild and audit

The module `AmbientRadial.lean` is compiled against the task environment
`coord/handoffs/DS-012-environment.json`, which references **compiled objects** that are produced
from frozen sources.  To reproduce from scratch:

1. **The frozen sources.**  `deps/` holds verbatim copies:
   * `LocallyFinitePasting.lean` — CL-001, merged (not needed by the final proof route; kept for
     reference);
   * `SegmentAvoidance.lean`, `CountableRadialSelection.lean` — source commit
     `c6951702efbdedeb4e8598ec1e7dce2dbfa99618`, peer FINAL
     `bdcaa870ad1050ae7427ecbf01aa2510de13141a311f64e19b190d46e8344e04`;
   * `BoundedFinitePointMove.lean` — root acceptance
     `782f2cbce089a82715df333a575efdbb23385bd2`; the compiled peer objects live at
     `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/bounded_finite_point_move_peer/evidence/objects`;
   * `DS003CorridorsReview` — independently rebuilt receipt `DS-001-DS003-REVIEW/20261018T121304Z`
     (objects under `.lake/collaboration/DS-001-DS003-REVIEW/20261018T121304Z/objects`).

2. **Compile the local dependencies** into a task objects directory (the environment JSON already
   points at `.lake/collaboration/DS-012-deps/objects`):

   ```
   LEAN_PATH=<objects>:$BANK_DG $LEAN --root=deps -DautoImplicit=false SegmentAvoidance.lean -o <objects>/SegmentAvoidance.olean
   LEAN_PATH=<objects>:$BANK_DG $LEAN --root=deps -DautoImplicit=false CountableRadialSelection.lean -o <objects>/CountableRadialSelection.olean
   ```

   where `$BANK_DG` is the LEAN_PATH of `coord/handoffs/DS-001-normal-tube-environment.json`
   (pinned Mathlib + the DifferentialGeometry objects), plus
   `codex/research/git_codex/deepseek_ds006_peer/gate_01/evidence/objects` for
   `SmallPerturbation.olean` (which `BoundedFinitePointMove` needs).

3. **Audit the deliverable**:

   ```
   python3 tools/lean_check.py --task DS-012 --environment coord/handoffs/DS-012-environment.json \
     research/git_deepseek/DS-012-ambient-radialization/AmbientRadial.lean
   ```

   Expected: `AUTHOR_KERNEL_PASS_PENDING_PEER`, 97 owned declarations, only
   `propext, Classical.choice, Quot.sound`.

The submission entry is `coord/orchestrator/inbox/DS-012.json`; see `coord/handoffs/DS-012-HANDOFF.md`
(including the note that the automated intake scans only the `agent/codex` and `agent/claude` refs,
so the entry needs integration-side relay).
