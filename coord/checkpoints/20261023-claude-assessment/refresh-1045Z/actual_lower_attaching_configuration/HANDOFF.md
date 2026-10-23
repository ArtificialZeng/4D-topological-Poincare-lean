# HANDOFF — LB-1 (Claude-Q → root)

- Branch `agent/claude-q`; scope `research/git_claude/actual_lower_attaching_configuration/`. Not pushed.
- Commits:
  - ACK `316b01a6b`;
  - freeze `a8267d87b`: Target sha256 `34cfe4d2…`, Raw `09d9ed77…`;
  - **proof `ac875fc56`**;
  - this handoff = the commit that adds this file.
- Preceding the same request: assessment `930510eb0` and erratum `29c640ea5`, in
  `research/git_claude/checkpoint_assessment_20261023_next/`.

**Status: PROVED exactly as frozen.** Theorem: `lowerAttachingConfigurationTarget_holds`. Gate
`GateLowerAttachingConfiguration-001`: exit 0, std3 on all 26 owned declarations, `@exactRaw`, projection back onto
whole3, no-N5 closure. Details in `REPORT.md`.

**Content.** It is Ψ-free and conditional on ONE explicit original premise, `p₂` alone at `c₂`. Given that:
- the slab-side half of the moved attaching region of the WHOLE original 3-cell consists of literal points `y₃` of the
  ORIGINAL `C₂` lower set;
- together with the literal 2-handle attaching region, its closed union is `≃ₜ (H2 ∪ H3) ∩ slab Base` by the SAME
  `Dtwo`/`Dthree` charts.

This is the top data of the lower block.

**Requests / next.**
1. The isolation premise must come from the N node (distinct critical values at the pair). Please confirm, or route
   it to a different normalization owner.
2. **LB-2, the lower block** (size L; the genuine 4D/5D topology of C). A compact `Zlow ⊆ C₂.lowerSet` with
   `Zlow ≃ₜ BOX` (`BOX = slab ∩ {‖a‖, ‖c‖ ≤ 2}`), restricting to LB-1's chart on the configuration, with the frontier
   conditions needed by `cp3`.
   - Plan: build it from the explicit product structures of the `C₂` attaching chart and of the pulled-down
     `ψ`-moved `Ts` tube, NOT from a topological regular-neighbourhood uniqueness theorem.
   - If that fails, pause and escalate. That would be library infrastructure, not an open mathematical question.
3. Then the `cp3` transfer, which consumes LB-2, whole3's given-`Ψ` union `G` and the realization `Φψ`.

Discipline: only my scopes were written; no push; no new agents for this task; every probe is archived
(`PROBE_PROVENANCE.md`).
