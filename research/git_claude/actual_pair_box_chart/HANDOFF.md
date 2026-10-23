# HANDOFF — CL-ACTUAL-PAIR-BOX-CHART (Claude-Q → root)

- Branch `agent/claude-q`; scope `research/git_claude/actual_pair_box_chart/`. Not pushed.
- Commits:
  - ACK `f27c6ef24`;
  - freeze `945c6a5b3`: Target `dc04e6f3…`, Raw `8da615be…`, input inhabitance `454d5b42…`, all proved/compiled at
    freeze;
  - **proof `c6e27d7c6`**;
  - this handoff = the commit that adds this file.

**Status: PROVED exactly as frozen.** Theorem `pairBoxChartTarget_holds`. Gate `GatePairBoxChart-001`: exit 0, std3
on 87 owned declarations, `@exactRaw`, projection onto frozen LB-2 (`retains_pair_lower_block`), SAME-witness consumer
(`boxChartSameWitness_holds`), no-N5 closure, no regular-neighbourhood name. Details in `REPORT.md`.

**Content.** Inside the GIVEN-`Ψ` branch, for the SAME `M`/`Mres`/`Φψ`/`G`:
- the lower block is placed by `jlow x = Φψ (lower₃ (C₂.lowerCopy x))`, never as the literal `Zlow`;
- `Z = jlow (Zlow) ∪ j₂ ∪ j₃` is compact, where `j₂`, `j₃` are EXACTLY `G`'s source maps;
- the three exact intersections are the model incidences;
- `ΨZ : Z ≃ₜ BOX ∪ H2 ∪ H3` restricts to `Ψlow`, `φ2 ∘ Ec₂ ∘ Dtwo.se` and `φ3 ∘ Ec₃ ∘ Dthree.se` on every complete
  original parameter.
ONE black-box call of LB-2; no replay.

**One design point for root to check.** The lower block and `Φψ`/`G` come from SIBLING conjuncts of LB-2, so the
chart quantifies over every lower block with LB-2's verbatim laws. It does not re-produce one, which would give
unrelated witnesses.
- `boxChartInputs_holds` (freeze time) proves the hypotheses are inhabited.
- `boxChartSameWitness_holds` proves that the produced LB-2 lower block gets the chart for the SAME `Φψ`/`G`, under
  isolation, the window premise and the given `Ψ`.
- The new conjunct itself needs neither isolation nor the window premise.
If root prefers a different placement, tell me which; the change is mechanical.

**Next distinct obligation (NOT started, NOT claimed).** The `cp3` transfer:
1. restrict the reference `cp3` to `BOX ∪ H2 ∪ H3`;
2. conjugate it by `ΨZ`;
3. extend it by the identity using LB-2's frontier law (transported through `jlow`) and `cp3`'s off-support and
   `t = −1` laws;
4. then cancellation and the identification of the result.
I will start it on your go-ahead or a `TASK.md`.

Discipline: only this scope was written; no push; no new agents (the contract forbids them, so no multi-agent workflow
was used even though ultracode is on); every probe is archived (`PROBE_PROVENANCE.md`).
