Execute now in your exclusive scope, retaining the frozen target and existing guards. This is the one registered nonconflicting task; root performs host commit after your real handoff.

# DS-211-SOURCE-LOOP-REVERSAL

Exclusive writer: existing Engine slot deepseek-4, branch agent/deepseek-4. Write ONLY in `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-211-source-loop-reversal/`. Root registers and launches; this preparation does neither. No Git, other models, UI, foreign writes, dependency rebuild, account/provider changes or broad project audit.

## One exact raw theorem

`SourceReversalTarget.lean` is actually compiled/frozen, official Lean4.35, `build/SourceReversalTarget-001.json` exit0. In namespace `Poincare4D.ActualSourceLoopReversal`, prove ONLY:

```lean
theorem sourceReversalTarget_holds : sourceReversalTarget := by
  ...
```

The frozen definition is exactly

```lean
∀ c : C(Circle,Punctured),
  integerWinding (sourceReverseLoop c)= -integerWinding c
```

where `sourceReverseLoop c := c.comp ⟨fun u : Circle=>u⁻¹,continuous_inv⟩` uses the ORIGINAL imported integerWinding and Punctured. Thus target values are c(u inverse), NOT conjugate(c u). Do not replace source inversion by target conjugation, do not redefine integerWinding, and do not weaken to standard loops or based/normalized loops.

Author-writable files: `SourceReversalCore.lean`, `REPORT.md`, `HANDOFF.json` only. The three supplied Lean harness files (Target/Consumers/Audit), environment, build/finalize/pins/freeze/preparation and TASK are frozen. Put actual mathematical helpers in Core; no extra scratch Lean sources. No sorry/admit/new axioms/unsafe/partial/implementedBy or added success hypotheses.

## Short genuine argument-lift route

All main lift APIs were actually #checked in the successful Target log: `realArgument_independent`, `realArgument_phase`, `realArgument_endpoint`, `circleParameter`, `AddCircle.homeomorphCircle`, `AddCircle.coe_sub`, `AddCircle.coe_add`, `continuous_inv`, `ContinuousMap.comp`. Their precise signatures are in Target001.log. The directly pinned supplier `PuncturedWinding.lean` also contains the already-proved `circleParameter_coe (t:ℝ) : circleParameter (t:Turns)=Circle.exp(2*pi*t)`, `circleParameter_zero`, and the realArgument definitions. Read only these named source APIs; no whole project scan is needed.

1. Define a genuine continuous reverse time `rev : C(I,I)`, `rev(t)=1−t`, with actual I membership and rev0=1, rev1=0. Define `f(t)=realArgument c (rev t)`. Its continuity is direct composition.
2. Prove the ACTUAL source-circle identity `circleParameter (((1−(t:ℝ)):ℝ):Turns)=(circleParameter ((t:ℝ):Turns))⁻¹`. Reduce `(1−t):Turns` to `−(t:Turns)` using the actual period-one quotient (`turns_I1` is already proved in CircleLiftWinding). Then use the literal circleParameter_coe / Circle.exp / complex exp-neg identities for inversion. If a library name is unavailable, derive this one identity from the existing explicit formula; do not switch the task to target conjugation. `Complex.exp_neg` and ordinary ring algebra are enough at the complex-value level.
3. `realArgument_phase c (rev t)` and this source identity show f lifts the normalized phase of sourceReverseLoop c. Apply `realArgument_independent (sourceReverseLoop c) f` to compare the genuine chosen lift's endpoint difference. No desired lift/endpoint equation is a hypothesis.
4. The endpoint difference of f is `realArgument c 0−realArgument c 1`, i.e. the NEGATIVE original difference. Apply `realArgument_endpoint` on both loops, cancel the nonzero `2*pi`, and use injectivity of integer-to-real casts.

The independently existing `ActualFramingCoordinateNaturality.integerWinding_conjugateLoop` is a target-value operation and has already been proved; do NOT reprove it. Constant nonzero products/scaling and integerWinding loop multiplication already exist too. This packet's source reparametrization is genuinely distinct.

## Required actual verification

Reuse supplied objects, no rebuilding them. In order:

1. `python3 <scope>/build.py SourceReversalCore`
2. `python3 <scope>/build.py SourceReversalConsumers`
3. `python3 <scope>/build.py AuditSourceReversal`
4. Write honest REPORT.md and HANDOFF.json, then `python3 <scope>/finalize.py`.

The expanded consumer is literal c(u inverse); the gate checks both exact theorem types against the frozen target. Every owned declaration, including private/generated, must pass transitive std3 and axiom/unsafe/partial/implementedBy exclusions; audit adds no declaration. Finalize verifies frozen harness, named suppliers, exact source/object/log/snapshot/environment hashes and actual audit markers before READY. Only source/metadata are host committed; local objects are excluded. No final READY or success report may be fabricated before these commands succeed.

Each Lean attempt has 240 seconds, 5GiB sampled RSS and finite heartbeats. The Engine invocation is bounded by root (recommended 20min/40steps). Preserve every failed attempt; never retry an unchanged killed attempt. Entire host packet <=64 files. If that limit approaches, stop honestly and report the concrete remaining leaf; do not delete history. No provider/account/API fallback or expense changes.

## Actual downstream consumer and limits

The original `ActualWhitneyCircle.circleTime z=((Re z)+1)/2` and `BoundaryComparison` send the upper unit semicircle to the physical lower lens edge. Standard CCW source Circle consequently runs that lower edge right-to-left. The current relative Euler/gluing proof must account for its orientation reversal relative to the ordinary CCW rectangle/lens boundary. Root consumes THIS source reversal sign in that next genuine comparison.

This task does NOT itself prove sourceFrontier's geometric orientation, a global twist insertion, a new Whitney collar, same prescribed theta transport, relative Euler excision, zero Whitney framing, Casson standardness, DET or the original Poincare theorem. It does not assume any of them either.
