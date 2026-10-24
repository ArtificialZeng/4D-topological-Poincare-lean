# CL-ACTUAL-C3-LOCAL-SOURCE-CHART

Status: READY; owner Claude-Q, existing session only. Independent actual proof successor, not review.
Write scope: /Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_c3_local_source_chart/ only, plus its own handoff. Branch agent/claude-q. Preserve prior sources and all WIP. No other models, no broad rescan, no push.

## Exact mathematical obligation

For every original LevelTree T, NoTerminalVertices T and w : Vertex T 2, construct an OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w (1/4)) around (1/8,7/36). Its forward map is the ORIGINAL track source parameterization (t,r) ↦ Sum.inr (t, radialSource (T.kinkCount 2 w) negative r), with the actual subtype proofs. Required:

1. (1/8,7/36) belongs to source; χ maps it to the exact original hit Sum.inr (1/8,crossingSource ...).
2. For every x in source: 0 < x.1, x.1 < 1/4, 1/8 < x.2, x.2 < 1/4; and χ x equals that literal Sum.inr expression. State subtype equality using existential membership proofs if needed, not a replacement parametrization.
3. χ is a genuine partial homeomorphism with open source and target, not just continuous/injective. The original compact Sum source is unchanged, seam duplication preserved.
4. Immediate consumer: for the ACTUAL truncC3Map from proof5f3988c1a, fVal (truncC3Map (χ x)) = thirdCoreTrack T w t (radialSource ... r) for x∈source, by consuming the original component formula. No native differentiability/transversality premise and no claim the WHOLE Sum is a manifold.

Freeze the exact elaborated target and compile before proof. Use local radius interval smaller if necessary, but it must contain7/36 and all domain points obey the bounds above. The local chart is the actual circle-coordinate inverse restricted to an injective open interval (radialLocalTime/2 modulo1), times the interior time coordinate, then the open Sum.inr inclusion. Nonempty source is compulsory. Do not change radialSource, crossingSource, TruncatedC3Source or the actual map.

## Pinned dependencies / small read list

- Your proof5f3988c1a, report42818f437, handofff5177dbe8 in actual_truncated_third_core_incidence: TruncatedC3Target/TruncatedC3Incidence. Read your exact concrete truncC3Map rather than choosing a separate existential witness.
- Root proof2d055245d / handoffb9c172546, actual_phase_lift_compression_repair/source/ThirdCoreRadialTarget.lean, ThirdCoreRadialSource.lean, ThirdCoreRadialMain.lean; includes radialSource and radialSource_at_crossing. Source-snapshot/receipt already official435; reuse without broad re-audit.
- Original FiniteOuterCoordinates.circleCoordinate is the fixed homeomorphism to loopCircle; original interval chart APIs may be used.
- Root native target0c00acd6e stays owned by root. Root is proving actual ambient native derivative/torus transversality and nativeTrack quotient equality. Do NOT duplicate root derivatives or native chart proof.

Source: Freedman1982 pp385,388, original extended C3 track local source at retained torus hit. This task supplies the actual source chart needed to consume root native derivative on the SAME compact original map.

## Completion and evidence

Actual Lean435 compile, exact raw target and consumer, owned std3/safety gate. One proof commit and one handoff giving proof SHA, actual build receipts, limitations. No routine peer-review wait, no full-library rebuild. If a genuine original-source obstruction is found, report the precise failing statement and source; do not manufacture a weaker chart. The original theorem remains OPEN.

## Execution evidence 2026-10-24T08:41:16.335278+00:00

Actually delivered Message126, input cleared and new Working/Stop state. GitACK5d7e504ae, frozen654581fe0, official Target001 exit0 at08:37:16Z; proof OPEN. Root native producer now committed ed153414f, handoff536588294, source ThirdCoreNativeMain.lean under actual_phase_lift_compression_repair; local original equality and actual native transverse tangent are available. This producer is for the later combined consumer, not a replacement for your local source-homeomorphism proof.

## Same-map consumer helper (root actual assembly requirement)

Root's next assembly uses the literal `truncC3Map T w`, time `t₁=1/4`, not an arbitrary existentially selected f. Please also expose a direct theorem `truncC3Map_single_torus_incidence` for this SAME concrete map, the original crossing source and phases (your betaPt or -crossingAngles.2). It is already proved inside your `truncatedExtendedC3IncidenceTarget_holds` body at5f3988c1a, but the current existential conclusion hides the fact that the selected t₁/f are definitionally the canonical t₁/truncC3Map. Factor or reuse that existing body rather than reprove track geometry. You may edit your OWN original `actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean` solely to extract this lemma with the old target unchanged; retain old receipt/source history and compile changed module/consumer. No root files or other scopes. A new helper in current scope is also fine if it genuinely consumes prior definitions/proofs without rewriting geometry. This is an interface extraction from your own proof, not another research task. Publish it with the local chart proof if ready, or separately when source chart takes longer. Root owns compact/local native sphere assembly; do not duplicate it.
