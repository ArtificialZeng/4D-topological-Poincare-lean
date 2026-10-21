# Native equal-index single-pair semantic review

**PASS for the bounded CP0–CP2 single-pair milestone.** No concrete signature or proof-meaning defect was found. This does not accept the finite all-pairs stage or the original full problem.

- Reviewed submission: `b37b1d9cbae13e3b696431ba19cd7dee3c5c8e06`.
- Handoff: `9f84ae8164fff88f080e01d2cb7491120991a3ea`.
- Both full identifiers were resolved with `git rev-parse`; no other Git operation was performed.
- Fixed producer: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap/ActualNativeGeneralPosition.lean`.
- Method: read the three new sources, receipt, full gate source and relevant gate records, all three negative controls and their logs, and the fixed producer. Independently compared the complete CP1 theorem text with the producer. No compilation, hash replay, library scan, Claude/core edit, or dependency rebuild was performed. Only this review directory was written. Root retains commit/content-freeze and Git responsibility.

## Verdict table

| Obligation | Status | Finding |
|---|---|---|
| CP0 uses the existing native landing/Sard objects | PASS | The statement is about the original `F.sardMap` and `F.sardDom`; equality of the actual index-one sphere parameters propagates through the existing `F.landing`. |
| Index-one image and finite avoidance | PASS | With receiving/source-sphere chart index `kq = 1`, the image lies in two actual values. The avoidance vector is in `EuclideanSpace ℝ (Fin kp)`, with the explicit `1 ≤ kp` input. No general Sard hypothesis is supplied. |
| Only the strict-index witness is replaced in CP1 | PASS | An independent whole-theorem diff has exactly two hunks: theorem name and `hidx` become `hkq/hkp`; `hlt` plus the strict Sard call become `exists_sard_z_index_one`. The rest of the producer proof is textually identical. |
| Other premises, including the regular corridor | PASS | `hf`, original `F`, `htan`, `hint`, critical-point membership/distinctness, `ε > 0`, both `r₀² < 2ε`, `24ε < rm(p)²`, `4ε < rm(q)²`, `g p + 8ε < c < g q - ε`, and `hlev` are unchanged. The complete closed corridor `[g p + ε, g q - ε]` must avoid every original small ball; this remains an explicit substantive input. |
| Same physical manifold and real D/F objects | PASS | Every terminal statement remains on `CappedCylinder (U : Set P)`, with the same `g/a/b/crit`; it produces an actual `D' : GradientLikeStrip ...` and `F' : RelativeGradientFlow D'`. No replacement by the interior occurs. |
| Chart and radius outputs | PASS | For every critical point, `χ`, `k`, `R`, `R'` are retained and `r₀` does not increase; `D'.rm p hp ^ 2 = 8 * ε`; every other critical point's `rm` is unchanged. |
| Both vector-field support laws | PASS | Both original output laws are retained: equality outside the union of the two original chart-ball images; and the stated level-band/old half-ball equality. No broader off-support flow equality is silently claimed. |
| Sphere outputs | PASS | The higher left sphere is unchanged, and the new right/left spheres are disjoint. |
| All-real-time small-ball avoidance | PASS | The output quantifies over every point in the new p-chart ball of radius `r'` and every `t : ℝ`, with `r' > 0`, both new `r₀ < r'`, and `r'^2 < ε`. It is not merely a one-time or positive-time assertion. |
| Transported thick tubes | PASS | The full original output remains: `0 < δ ≤ ε`, `r'^4 ≤ 2εδ`, and disjoint transported right/left thick tubes at the exact two original flow times. |
| Both-index-one CP2 specialization | PASS | Both original chart indices are explicitly one. The specialization forwards the complete CP1 witness/output and adds only the proved physical-end flow equality. The Morse-index wrapper converts via the original `hkidx`. |
| Physical-end equality is proved by ODE uniqueness | PASS | Pointwise `D'.V = D.V` on both physical ends is derived from the original support law and `hint`. `F₂.ends` keeps the second flow on the physical ends. Its actual `native_integral` trajectory is thereby an integral curve of the old native field. `NativeFlow.integralCurveAt_eventuallyEq` makes the agreement set open; continuity makes it closed; it contains zero; connectedness of ℝ gives equality for every real time. Tangency is not used as a substitute for field equality. |
| No extra terminal desired-object assumptions | PASS | No `Boundaryless`, desired arms/agreement, pre-existing perturbation, Sard witness, or already-separated spheres is an input to the terminal existence theorems. The helper uniqueness lemma's two flows are generic inputs; CP2 supplies its new flow from CP1 rather than requiring it in the existence theorem. |
| Recorded ALL-owned axiom/safety gate | PASS | The recorded gate audits 26 owned declarations: Sard 19, Position 2, Ends 5, including private/generated declarations. Every recorded dependency set is a subset of `{propext, Classical.choice, Quot.sound}`. Gate source explicitly rejects an owned axiom, unsafe, partial, or implementedBy declaration. The two booleans in each AUDIT row are private-name/internal-detail flags, not unsafe flags. This is a review of the supplied official gate record, not a fresh gate execution. |
| Three negative controls | PASS | Strict-index control fails at `1 < 1`; dimension-zero control fails supplying `1 ≤ 0`; tangency control fails with a derivative-tangency versus vector-field-equality type mismatch. These are expected failures, not successful theorem builds. |
| Finite all-pairs equal-index separation | MISSING | Explicitly outside this single-pair submission. |
| Positive-time arm avoidance for `leftSphere_direct`, global `armsAgree`, bridge/cancellation | MISSING | Explicitly not proved here and not inferred from the all-real-time local-ball output. |
| Working-level SC, proper product, original full problem/Poincaré | MISSING | Outside the bounded milestone; no full-task acceptance follows. |

**BLOCKED: none for this bounded review.** No required single-pair item remains missing. The MISSING rows describe downstream work, not defects in the stated CP0–CP2 scope.

## Exact evidence

- [Finite avoidance and actual index-one image](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexSard.lean:36), [actual witness](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexSard.lean:126).
- [Complete CP1 signature](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexPosition.lean:72), [sole replacement call](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexPosition.lean:132), [frozen producer](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap/ActualNativeGeneralPosition.lean:21).
- [End-flow uniqueness proof](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexEnds.lean:68), [CP2 specialization](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexEnds.lean:97), [pointwise end-field equality derived from support](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/NativeEqualIndexEnds.lean:132).
- [Strict gate source](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/GateNE.lean.txt:15), [gate log](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/gate-NE.txt), [recorded complete producer diff](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/cp1-diff-vs-producer.txt), [receipt](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/RECEIPT-NE.md).
- [Strict-index control](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/control-ControlStrictIndex.txt), [dimension-zero control](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/control-ControlDimZero.txt), [tangency control](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_equal_index/build/control-ControlTangency.txt).

The gate's binder comparison reports all 20 pre-index binders structural or reducibly definitionally equal, followed by the replacement of `hidx` at position 20 and equality of all 10 later binders plus the complete output. The only differing constants reported are the modules' private proofs of the Prop-valued `fiveIsManifold` instance. This corroborates the independent source comparison.

The receipt describes the three compile logs as having no messages; their current contents are shell timing lines only, with no Lean diagnostics. This is a documentation wording distinction, not a signature or proof defect. Compilation success and runtime identity remain the supplied official build record; this reviewer did not rerun them.

## Scope boundary

The result is one actual local pair perturbation with `kq = 1`, `kp ≥ 1`, and the original explicit small regular corridor and radius hypotheses. In particular it permits the genuinely equal case `kp = kq = 1`. It does not give equal-index avoidance for all higher indices, a finite iteration with all prior separations retained, or the later global arm and product results. No such conclusion is certified by this review.
