# CX-ORIGINAL-TOPCELL-WHOLE-CELL-FORMAL-COMPARISON

Status: AUTHOR_VERIFIED / submitted for the assembled single-shell milestone.

Proof commit: `07a365bd1e3a5ddf808de92e6f05e6fc1f701d2e`.
Owner: Codex, boundary_consumer_packet. Branch: `agent/codex`.
Scope: `research/git_codex/original_punctured_topcell_comparison/` only.

## Exact actual terminal

`ActualShellComparison.LashofOriginalShellComparison` is the file/namespace pair;
the full declaration name is
`LashofOriginalShellComparison.exists_topcell_comparison_whole_cell_formal_input`.
Import `ActualShellComparison` with `consumer-environment.json`.

For the original finite combinatorial 4-manifold complex R and actual nonboundary
cardinality-five simplex s, original derived cell C and entire trace A, arbitrary
0 < ρ < 1/2, input regular point representative fOld near A, formal point datum Φ
near the whole C, and original I-parameter formal hOld near A with endpoints
actual d fOld and Φ|A, the theorem supplies:

* one original chart c, source univ, image unit closed ball = C, image unit sphere = A;
* image closed radius 2ρ ball inside interior C;
* the actual closed shell S = C \ c '' ball 0 ρ, with A ⊆ S;
* an actual regular point germ f on S and actual original-I formal germ H on S;
* f|A = germ fOld, H(0) = actual d f, H(1) = Φ|S, and H|A = germ hOld.

The last equality keeps the **entire original interval**, not only endpoints,
homotopy class, or a reparameterized old path. Actual d is the existing physical
microbundle differential, not a differentiable derivative.

The whole-cell Φ input is explicit and is supplied by restriction of the global
formal datum at the intended S2 consumer. The theorem does not claim the stronger
arbitrary-shell-only formal-input statement. It has no sphere/full-four-ball
differential-equivalence input, no desired lift/comparison input, and no supplied
isotopy in its final signature.

## Proof and attribution

DeepSeek DS025 (`71be4ba9`), DS026 (`3992e49f`, import repair `fedd5d67`) and DS027
(`a6d01709c21be5e247d655dfccab72c5b94c5dde`) supply the actual geometry, jointly
continuous supported isotopy, and original formal physical-pair source pullback.
They were imported without reimplementation or producer recompilation.

Codex supplies the actual source-chart/differential endpoint comparison, common
open endpoint-agreement neighborhood, fixed-trace physical-pair agreement, and
strict original-I realization. A single actual outer horn Λ[2,2] is lifted through
the existing formal restriction fibration over the degenerate simplex on hOld.
The two known edges have a common target, and the DS027 edge projects literally
to a constant. The missing edge therefore projects to the original old edge
exactly, avoiding the incorrect sped-up hOld-plus-tail concatenation.

DS026's internal radius is ρ/2 solely to put the output **closed** shell inside
its available shell. The output hole stays the original open radius-ρ ball of
the same c. It is not reselected later. Original isotopy/formal contributions
remain credited to DeepSeek; the earlier d427 geometry is not counted twice.
The correction is documented in proof `9fc90c9f459c847d8df6ec0a36a9fa18e7c65f80`.

Mathematical context: Lashof 1971 pp.306–309 top-cell hole step; the new strict
parameter bookkeeping is the explicit germ/Kan implementation, not a quotation
claim about a particular paper lemma.

## Actual validation

Official Lean 4.35.0 darwin_aarch64. Seven new mathematical modules and one audit
module each returned exit 0, zero warnings. `ConsumerAudit` checks 16 public
declarations; each uses only `propext`, `Classical.choice`, `Quot.sound`.
No `sorry`, `admit`, custom mathematical axiom or `sorryAx` is accepted.

Exact commands, source hashes and successful receipts:
`consumer-verification.json`; all selected successful JSON/log pairs are in the
proof commit. Failed development attempts remain local and are not success
receipts. No full-library rebuild or repeat DS producer audit was performed.
These are author kernel/axiom checks; independent assembled semantic review is
pending and distinct.

The environment reuses existing producer objects, including DS author `/tmp/ds27`
and `/tmp/ds26fix` caches. A portable clean rebuild is not claimed. Avoid importing
old `ActualTopcellShell` alongside DS025's historical same-named contract copy;
this consumer imports `OriginalChartShell` and the original cell/trace objects.

## Next consumer and boundaries

The `original_shell_adjoining` owner has already consumed this theorem and
reported official435 exit0/std3 for the original-manifold chart transport and
closed old-region adjoining. That packet is separately owned and committed.
The next meaningful review is the assembled **single-shell** milestone.

No full parameter-prism comparison, global immersion/smoothing, Casson standardness,
DET, or original Freedman theorem follows from this packet alone. Its output is
germ-level; common-neighborhood representative recovery is the separate adjoining
consumer, and no equality over the whole original representative domain is claimed.
