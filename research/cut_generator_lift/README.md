# Actual whole generator tube in the cut-open parent

Four complete sources, 45 public declarations (21 + 13 + 1 + 10).

`CutGeneratorPieces` lifts the original local arc and both outside half-arcs to the actual `CutSpace`. The positive-real and negative-real half labels are proved from the actual gamma formula. The two seam equalities use the genuine cut-quotient coherence. Every transverse parameter is retained.

`CutGeneratorPath` pastes four equal-time quarter arcs: outside time 1/2→0, local time 0→1/2, local time 1/2→1, outside time 1→1/2. It proves joint continuity for all transverse parameters and the two complete co-core endpoint formulas.

`CutGeneratorFold` proves the entire folded family equals the actual periodic family at positive circle parameter 3/4+t. The time is exact; there is no hidden reparametrization. The local two quarters differ from that real lift by precisely one circle period.

`CutGeneratorTube` restricts to the original full closed normal disk. Its parameter cylinder is closed embedded in the actual cut-open parent. Injection first uses the original whole tube to recover the normal parameter and interval time modulo one, then separates the only remaining 0/1 endpoint possibility using the two disjoint co-core copies. It never assumes the fold is injective. The exact intersection with each whole co-core copy is its full endpoint disk, with the original `tubeCutDisk` parameter unchanged.

This is a one-kink model for both signs. It does not prove that the cut space is a four-ball, that the cut generator is a standard arc relative to the entire boundary, that its normal framing is Kirby zero, or any ambient isotopy or Casson standardness. Those remain separate geometric obligations.

Reproduction: `python3 research/cut_generator_lift/verify.py`. Fresh complete sources and all 45 public axiom queries are checked with official Lean 4.35.0; proof/source/config hashes are frozen. The source resolver excludes hidden package directories so its Mathlib entries follow the actual package source tree.
