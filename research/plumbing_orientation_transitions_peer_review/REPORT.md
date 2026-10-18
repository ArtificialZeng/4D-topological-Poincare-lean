# Independent review: full actual interior transition orientation

**PASS.** I read the entire frozen `PlumbingOrientationTransitions.lean`, the actual chart-family definitions and coverage, and the real determinant calculation for the signed swap. No author source was changed.

Frozen source SHA-256: `546c6cebe515433127108ddbfed35747b2a5f746f88303d2219d049700813e04`.

The proof concerns the existing unsheared physical interior charts, with actual coordinate domain in `Ambient = ℂ × ℂ`. It establishes more than the determinant of one abstract interchange:

- A strict local chart point cannot be an outside representative; a strict outside chart point cannot be a local representative. Both facts use the actual adjunction collision theorem and the existing port exclusion lemmas.
- Different seam labels have disjoint images. The proof exhausts low/low, low/high, high/low and high/high. Low/low mixed labels contradict the strict normal bound versus the long-coordinate lower bound. Mixed and high/high cases use the actual port index recovery and distance-two separation of the centers; the fixed seam width is strictly small enough.
- On every actual nonempty chart overlap, both representative parameters are related by the given affine map: identity for the same chart, signed swap for the local/right-seam overlap (identity for the left seam), and base translation for outside/seam overlaps. The reverse local map is correct because the actual signed swap is involutive. The signs of the forward and inverse translations agree with the explicit base-center equations.
- `chartMap_overlap_transition` genuinely enumerates all chart indices. Impossible index combinations are proved impossible, rather than silently omitted. The actual atlas coverage imported from the previously proved interior atlas is not an additional input field.
- Every affine derivative has determinant exactly `1`. For a signed swap, both complex factors are conjugated together when appropriate, and the real two-plane interchange has positive determinant. `positive_actual_overlap` pairs the actual coordinate equality with the positive derivative determinant.

These are explicit, coherent orientation transition equations for this physical interior coordinate atlas. They do not constitute an arbitrary-manifold orientation instance, an integral intersection invariant, a relative invariance theorem, or an identification of a preferred longitude. The statement does not assert that the earlier nonsmooth corner-straightening charts are smooth.

Independent official Lean 4.35.0 gate: complete fresh source to independent objects, empty diagnostics; all 19 public axiom queries succeeded with only `propext`, `Classical.choice`, and `Quot.sound`; forbidden tokens and unresolved imports zero. All 4952 actual import-header sources and 4991 tracked source/configuration/provenance hashes stayed unchanged. Exact records: `evidence/verification.json`, `evidence/AxiomAudit.lean`, and before/after source-hash manifests.
