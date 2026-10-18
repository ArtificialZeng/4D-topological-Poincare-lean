# Independent review: actual full parent trace normalization

Verdict: **PASS**. Root independently read the complete source and the canonical parent-replacement definitions, and freshly compiled the frozen source in the peer directory. The author is supported_avoidance. No proof source or previously delivered archive was edited.

Frozen source: `research/finite_parent_trace_homotopy/FiniteParentTraceHomotopy.lean`, SHA256 `a9267b407bcfce945b62b916c8d7786721a6b0ccd25aa88755e020f020023d70`, 17 public declarations.

## Mathematical contract

`projection_inclusion` uses the two actual strong deformation retractions, whose retractions restrict to the identity on their literal subspaces, and the actual graph/pinched-interval homeomorphism. This proves a strict left inverse on the whole pinched interval without assuming its conclusion. The canonical-circle projection is then derived using the existing actual-circle factorization, so it is the intended positive circle rather than an unspecified generator representative.

`normalContraction` is a genuine affine contraction of the full closed normal disk, including its boundary. Convexity proves its range, and the explicit formula proves joint continuity. `tubeContraction` composes it with the entire actual attaching tube; its endpoint uses the precise `attachMap_core` formula.

`centerHomotopy` chooses one already existing continuous free circle homotopy per finite discrete index. It does not choose a separate homotopy value at each point, and does not infer based homotopy or preferred framing from the free homotopy. `componentHomotopy` composes the complete tube contraction with this entire fixed homotopy and then projects to the pinched interval. Its endpoint cast follows from actual equality of continuous maps.

The Sigma-family `traceHomotopy` is jointly continuous on time and the whole trace using the genuine product/Sigma homeomorphism. It does not require a common basepoint of disconnected child components. The empty family and zero-kink children are included. `canonicalMark_interval` explicitly reads the positive interval representative for every normal-disk point, not just the central circle.

`normalizedEquiv` applies the already proved genuine parent-leg Span comparison to this complete homotopy. Its input is the actual `PinchedModel`. Neither a desired equivalence, target recognition theorem, smoothness, framing, nor a hidden extension property is supplied as a new assumption. This is a homotopy model only; no Casson standardness or final Poincare conclusion follows here.

## Independent fresh check

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. One complete source was compiled into this directory's own object with zero diagnostics. All 17 public declarations were extracted independently and queried through that object, with only `propext`, `Classical.choice`, `Quot.sound`. No author object was used.

The actual recursive import-header closure contains 5164 sources; together with configuration and provenance inputs, 5203 hashes were tracked before and after and are unchanged. The author freeze matches the freshly checked source. No forbidden token or unresolved import was found.

Evidence: `evidence/verification.json`, `evidence/declarations.json`, `evidence/FiniteParentTraceHomotopy.log`, `evidence/all-public-axioms.log`, `evidence/fresh-object-hashes.json`, the before/after hash records, and `semantic-read-hashes.json`. Replay: `python3 research/finite_parent_trace_homotopy_peer_review/verify.py`.
