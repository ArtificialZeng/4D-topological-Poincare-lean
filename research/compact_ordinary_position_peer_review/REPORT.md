# Independent review: CompactOrdinaryPosition

Reviewer: `cell_stretching`, 2026-10-17. **Official 4.35 FINAL PASS**.

Reviewed complete frozen `research/whitney_filling_position/CompactOrdinaryPosition.lean` (489 lines), SHA `4d2d7792de26b841899b65083592451bfa270d11bc1c1bf7ab40582d069f4aa0`. All 4 public theorem bodies and the private stability helper were read, including the added protected-curve consumer. No mathematical defect, hidden desired final map, or source repair was found.

## Actual independent check

Session 26399 completed with exit 0. Both new prerequisite sources were rebuilt into the peer's empty prefix, then the entire reviewed source was rebuilt with zero diagnostics or warnings. All 4 explicit public declarations were queried and depend only on `propext`, `Classical.choice`, `Quot.sound`. The private helper is kernel-checked by the full-source compilation. All 27 explicit source/object/config/checker hashes stayed fixed; the author own objects were excluded. Source SHA equals the author's final freeze and the author's final PASS record.

Evidence: `evidence/verification.json`, exact commands, full stage logs, `AxiomAudit.lean`, and before/after hash maps. Reproduce using `python3 research/compact_ordinary_position_peer_review/verify.py`.

Scope is intentionally a fresh own-source review plus the two fresh new dependencies, with explicitly hashed cached historical prerequisites. It is not a full repository or transitive-closure clean rebuild. The reviewer authored `CompactWhitneySelfPosition`; it is only a freshly rebuilt prerequisite here and is **not** counted as an independent peer result. The author of the reviewed four theorems is `geometry_replacement`. Root's `RelativeCurveAvoidance` was separately independently reviewed by this reviewer.

## Proof and contract review

### 1. Relative disk-side ordinary position (lines 22–136)

The actual source S is any compact set, not a secretly enlarged closed ball. The new compact-source uniform separation supplies a threshold with **global** C1 error control; the proof never invokes the convex lower-Lipschitz lemma on nonconvex S. Self-pair stability is applied on the genuinely compact off-diagonal region Q. Properness of each external fᵢ captures every possible new intersection on K in a compact second-source set Lᵢ, using an actual C0 bound <1. MixedTriplePosition is then applied on T=(K×S) with the same positive separation. Its protected condition is derived from the explicit input, resolving that the first source lies in the allowed W via K⊆W.

Every final self-coincidence lies in Q, so self-transversality is retained. The actual finite exceptional set is the first projection of **all final distinct self-pairs on S**. An external hit on K cannot lie in that set because the actual mixed-triple avoidance contradicts such a second disk branch. Thus E is not guessed from endpoints or local injectivity. External pair finiteness follows from compact regular fibres and the actual proper capture.

### 2. Stability of already ordinary position (lines 139–226)

One positive threshold combines global immersion/separation, self-pair injective-derivative stability, proper external capture, compact external transversality stability, and compact mixed-triple noncoincidence stability. The latter is initialized from the genuine assumed disk-side ordinary property. Each final distinct pair is placed in the same compact separated region. There is no inference that local source injectivity implies whole-source fibre uniqueness.

### 3. Actual two-sided ordinary position (lines 233–348)

The first theorem constructs disk-side ordinarity. For each proper immersed self-transverse external surface, `ProperSelfIntersections` proves that its multiple values in one actual compact target thickening are finite. A finite-point avoidance perturbation avoids their finite union on K, while the previous quantitative threshold preserves all disk-side properties and transversality. Properness again captures all final second source parameters. Consequently each external hit also has a unique preimage in the external surface's **whole** source. Both compact supports are united, and their entire fixed-germ equalities are composed. No external fibre uniqueness is assumed as an input.

### 4. Protected-curve discharge (lines 419–487; private helper 353–414)

This consumer removes the mixed-triple hypothesis of the preceding theorem. It requires only that every protected external hit δ(w)=fᵢ(u), w∈S\W, belongs to a supplied countable family of whole differentiable curves. It does not require all protected image values to lie in those curves, nor require a protected boundary point to have a unique fibre on S. The actual `RelativeCurveAvoidance` perturbation makes the entire K image miss every one of those curves, with a genuine C0/C1 bound and support inside W.

The private stability helper preserves immersion, self-transversality, and external transversality without assuming initial ordinarity. For a would-be protected mixed triple, fixed germs give d(w)=δ(w), while protected-curve capture places this value on a curve. The equality at the K branch contradicts the actually constructed curve avoidance. Only then is the two-sided ordinary theorem applied. This is a genuine same-map construction; it does not simply rename the desired mixed avoidance as a new hypothesis.

## Scope limits relevant to the actual Whitney consumer

All results operate on a globally smooth filling, before corner reparameterization. The first three require initial self/external transversality; these are to be supplied by the separate actual simultaneous-filling producer. The fourth removes the mixed protected-triple condition but still requires the stated geometric protected-curve capture and initial transversality. The external surfaces remain global smooth proper self-transverse immersions. K is a compact interior core; avoidance/ordinarity is not claimed on every point of an arbitrary noncompact open disk. Initial Whitney boundary realization and actual covering of a particular protected external-hit set by the supplied curves remain downstream obligations. No ambient Whitney move, Casson-handle standardness, or complete original four-dimensional theorem follows from this batch alone.

No author source, original environment, reference source, or canonical module was edited.
