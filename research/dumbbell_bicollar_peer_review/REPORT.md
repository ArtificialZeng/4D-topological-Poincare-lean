# Independent peer review: actual marked dumbbell bicollar

Reviewer: `cell_stretching`; author: root. **Independent result: PASS** — fresh complete source with empty diagnostics; all 24 public declarations use only `propext`, `Classical.choice`, `Quot.sound`; all 5777 actual header sources / 5814 tracked hashes unchanged; forbidden and unresolved checks empty. Reviewed final source: `research/dumbbell_bicollar/DumbbellBicollar.lean`, SHA256 `8340dfd99c3d7f396e456daa27295d792ad30e2f3b4abc0c75527fb751d448ca`. The author final 1-source / 24-public PASS and the canonical510 unified PASS were checked before starting this independent gate. No author, canonical, or reference source was edited.

## Complete mathematical review

The complete frozen source, including the private `same_zero` and `ball_exterior_cover` helpers, all definitions and all 24 public declarations, was read. The complete actual inner and exterior global collar sources were also read, together with the previously reviewed two-sided gluing source. There is no mathematical repair recommendation.

The boundary parameter is the full original standard S² `sphere (0 : CocoreBall.E3) 1`. The positive-time inner collar first uses the genuine homeomorphism t ↦ t/2 from I to [0,1/2]. This preserves time zero and prevents radial collapse to the ball center at the far time face. The closed embedding and the interior predicate are carried through this actual whole-parameter homeomorphism. The initial strip at t<1 maps exactly to the already proved relative initial inner shell.

The exterior collar is the actual geometric construction on the original compact exterior, reparameterized by the original full boundary homeomorphism, rather than only by an unmarked range equality. Its time-zero value is the original `CutDumbbell.sphereBoundary` at every S² parameter. It meets the entire closed ball exactly at zero time; the inner collar meets the exterior exactly at zero time. These precise facts discharge the opposite-side hypotheses of generic two-sided gluing, without a new actual collar, compatibility, or standardness premise.

The closed two-sided map has positive signed time in the original ball, negative signed time in the exterior, and exact original marking at zero. The whole-domain ball, exterior, interior, frontier and marked-boundary criteria are all proved. In particular, the frontier criterion uses the actual closedness of the entire sphereBall image; it is not an unproved identification of a product side with the ambient frontier.

Ambient openness uses the actual closed cover consisting of the whole ball and the complement of its interior. Both relative initial-strip openness results are supplied by already proved constructions. The generic exact-middle-image and closed-cover argument therefore prove openness in the entire original S³. Every original marked S² point lies in this open middle image. The final existence theorem has only the sign as an explicit input and carries the original marking parameter by parameter.

The reviewer authored an earlier local-exterior-collar dependency, which is not counted as a new independent result here. This review concerns the root-authored actual bicollar consumer and its exact bindings to the independently validated global-collar and gluing interfaces.

## Reproduction and evidence

```sh
python3 research/dumbbell_bicollar_peer_review/verify.py
```

The verifier rebuilds the complete frozen source into this directory's fresh `objects/`, with no author consumer object and no raw research overlay. `evidence/AxiomAudit.lean` queries all 24 public declarations; private helpers are checked through full compilation and the transitive axiom queries. Actual header imports and all applicable package/configuration/control files are hashed before and after. Exact commands, environment, diagnostic logs, fresh-object hash and final result are in `evidence/`.

The scope is a genuine bicollar of this particular complete original dumbbell boundary in the same actual S³. It does not assert standardness of an arbitrary complementary region, an arbitrary punctured four-manifold, or the original four-dimensional Poincaré endpoint.
