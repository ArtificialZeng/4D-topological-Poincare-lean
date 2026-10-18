# Independent peer review: two-sided collar gluing

Reviewer: `cell_stretching`; author: root. **Independent result: PASS** — one fresh complete source with empty diagnostics; all 16 public queries use only `propext`, `Classical.choice`, `Quot.sound`; all 4631 actual header sources / 4668 tracked hashes unchanged; forbidden and unresolved checks empty. The final complete source `research/two_sided_collar_glue/TwoSidedCollarGlue.lean` has frozen SHA256 `bf5047c0dd74c798de0334fa9d0c44f2f9ea2b11f569b6f9ce29c839bc11acca`. No author, reference or canonical source is changed by this review. The author final 1/16 PASS was checked before the peer gate started.

## Mathematical contract

This is a generic theorem about actual supplied continuous one-sided maps into two closed ambient subsets A and C covering X. Their zero markings agree pointwise. Each collar meets the opposite side only at time zero, both relative initial strips are open in their respective sides, and injectivity is required for the embedding conclusion. Compactness of B and Hausdorffness of X are explicit exactly where used. The source does not assert that the actual dumbbell already supplies these inputs.

The final whole source, including all private helpers and all 16 public declarations, was read. The two closed signed-time halves cover the whole B × [-1,1], and overlap exactly at time zero; the pasted map uses the original inner map at positive time and the original outer map at negative time. Continuity is the actual locally finite closed-cover pasting theorem from the read reference `DifferentialGeometry/Topology/ClosedCover.lean`.

Cross-side equality forces the outer time to zero by its actual opposite-side predicate; the common zero formula plus the inner injectivity then forces the other time and base parameter to agree. Both same-side cases use actual injectivity. The resulting continuous injection has a closed-embedding conclusion under the explicit compact/Hausdorff hypotheses.

The middle image is proved to be the exact union of both complete relative initial strips, including their shared zero slice. Ambient openness is proved from their exact preimages in a finite closed cover, by expressing the ambient complement as the union of two genuinely closed images. This supplies an ambient open neighborhood, rather than only a closed product embedding. The final two whole-domain criteria identify membership in A with nonnegative signed time and membership in C with nonpositive signed time. Their directions agree with the construction and use the appropriate actual cross-side predicates.

## Reproducibility

```sh
python3 research/two_sided_collar_glue_peer_review/verify.py
```

The peer gate rebuilds the whole frozen source into this directory's fresh `objects/`; it uses no author consumer object and no raw research dependency. `evidence/AxiomAudit.lean` lists all 16 public declarations, with private helpers checked transitively by compilation and axiom closure. Actual import-header closure, package/configuration files and evidence control hashes are checked before/after. Exact commands, environment, object hashes, diagnostic logs and the final machine result are under `evidence/`.

The result is only a generic gluing lemma. An actual dumbbell bicollar needs the separately proved actual inner/exterior collars and their precise marking/side interfaces; a complementary-ball or Schoenflies conclusion remains separate.
