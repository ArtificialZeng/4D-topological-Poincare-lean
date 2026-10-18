# Independent review: actual cut parent to extended crossing

Reviewer: `cell_stretching`; author: `supported_avoidance`. **PASS**. No author proof, canonical source, reference source, or project configuration was changed during this review.

## Frozen sources

| Source | Public declarations | SHA-256 |
|---|---:|---|
| `research/cut_parent_cross/ExtendedCrossArms.lean` | 26 | `9ee1a93402b85b90c8fe263705a02fca54fdf746e1e7b2406c57ca8ad66d4219` |
| `research/cut_parent_cross/NormalizedCutCross.lean` | 15 | `94f3ee351bb22649830440771c67185a5cb1c5a85efa5e4a3959b1d2dfa10122` |
| `research/cut_parent_cross/CutParentCross.lean` | 10 | `5413d019fcb96e945f01f27be5a1b41cbfb562d24eb5f66d49d4982f163e2f24` |

All three final source texts and the reference `DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.lean` were read in full. The reference SHA is `ba019f36e15536f72e678a8ca8729fbe40ec1922e1bef508b532dfcf94a5c978`. `semantic-read-hashes.json` records these readings. `import-only-comparison.json` independently verifies that the canonical-433 import migration preserves every proof body, including the change from the research `HalfOutsideCollar` import to `Poincare4D.HalfOutsideCollar`.

## Mathematical review

`ExtendedCrossArms` constructs both actual arms, rather than assuming a collar absorption. For torus data `(z,w)` and time `t∈[0,1]`, the unswapped arm is `((1+3t) • z,w)`; the other arm uses the original `signedSwap negative`. The long radius therefore runs from `1/4` to `1`, while the complete normal disk has radius `1/8`. Norm recovery proves injectivity with the time, angle, normal coordinate, and Boolean arm label all retained. The two arms are disjoint because one physical coordinate is at least `1/4` while the corresponding coordinate in the other arm is at most `1/8`. This includes all closed parameter edges.

The overlap with the old physical crossing is proved to be exactly the time-zero gluing face. `armMap_zero` identifies that face with the complete original `localPorts` parametrization. `extendedCross_eq_union` covers the whole enlarged closed crossing by the old crossing and these two arms. Its explicit radial inverse covers both long branches; it does not omit a seam, a normal-disk boundary, or the outer end of an arm.

`NormalizedCutCross` uses the actual ordinary adjunction along `localPorts` and the two time-zero faces. The representative map is separately injective on both summands, surjective onto the whole extended crossing, and has the full cross-summand equality classification. In particular, `representative_cross_iff` is the converse as well as the forward gluing relation. Compactness and Hausdorffness give its quotient-map property. The reference `adjunctionHomeomorphOfFibers` then proves the induced homeomorphism through actual quotient lifts and all four representative cases. No desired equivalence, cofibering, or ball-identification field is supplied as a premise.

`CutParentCross` replaces the normalized arms by the already constructed actual half-outside collars. `halfSigma_port` and its inverse preserve the entire original torus data, including the full closed normal disk. `collarSubstitution` checks the original adjunction relation in both directions using a genuine sum homeomorphism; it fixes the entire local patch. The terminal `cutCrossHomeomorph` has domain the actual `CutParent.CutSpace negative` and codomain `closedCrossSet (1/8) 1`. Its complete collar-coordinate formula is precisely the unswapped or signed-swapped arm formula above for every Boolean sign and every closed parameter value. There is no additional angle conjugation, port reversal, or omitted normal boundary.

No mathematical blocker or source repair was found. This batch identifies the cut-open parent with the enlarged crossing. A subsequent composition with the separately verified closed-cross-to-ball homeomorphism is possible, but is not a theorem in these three sources. They do not yet compare the parent attaching tube with an independent Kirby zero framing, construct an ambient isotopy, or establish global Casson-handle standardness.

## Independent official Lean verification

Reproduce from the workspace root:

```text
python3 research/cut_parent_cross_peer_review/verify.py
```

The checker uses official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. It first independently recompiles the original reference helper, then all three author sources into this peer review's own object directory, then queries all 51 public declarations. No author object for these three sources is used. All four complete-source compilations have empty diagnostics; the axiom audit has no warnings and reports only `propext`, `Classical.choice`, and `Quot.sound`. The independent declaration scan matches all 26+15+10 frozen author declarations. There are no forbidden tokens or unresolved imports.

The actual import-header closure contains **4,976 source files**. Together with configurations, manifests, checkers, and reading records, **5,016 hashes** are unchanged before and after verification. Frozen source hashes match exactly. Detailed commands, logs, source hashes, object hashes, environment, and all queries are retained under `evidence/`, especially `evidence/verification.json` and `evidence/AxiomAudit.lean`.

An initial environment-only attempt placed a sparse `DifferentialGeometry` prefix before the full reference object directory; Lean consequently sought `Attachment/Basic.olean` inside that sparse prefix. Its failed log is preserved as `evidence/preflight-prefix-resolution-failure.log`. The final checker omits that prefix and, with root authorization, recompiles the unchanged reference source into its normal generated `.lake/build/lib/lean` object path. That independently generated object is also copied to `prerequisites/` as an evidence artifact, which is not on the import path. Its hash is `be2d71804d4b7d0b311cabe06d369448f3e32c2791786476e2551d5ba5d5f309`; the final checker verifies equality of the generated object and evidence copy. This is a generated-cache correction, not a reference-source patch. Hidden package directories are excluded from source resolution.

Final gate: **3 new sources + 1 freshly compiled original reference helper; 51/51 public queries; zero warnings; standard axioms only; all hashes stable; PASS**.
