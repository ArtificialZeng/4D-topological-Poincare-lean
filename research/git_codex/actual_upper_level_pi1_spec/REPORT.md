# Actual entire upper-level simple connectivity

The two mathematical modules compile with the pinned official Lean 4.35.0. The first all-owned audit passes all 41 declarations (38 geometry declarations, including generated/internal declarations, and 3 actual consumers). Every transitive axiom is among `propext`, `Classical.choice`, and `Quot.sound`. Final mathematical logs are empty. No owned axioms, unsafe declarations, partial declarations, or implementedBy declarations occur.

The main theorem is `Poincare4D.ActualUpperLevelPi1.actual_upper_simplyConnected_of_incomingLiteral`. Its data are the SAME original `D₀`, `J`, selected index-two `q`, `hq`, `rho`, `hρ`, `hρr`, and actual original radial exterior `F`/`Φ`. Its additional mathematical hypothesis is explicitly

```lean
[SimplyConnectedSpace (incomingLiteralOpen hρ hρr)]
```

Its conclusion is

```lean
SimplyConnectedSpace (FullLevel U g
  (g q.val + handleHeight (indexTwoChart (J.interior.D q) hq) / 2))
```

It therefore concerns the entire actual upper four-level, with the original height asymmetry and inherited topology. `actual_surgeryAdjunction_simplyConnected` transports this result back through the previously proved original entire-upper adjunction Homeomorph. The exact elaborated full headers are retained in Audit-001.log.

## Genuine cover and overlap

Write `Dq = indexTwoChart (J.interior.D q) hq`, `r = handleRadius Dq`, `h = handleHeight Dq`, and `beta = sqrt((rho/2)^2+h/2)`. The exterior `A` is the existing `outgoingLiteralOpen hρ hρr`: the point-preserving upper-height conversion pulls back the complement of the original CLOSED beta belt tube. The second open `B = upperBeltOpen Dq` is exactly the same conversion's preimage of the ORIGINAL full `beltTubeSet Dq`.

`upperBeltHomeomorph` is the original `beltTubeHomeomorph Dq`, followed solely by the point-preserving height conversion. Its source is the original open normal disk `norm < r` times `CellBoundary 3`. That disk is convex and contractible; the same-vector original `CellBoundary 3` is the compiled reference two-sphere. Hence this entire original open belt tube is simply connected.

`upperBelt_open_cover` proves `A ∪ B = univ` for every point of the entire upper full level. A point inside the literal closed beta image lies in the original full belt tube by its original tube parameter. Otherwise it is in the actual exterior. No coverage premise is accepted.

`upperBeltHomeomorph_mem_exterior` proves the exact original-coordinate cutoff on every original belt parameter. Its inverse retains all original chart-target and total-norm restrictions. `upperBeltOverlapHomeomorph` constructs both maps and proves inverse and continuity laws for

```lean
(BeltAnnulus (outgoingTubeRadius Dq rho) (handleRadius Dq) × CellBoundary 3)
  ≃ₜ upperBeltOverlap hρ hρr
```

Here `BeltAnnulus s r` is literally `{z : EuclideanSpace ℝ (Fin 2) // s < norm z ∧ norm z < r}`. Its radial Homeomorph is the unit circle times `Ioo s r`. The existing true inequalities `0 < beta < r` make the interval nonempty. This proves actual overlap path connectedness without assuming it. No simple connectivity of the rank-two annulus or whole overlap is asserted.

The actual outgoing exterior is simply connected via the SAME underlying canonical59 `canonicalLiteralHomeomorph`, whose equivalence is definitionally the canonical Diffeomorph's equivalence. Endpoint regularity is not needed to transport this topological property. The final union uses the existing theorem `DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_open_cover`, from `Topology/VanKampen/SimplyConnectedUnion.lean`. That theorem requires only path connectedness of the nonempty intersection, and derives ambient path connectedness from the cover. No new general gluing framework was written.

## Verification and provenance

The pinned Lean binary reports official 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Only these owned modules and Audit were compiled. `compile.py` records actual argv, cwd, finish time, duration, source hashes before/after, environment hash, and log hash. Successful final receipts are UpperBeltOpenCover-005, ActualUpperLevelSimplyConnected-003, and Audit-001. Earlier diagnostic failures are retained; they are not presented as successful verification. `freeze.py` checks current source equality with final receipts and all log hashes before producing READY_FOR_COMMIT.json. The initial all-owned audit has not been repeated.

Mathematics in this scope was authored by this Codex worker. It consumes the frozen canonical59 proof `56fe61392bfc3b0c7eca6fae24fd6637dec8f3a8`, literal42 `9ad1cf5a550361e03bece10089a7fadcda77678b`, and upper63 `2e36e950729fd48660d20d0c85ecc2639ff452c5`, together with their inherited original chart/tube and compiled reference APIs. The strongest original-upper1 host `c4a86fb1e828349de1f6e196f3c5555eeb492a69` is context, not an imported proof here. Root's live incoming-circle and positive-tube producers were not imported or reauthored. The copied environment retains a read-only fallback bank list from root's incoming-circle environment; none of its new mathematical modules is imported by this scope. No old mathematical sources, reference sources, synced sources, root frames, other workers' files, Git/index/state, or global environment were edited. No unchanged library was rebuilt.

## Primary-source boundary and remaining mathematics

Freedman's original paper, printed p.436, was read through the [primary-paper mirror](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=80). Lemma 10.1 concerns making two immersed-surface collections jointly π1-negligible by Casson moves, under separate negligibility, dual-sphere, and pairing hypotheses. This work proves an ordinary original-level surgery prerequisite; it does not prove that lemma.

The explicit remaining integration boundary is deriving simple connectivity of `incomingLiteralOpen hρ hρr` from a legitimate simple-connectivity premise on the SAME incoming `AttachingLevel Dq`; root has assigned that positive closed-tube exterior producer separately. This scope neither assumes nor proves that the original level is simply connected merely because the ambient cobordism is. A later no-extra-assumption consumer may combine those actual theorems after the producer is compiled.

This is author kernel/audit evidence. Independent source-semantic acceptance and Git integration remain root tasks. No full five-dimensional handle attachment, cancellation, Whitney/Casson/DET, proper product, or final topological Poincare conclusion is claimed.
