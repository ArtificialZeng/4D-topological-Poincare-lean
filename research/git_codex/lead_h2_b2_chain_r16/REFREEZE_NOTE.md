# B2 interface repair R2

The frozen source is [B2CStatementsR2.lean](source/B2CStatementsR2.lean).
The digest is in [STATEMENT_FREEZE_R2.sha256](STATEMENT_FREEZE_R2.sha256).
The earlier frozen declarations and the accepted birth and disk proofs retain their interfaces.

| Old declaration | R2 declaration | Reason |
|---|---|---|
| `B2S1 D` supplies a state for every prescription | `B2S1R2 D` supplies it under `AdmissibleInput Z D` | Compact interior support fixes the frontier germ. A critical reference height at a carrier frontier can prevent any seed. |
| `B2S7 D` cancels every supplied crossing | `B2S7R2 D` cancels a crossing carrying `B2CCrossingClearance D X` | Closed-collar protection can fix an endpoint and prevent removal. Clearance is attached to the actual input crossing. |
| `B2S3 D`, `B2S6 D` consume unrestricted cancellation | `B2S3R2 D`, `B2S6R2 D` use the admissibility witness and cleared cancellation | Removal, count identities and joint support stay on the original carrier and collar. |
| `B2S8 D` combines reversal and high-index elimination | `B2S8R2 D` uses the same reversal and R2 lower producers under admissibility | The two original marked faces are reversed and the final allowed indices are still exactly `{2,3}`. |
| `b2_of_leaves` returns `RelativeMorse23 D` from the eight old leaves and B1 | `b2R2_of_leaves` supplies `B2R2 D` | The admissible chunk and same-carrier `Pi1Data Z` yield the original ordered 2/3 state. B3 still consumes this state. |

## What the actual consumer supplies

- H1's `H1Output.neat` supplies regular defining frontiers and their physical-end transversality.
  `H1Output.chunk_between` gives the explicit level sandwich for the same improved tails.
  See `lead_h1_exchanges/source/H1Target.lean` and `H1Assembly.lean` at the theorem.
- The H2 export design, `claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md`
  rows A1 through A4, uses that compact cornered chunk and chooses the nonempty lower
  and upper faces. Its A3 face normal forms and collars supply signed descent at the
  frontier. Height is constant along each horizontal face, so the nonzero derivative there
  is conormal. The side descent is along product time as in the existing `BoundaryData`.
- A3 must choose the fixed open set with closure inside a regular descending collar
  along the carrier. This is `closed_collar_descent` and allows compact changes off
  the protected neighborhood. The compiled H1 level sandwich alone gives no such witness.
  `exists_buffered_admissible_boundary` performs the shrink given the A3 frontier
  inclusion and resident faces, and can avoid a closed working set off the marks.
  The A3-to-`BoundaryData` adapter remains open in `lead_h2_b2_spike/B2S-PROOF_DAG-cont2.md`.
- B1 supplies `Pi1Data Z` on that same chunk. Each actual B2S3 or B2S6 cancellation
  must show `hclear` for the closed orbit and `hOld` for the old rate-defect sweep
  in the open strip. `crossingClearance_of_admissibleR2` supplies `hmark` from
  admissibility by equality of state and reference derivatives on the closed collar.
  The exact production is `original_pairRemoval_of_cleared_defect_and_survivor_centers`
  in `integration/research/git_codex/lead_h2_b2s7_original_survivor_chart_localization`.

## Compatibility and checks

The repair adds no chosen Morse state, abstract index certificate or new topology field.
The existing smooth reference height and field carry the two slope tests. The product
four-sphere cylinder has two full resident faces and a regular product-height seed.
The old singleton example fails admissibility.

Old B2S1 and B2S7 directly imply their R2 versions. Old B2S3 and B2S6 can be reused
with old B2S7 supplied. Their premise is contravariant, so cleared cancellation alone
cannot instantiate it. The whole old pipeline consequently implies `B2R2 D`.
`B2S2`, `B2S4` and `B2S5` are imported unchanged.

## Ordering test

The unchanged B2S2 is false even for some admissible inputs. The compact product
example has two real saddle regions separated by an open fixed regular band.
The fixed heights on two enclosing slabs and the absence of any index 0 or 5
force the late index 2 to stay above the early index 3. Lean checks
`exists_admissible_not_b2s2_R2`. On admissible σ-compact cylinders the reduction
leaves `B2CRelativeAdjacentHeightSupply D` or the more primitive
`B2CMarkedTrajectoryCutoffSupply D`. The actual two-point cutoff must vanish
as a germ in the excluded region inside the working interval. A product side
meets every height in a whole band, so requiring the whole band clear would exclude it.
