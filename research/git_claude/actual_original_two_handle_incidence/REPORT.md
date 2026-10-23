# CL-ACTUAL-ORIGINAL-TWO-HANDLE-INCIDENCE — report

- **Lane.** Claude-Q author.
  - Contract: integration `31a37791df6c1d68b3c53836ef3c26ccd0798b44` (`coord/lead/tasks/CL-ACTUAL-ORIGINAL-TWO-HANDLE-INCIDENCE/TASK.md`).
  - Spec and review: codex-desk `bcea0456395fd3980e22067b37544d91e0298cf6` (handoff `bb085458f`), `research/git_codex/actual_original_two_handle_overlap_next/`, read only. That directory is clean.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_original_two_handle_incidence/`.
  - Consumed, not redone:
    - the whole original two-handle `d461ec76e`/`da95e2429` (assembly review PASS `bcea0456395`);
    - the forward free-face chain `CrossingFreeFace`;
    - the accepted N3 `Composition`;
    - the reference pair model.
  - The closed `a₂` marking is NOT reproved.
  - All 31 freeze files re-check OK.
- **Result: BOTH leaves and the FULL target are PROVED**, std3 only.
  - `suspensionEndpointLevelIffTarget`, by `Poincare4D.ActualTwoHandleOverlapLeavesProof.suspensionEndpointLevelIff_holds`.
  - `cutCellInitialLevelIffTarget`, by `Poincare4D.ActualTwoHandleOverlapLeavesProof.cutCellInitialLevelIff_holds`.
  - `Poincare4D.ActualOriginalTwoHandleOverlapNext.originalTwoHandleOverlapTarget` (FULL original telescope), by `Poincare4D.ActualOriginalTwoHandleOverlapProof.originalTwoHandleOverlapTarget_holds`.
  - The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw originalTwoHandleOverlapTarget_holds`).
- **Commits and gate.**
  - Git ACK: `2520ce63b`.
  - Freeze: `89e099df0`.
  - Proof: `5ae5ce1db9cfa2aa9e9c474e8b82ed04de790582`.
  - **GateTwoHandleOverlap-001 passes: ALL46, std3, zero warnings.**
- **No missing nonzero/collar law was exposed.** Every needed positivity and placement fact is an existing actual output, checked here.

## Source / object / receipt binding

- **Frozen files.** Byte-identical to the integration task copies and to the review packet (review receipts `OriginalTwoHandleOverlapTarget-002`, `TwoHandleOverlapLeaves-001`, `OriginalTwoHandleOverlapRaw-001`). All three objects equal the review objects.

  | file | source sha256 | object |
  |---|---|---|
  | `OriginalTwoHandleOverlapTarget.lean` | `d7ff9e20…` | `3fa3a750…` |
  | `TwoHandleOverlapLeaves.lean` | `c174d481…` | `c052cd16…` |
  | `OriginalTwoHandleOverlapRaw.lean` | `51ebb79b…` | `d1585b41…` |
  | `OverlapLeaves.lean` (proof) | `1dffdafc…` | `b09d6408…` |
  | `TwoHandleIncidence.lean` (proof) | `25c7cf2d…` | `90a1d06b…` |
  | `StrongComposition.lean` (replay) | `d8895408…` | `314df7a8…` |
  | `OriginalTwoHandleOverlap.lean` (replay) | `5909fd36…` | `c2a9c71e…` |
  | `GateTwoHandleOverlap.lean` | `d49e2456…` | `2fbc2df4…` |

- **Builder.** The review's bounded builder, byte-identical (`cc8227c4…`, 240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT review `LEAN_PATH` minus the review objects directory (780 entries). No supplier was rebuilt.

| receipt | result | peak RSS |
|---|---|---|
| `OriginalTwoHandleOverlapTarget-001`, `TwoHandleOverlapLeaves-001`, `OriginalTwoHandleOverlapRaw-001` (freeze) | exit 0, zero warnings | 4.45 / 4.39 / 4.44 GB |
| `OverlapLeaves-001` | exit 0, zero warnings | 4.49 GB |
| `TwoHandleIncidence-001` | exit 0, zero warnings | 4.44 GB |
| `StrongComposition-001` | exit 0, zero warnings | 4.72 GB |
| `OriginalTwoHandleOverlap-001` | exit 0, zero warnings | 4.89 GB |
| **`GateTwoHandleOverlap-001`** | **exit 0, ALL46** (23 private or generated), std3, zero warnings | 4.78 GB |

Gate counts:
- frozen copies: `OriginalTwoHandleOverlapTarget` 15, `TwoHandleOverlapLeaves` 3, `OriginalTwoHandleOverlapRaw` 1;
- proofs: `OverlapLeaves` 10, `TwoHandleIncidence` 4, `StrongComposition` 10, `OriginalTwoHandleOverlap` 1;
- gate 2.

`collectAxioms` is transitive.

## The two leaves (`OverlapLeaves.lean`)

The SAME explicit maps as `CrossingFreeFace` are followed in reverse.

1. **Suspension endpoint.** `H (E x, 1) = 0 ↔ H (x, 0) = 0`, where `E x = (flow (x,0) 1).1`.
   - Active `x`: the flow reaches `(forward x, 1)`. `scalar_zero_of_band_derivative` (zero rate in the band, `level_rate_zero`) is applied from `t₀ = 1` back to `0`, and from `0` to `1`.
   - Inactive `x`: `spatial_stationary_outside` fixes it. `χ_one` puts every zero-level point of `[0,1]` into the active set, so BOTH sides are false.
   - The `≤ 0` transport `endpoint_sublevel_iff` is NOT used in place of the zero iff.
2. **Cut cell.** `normalizedFamily A (P (cellMap q), 0) = 0 ↔ q ∈ cutFreeFace`.
   - **Zero-time comparison** (`comparisonCell_zero`): the positive-cone gauge of the original point is `‖pos‖/R`, because the time part is `0`. Its energy gives `‖pos‖² = r² ‖q.2‖²`, and the image lies in the zero-time half ellipsoid.
   - **Cone rounding** (`coneRound_level_iff`): the neg bound `‖neg‖² ≤ 2ε + r²` makes the sharp bound `r²`. The initial family equals `smoothCap(a)/(2r²) · (‖pos‖² − r²)`.
   - **The factor is CHECKED** (`smoothCap_pos`): `smoothCap(a) ≥ r² − δ > 0` for `a ≤ 2ε + r²`. Below the transition the smooth transition is `0`; on it the correction is at least `−δ`.
   - The inner-region condition comes from `2(r² + 2ε + δ) ≤ R₀²`.
   - **Native step** (`pasting_level_iff`): the SAME equation as `pasting_free_face_level`, with `q.ε = b/4`.

## Whole-cell top level and incidence (`TwoHandleIncidence.lean`)

- **`collarLift_eq_s_iff`.** For `τ ≤ ℓ`, `collarLift ℓ ε s τ = s ↔ τ = ℓ`. Below the collar it is the identity, and on the collar it is strictly increasing with slope `1 + (s−ℓ)/ε`.
- **`cell_top_level_iff`.** Under ONE N1 crossing `C`, its ONE suspension `S` with the `homeo` law, its ONE band `B` and trace `H = flow ∘ collarLift`:
  - `unionHomeomorph_cell`, both leaves and `normalizedFamily_one` give `g (C.homeo (cellCopy q)) = c + b/4 ↔ q ∈ cutFreeFace`;
  - `flow_lift_value` (band placement `lo < c + b/4 − ε`, `s < hi`) gives `g (H z) = collarLift (g (C.homeo z))`;
  - so `g (H (cellCopy q)) = s ↔ q ∈ cutFreeFace`.
- **`phi2_H3_sphere`.**
  - On the reference handle, `φ2 p = chart2 (p.1, cylBall⁻¹ p.2)` has `‖a‖ + t = 1 + τ`.
  - `H3` forces `‖a‖ + t ≤ 1`, so `τ = 0`.
  - The point is then on `cylBoundary`, and `cylBall_symm_boundary` gives `‖p.2‖ = 1`.
- **`whole_cell_incidence`.** For EVERY whole-cell `q` and EVERY incoming `(m, w)`: `H₂ (cellCopy q) = a₃ (m, w) ↔ φ2 (Ec₂ (sourceEquiv q)) = φ3 (Ec₃ (m, ±w))`.
  - (→) `a₃` lies at level `s` (`Nb.actual_level`), so the top-level iff puts `q` on the outgoing face. Then `q = Θ₂⁻¹ (κ₂ N, Kb⁻¹ y)` gives the SAME `a₂ (N, y)` and `sourceEquiv q = (N, y)` (`Dtwo.outgoing_formula`), and `Q` identifies the faces.
  - (←) The reference equality puts `φ2 (Ec₂ (sourceEquiv q))` into `H3`, hence on the sphere. The inverse sphere law of `Ec₂` (`wholeHandleCapLaws`) and `Dtwo.outgoing_iff` put `q` on the outgoing face, and `Q` is injective.

## The SAME `C₂`/`H₂` (`StrongComposition.lean`, `OriginalTwoHandleOverlap.lean`)

- **ONE replay of the accepted N3 proof** (`gen_strong.py`).
  - The statement is the accepted `CompositionTarget` text VERBATIM plus ONE conjunct: the whole-cell top-level iff.
  - The proof is the accepted text plus ONE `refine` hole, closed by `cell_top_level_iff` on the SAME `C₂`, `S₂`, `hcomp₂`, `B₂`, `hε₂`, `hlo₂`, `hℓs`, `hshi₂`, `H₂`, `hH₂`. These were already named in the accepted proof but not exported.
  - The N1 producer is called ONCE.
- **ONE replay of the accepted `OriginalTwoHandleLower`** (`gen_overlap.py`, `build/REPLAY_DELTA.diff`).
  - The SAME composition call goes to the strengthened replay, retaining `hTop`.
  - At the terminal branch, `whole_cell_incidence` is applied to the SAME `Dtwo`, `hTop`, `a₂`/`a₃`/`Q`, `Nb` level and `Ec₂` inverse sphere law.
  - The export is `⟨Nb, pb, S, hΘ2f, Dtwo, hTop, hInc⟩`.
  - Everything else is retained: the telescope, `B₃`, the package, the old lower footprint, `Dtwo` and the final incidence.

### The gate's raw consumers

- **Frozen raw consumer.** `@exactRaw originalTwoHandleOverlapTarget_holds`.
- **`retains_original_two_handle_lower`.** The new target projects back to the previous `originalTwoHandleLowerTarget`.
- **`originalTwoHandleOverlap_consumer`.** It is spliced from the FROZEN target, adding two DERIVED conjuncts:
  - only outgoing-face cell points meet the incoming three-face;
  - the SAME whole-cell chart `Dtwo.actualCellEquiv` and the SAME `Q` agree EXACTLY on the CLOSED actual overlap of the whole two-cell with `a₃` (the cross-identification relation of a compact closed gluing).

## Probe provenance

- Thirteen development runs, all archived by the runner BEFORE running, in `build/probes/`. 4 failed and 9 exited 0. None was killed.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The inherited global zero-section singleton stays an EXPLICIT premise; root owns the Whitney branch. Geometric cancellation remains conditional on it.
- **No open-overlap equality.** The whole-cell chart and the `pb` collar are NOT claimed or assumed to agree on an OPEN overlap. Only the CLOSED overlap relation is proved.

| remaining leaf | status |
|---|---|
| suspension endpoint zero iff; cut-cell zero iff | **PROVED here** |
| whole-cell top-level preimage; whole-cell vs entire incoming three-face incidence (full original) | **PROVED here** |
| compact closed gluing of the SAME two-cell with the SAME three-face / next three-cell | OPEN (next consumer) |
| relative collar/pair correction for an OPEN overlap; lower/vertical/corner extension | OPEN |
| remote support; transfer of `cp3Target_holds`; same-`W` product | OPEN |
| N5 Whitney/DET singleton producer | OPEN (root) |
| actual cancellation, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the frozen files and builder are copied, not modified.
- No model, agent or session started.
- No account, payment, quota or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check. Ignored scope files were force-added only within this scope.
