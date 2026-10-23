# CL-ACTUAL-SAME-FLOW-FIVED-PULLBACK — report

- **Lane.** Claude-Q author.
  - Contract: integration `5c24db8e60199f53a5e8a1eb59f23fdb3c21c0f0` (`coord/lead/tasks/CL-ACTUAL-SAME-FLOW-FIVED-PULLBACK/TASK.md`).
  - Spec and review: codex-desk `f9d6208ca531a8e9e88f775ebe296f819708a47f` (handoff `a4b3ed5a9`), `research/git_codex/actual_model_fived_collar_review/`, read only. Its working tree is clean.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_same_flow_fived_pullback/`.
  - Consumed, not redone: the model bicollar `a2bef042a`/`8cf07b0a8` (review PASS `f9d6208ca`) and the handle square `4afc1d6c1`. All 28 freeze files re-check OK.
- **Result: BOTH frozen targets are PROVED**, std3 only.
  - `Poincare4D.ActualSameFlowFiveDPullback.sameFlowFiveDPullbackTarget`, by `Poincare4D.ActualSameFlowFiveDPullbackProof.sameFlowFiveDPullbackTarget_holds`.
  - `Poincare4D.ActualOriginalFiveDPullback.originalFiveDPullbackTarget` (the FULL original-data telescope), by `Poincare4D.ActualOriginalFiveDPullbackProof.originalFiveDPullbackTarget_holds`.
- **Commits and gate.**
  - Git ACK: `e2ec019475ede3a4ccd12f47c8716f9bbb0003ee`.
  - Freeze: `efde2c60474bf11078fba0f136600290ad96479a`.
  - Proof: `4fba70f190cca7061bcd163bb7227d236aa18e1e`.
  - **GateSameFlowFiveDPullback-001 passes: ALL58, std3, zero warnings.**

## Source / object / receipt binding

- **Targets.** Byte-identical to the integration task copies and to the review packet; both objects equal the review objects.

  | target | source sha256 | object |
  |---|---|---|
  | `SameFlowFiveDPullbackTarget.lean` | `dbbf6a40…` | `5ebf6569…` |
  | `OriginalFiveDPullbackTarget.lean` | `209d6bfa…` | `9765ad50…` |

- **Proofs.**

  | module | source sha256 | object |
  |---|---|---|
  | `SameFlowPullback.lean` | `ac99f250…` | `103a065f…` |
  | `OriginalFiveDPullback.lean` | `52d38b3b…` | `a293ddc5…` |
  | `GateSameFlowFiveDPullback.lean` | `4eb050d6…` | `59250769…` |

- **Builder.** The review's bounded builder, byte-identical (240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT review `LEAN_PATH` minus the review objects directory (777 entries). No supplier was rebuilt.

| receipt | result | peak RSS |
|---|---|---|
| `SameFlowFiveDPullbackTarget-001` (freeze) | exit 0, zero warnings | 4.44 GB |
| `OriginalFiveDPullbackTarget-001` (freeze) | exit 0, zero warnings | 4.44 GB |
| `SameFlowPullback-001` | exit 0, zero warnings | 4.44 GB |
| `OriginalFiveDPullback-001` | exit 0, zero warnings | 4.81 GB |
| **`GateSameFlowFiveDPullback-001`** | **exit 0, ALL58** (18 private or generated), std3, zero warnings | 4.67 GB |

Gate counts: `SameFlowFiveDPullbackTarget` 37, `OriginalFiveDPullbackTarget` 15, `SameFlowPullback` 3, `OriginalFiveDPullback` 1, gate 2. `collectAxioms` is transitive.

## The helper (`SameFlowPullback.lean`)

The inputs are the literal original `P`/`U`/`g`/`hg`, `RegularBand R3`, the supplied `B3`, a level `lo < s < hi`, and the already produced `a₂`, `a₃`, `Q` and `Nb`. The output is `SameFlowFootprintPullback B3 s Nb`.

1. **Model.** `modelFiveDCollarTarget_holds` is applied at the SAME `Ω₀ = Nb.modelOpen`. Both whole faces come from `Nb.model_frontier`/`Nb.model_contains`.
2. **One common time.**
   - `ε = min(ε_model, (s − lo)/2, (hi − s)/2)`, so `lo < s − ε` and `s + ε < hi`.
   - The model collar on `(−ε, ε)` is the composite of the interval inclusion (an open embedding), the model homeomorphism and `V.val` (open). It is an open embedding into `Pt`, so its range is OPEN; it is never assumed.
3. **Actual.**
   - `Ω` is pulled back by the SAME `Nb.equiv`: `x ↦ (Nb.equiv⁻¹ x).val`, an open embedding into the full level, through `Nb.modelOpen` and `Nb.actualOpen`.
   - The SAME-`B3` `flowCollar B3 s (s − ε) (s + ε)` is used at heights `s + τ`, by the time shift (an open embedding).
   - So the actual collar is EXACTLY `(τ, x) ↦ B3.flow (Nb.equiv⁻¹ x) (−τ)`. It is an open embedding into the original `CappedCylinder`, with an OPEN range (`collarOpen` is open).
4. **Package.**
   - `equiv = actualCollar⁻¹ ≫ modelCollar`, which gives the same-parameter square.
   - `actual_height`: `g = s + τ`, from `flowCollar_height`.
   - EVERY original `Q` mark: for `x` in the whole actual union, the zero-time point over `Q x` is `x` itself, by `Nb.whole_union_pointwise`. The equivalence sends it to `(Q x).val`.
   - `lower_iff`: `g ≤ s ↔ τ ≤ 0 ↔` the model lower region.
   - `actual_in_band` holds.

## The full original target (`OriginalFiveDPullback.lean`)

- **ONE verbatim replay** of the accepted `HandleSquare` construction (`4afc1d6c1`). `build/REPLAY_DELTA.diff` is the complete diff of the proof bodies; it has three hunks.
  1. `B₃` is added to the outer `refine`. It is the SAME `B₃` already obtained from `twoCriticalMarkedCompositionTarget_holds` before the N5 stage, not a fresh witness.
  2. After the SAME `hnb` (`exists_levelFaceNeighborhood` on the SAME `a₂`/`a₃`/`Q`): `obtain ⟨Nb⟩ := hnb`, then `sameFlowFiveDPullbackTarget_holds B₃ s … a₂ a₃ Q Nb`. The strict `lo₃ < s < hi₃` comes from the existing `hlo₃`/`hε₃`/`hsl'`/`hshi₃` by `linarith`.
  3. The final conjunct exports `⟨Nb, hpb⟩`.
- Everything else is unchanged and retained:
  - the original formulas;
  - `Ehκ` at ORIGINAL `κ₃`;
  - the SAME `Fh`/`hF2`;
  - the `Q` marks;
  - the isotopy `Hc`;
  - the whole attaching square and the final incidence.

### The gate's expanded raw consumers

- **`sameFlow_consumer` (generic).** For the SAME `B3`/`Nb`:
  - the open actual collar image is a FIVE-dimensional neighbourhood in `W` of EVERY point of the whole actual union;
  - `g ≤ s ↔ τ ≤ 0`;
  - the level slice `g = s` is exactly time `0`;
  - the ambient conjugation carries `g ≤ s` to the model lower region.
- **`originalFiveDPullback_consumer`.** It is spliced from the frozen original target, with only the `Nonempty` conjunct expanded. On the whole original telescope, at EVERY transverse meeting, under the explicit N5, and for the SAME internal `B₃`/`Nb`:
  - the WHOLE actual union lies in the open actual collar image;
  - EVERY `a₂ (N, y)` maps to the literal `φ2 (Ec₂ (N, y))`, and EVERY `a₃ (m, w)` to `φ3 (Ec₃ (m, ±w))`;
  - every collar point lies in the band `(lo₃, hi₃)`, with `g ≤ s ↔` the model lower region.

## Probe provenance

- Six development runs, all archived by the runner BEFORE running, in `build/probes/`. 2 failed and 4 exited 0. None was killed.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The inherited global zero-section singleton stays an EXPLICIT premise. Geometric cancellation remains conditional on it.
- **What the package is.** It is a local five-dimensional bicollar conjugacy between the actual `W` near the whole marked union and the model `Pt` near the fixed faces. Homeomorphisms only.
- **Not claimed:** the lower GLOBAL adjunction, the vertical/support squares, remote-cell protection, M3/N6 cancellation, the same-`W` product, the 4D theorem.

| remaining leaf | status |
|---|---|
| same-flow 5D pull-back of the SAME `Nb` along the SAME `B₃` (helper) | **PROVED here** |
| full original telescope exporting the SAME `B₃` and SAME `Nb` with that package | **PROVED here** |
| lower global relative adjunction; vertical/support squares | OPEN |
| remote-cell protection | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| actual cancellation, same-`W` product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the targets and builder are copied, not modified.
- No model, agent or session started.
- No account, payment or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check.
