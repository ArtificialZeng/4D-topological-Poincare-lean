# PROOF_DAG — §10 H6 one chunk, finite iteration, H6→H7

**The original theorem is INCOMPLETE.** Status words: PROVED (official receipt in this scope), OPEN (frozen
statement, no proof), DESIGN-OPEN (the statement itself still needs geometry that is not written down).
Sizes: S ≤ 300, M ≤ 1500 substantive Lean lines, L beyond. "Weaker prover" means: can be given to a weaker
prover from the statement written here, with no new definitions to invent.

RC/MW/LB/RI live in another overlay family and cannot be imported here. Their names below are references for
method and for a later binding bridge, not dependencies of any compiled module in this scope.

```
H6 one chunk  = oneChunkTarget I i
 ├─ E  oneChunkExchangeTarget I i            OPEN PORT, depends on H1–H5
 │    ├─ E1 certificate of the exchanged carrier
 │    ├─ E2 relative 2/3 presentation on a lower collar
 │    ├─ N1 tube-level crossing from the action's delta
 │    ├─ E3 side untouched by the exchange
 │    └─ E4 K-component two-handles
 └─ C  oneChunkProductTarget I i             OPEN, independent of H1–H5
      ├─ C0 oneChunkProduct_of_cancellation  PROVED
      └─ cancellationProductTarget           OPEN
           ├─ C1 pair is the abstract glued pair
           ├─ C2 glued pair is a standard lens
           ├─ C3 foot region has open interior in the lower face
           ├─ C4 absorb lenses into the collar
           └─ C5 marking
H6 finite     = finiteChunksTarget I
 ├─ F1 finiteChunks_of_oneChunk              PROVED (conditional on C)
 └─ F2 SharedSeams for actual chunks         DESIGN-OPEN, depends on H2
H6→H7         = h6ToH7Target I
 ├─ T0 chunkTrajectoryBridgeTarget_holds, h6ToH7Target_holds   PROVED
 └─ T1 Itinerary for the actual chunks       DESIGN-OPEN, depends on H1, H2
      ├─ T1a face incidence and continuation
      ├─ T1b bottom marks
      ├─ T1c interval normalization
      ├─ T1d agreement on shared sides
      ├─ T1e uniqueness of trajectories
      └─ T2  cover and local finiteness
```

## Branch C — topological cancellation (does not depend on H1–H5)

Input throughout: `Z : RelTriad U`, `c : TopCertificate Z`, `D : CancellingPresentation Z`.

| Leaf | Statement | Existing lemmas | Size | Weaker prover |
|---|---|---|---|---|
| C0 | `cancellationProductTarget → oneChunkProductTarget I i` | `oneChunkProduct_of_cancellation` (this scope, PROVED) | done | — |
| C1 | For each `k`, the set `range (cell2 (matching k,·)) ∪ range (cell3 (k,·))` is homeomorphic to the quotient of `Handle 2 ⊔ Handle 3` by `(sphereDisk (across k c), a) ~ (c, sphereDisk (along k a))`, compatibly with both cell maps; pairs for different `k` are disjoint; a pair meets `range baseMap` exactly in its feet. | Uses `cell2_embedding`, `cell3_embedding`, `crossing`, `crossing_only`, `cell2_base`, `cell3_base`, `foot2`, `foot3`. Pattern: `CompactTriadInterface.RelativeLayer.quotient`; RC's `Φ` adjunction squares. | S–M | Yes. Point-set only: compact Hausdorff quotients. |
| C2 | The glued pair of C1, with `E` = (foot of the two-handle) ∪ (foot of the three-handle minus the open crossing box), is homeomorphic rel `E` to a lens `{(x,u) : x ∈ E, 0 ≤ u ≤ τ x}`, with `τ` continuous, zero exactly on the frontier of `E`, and the rest of the pair's boundary going to the graph of `τ`. | Reference only: RC `Geometric23Cancellation` (`StandardPair`, `ReferencePair.φ2/φ3`), MW `movedWholeThreeHandleTarget_holds`, LB `pairLowerBlockTarget_holds`. They do this for original Morse cells with explicit normal forms. | L | No. Needs an explicit model homeomorphism of `D²×D³ ∪ D³×D²`. The tameness fields `acrossCo`, `alongCo` remove the need for a Schoenflies theorem; coning then suffices. A strong prover should write the model once. |
| C3 | The image in `Z.lower` of the interior of `E` is open in `Z.lower`. | `c.lower_manifold` plus invariance of domain in dimension 4. Mathlib has no invariance of domain. The project library mentions it (`DumbbellBoundary`, `AmbientCapCharts` in `stable435`); availability in this overlay was NOT checked. | L if invariance of domain must be proved; S if it can be imported | No. Alternative: a revision adding extended attaching tubes as hypotheses makes C3 elementary; see Risks. |
| C4 | Given disjoint closed `E_k ⊆ Z.lower` off the side and `τ_k` as in C2–C3: `range baseMap ∪ lenses ≃ₜ range baseMap`, identity off the collar lines over `⋃ E_k`, identity on the lower face and on the side, taking the new top to `baseMap '' {t = 1}`. | Fibrewise affine rescale `[0,1+τ] → [0,1]`. Pattern: RC's deep-threshold clause; RI `replacementLowerIdentificationTarget_holds`; `Itinerary.complete` in this scope for the interval arithmetic. | M | Yes, from this statement. |
| C5 | Compose C1–C4 with `baseMap⁻¹`: the three clauses of `TriadProduct` (`lower` from `base_lower`, `upper` from `upper_eq`, `side` from `base_side`). | `TriadProduct` (R1), `base_side_iff`. | S–M | Yes. |
| C6 (optional route) | For a pair that has original Morse provenance, obtain C2–C4 from RC's `C : SublevelSpace g (c₃ + b/4) ≃ₜ C₂.lowerSet`. Needs two additions RC does not state: top level goes to top level, and the side is fixed pointwise. | RC `relativeCancellationAssemblyTarget_holds`; RI; LB. | L | No. Also depends on H2–H5 for the relative Morse data, so it is not a route to the unconditional C. |

## Branch E — the exchanged chunk exists and is certified (depends on H1–H5)

`oneChunkExchangeTarget I i` is not derivable from the R3 records alone. `BlueprintR3` puts no handle structure on
`z i`, and `RemainingGeometryR3.exchange_geometry` is uninterpreted. Each leaf names what must be supplied upstream.

| Leaf | Statement | Existing lemmas | Depends on | Size | Weaker prover |
|---|---|---|---|---|---|
| E1 | `TopCertificate` for the carrier `exchangedCarrier (z i) (removed i) (added i)`. Inputs needed: `z i` is a compact smooth triad with collars; each moved trace is a flat topological handle (image of a characteristic cell under the ambient homeomorphism `Bmove · 1`); removed traces meet `z i` in a collared part of its boundary. | `AmbientIsotopyR2` (homeomorphisms of `W U`), `BlueprintR3.BhandleTrace`, `characteristic_trace_nonemptyR3`; the one-triad contract R3 for the pre-move triad (reviewed MAJOR for §10 readiness, no bridge yet). | H2 (repaired triad for `z i`), H4, H5 | L | No |
| E2 | A `CancellingPresentation` whose three-handles are X_i's and whose two-handles are the augmented A collection. Needs relative Morse data on X_i and the slide-under of p.446 F:3712–3719. | `PresentationExportR3`, `PassNormalization.matching`; original attachments `CommonFiniteData.*` (all strata, not relative). | H2, H3c | L | No. DESIGN-OPEN. |
| N1 | From `I.delta` (sphere level) to `crossing`, `crossing_only` (tube level). Needs: the action is the identity near each kept point (not a field of `WhitneyActionR3`), smooth transversality there, and a push-off of each attaching tube from the unmatched two-handles. | `WhitneyActionR3.delta`, `StandardTransversePointR2`, `PostPassConfiguration.standard`; RC's hypothesis "a neighbourhood of the kept meeting point is fixed". | H3d, H5 | M–L | Only the push-off part, once the first two inputs are stated. |
| E3 | `side_eq`, `side_chart_eq`: the exchange does not touch the vertical side. | `WhitneyActionR3.Bboundary`, `Xboundary`. | H2 (Diagram 10.6, missing from the text) | S after design | DESIGN-OPEN |
| E4 | For K-component indices, an embedded belt sphere through the kept point. R3's carriers there are immersed complexes. | `KFamilyR2`, `XSystemR2.ascendingCarrier`. | H3a, H5 | L | No. DESIGN-OPEN. |

## Branch F — finite iteration

| Leaf | Statement | Existing lemmas | Size | Weaker prover |
|---|---|---|---|---|
| F1 | `(∀ i, oneChunkProductTarget I i) → finiteChunksTarget I` | `finiteChunks_of_oneChunk` (PROVED); `added_eq_removed_succ` (PROVED, the exchange seam) | done | — |
| F2 | `SharedSeams` for the actual consecutive chunks: face incidence and equal side coordinates on shared side parts. | Spec 0–2. Depends on H2. | DESIGN-OPEN | No |

## Branch T — trajectories

| Leaf | Statement | Existing lemmas | Depends on | Size | Weaker prover |
|---|---|---|---|---|---|
| T0 | `chunkTrajectoryBridgeTarget`, `h6ToH7Target I` | `chunkTrajectoryBridgeTarget_holds`, `h6ToH7Target_holds`, with `Itinerary.mark_overlap`, `.mark_bottom`, `.complete`, `.finite_over_compact`, `.blockCharts` (all PROVED here). Downstream: BG `compactBlockStageTarget_holds`, `stage_marked`; PE; `H7_to_H8R3`. | — | done | — |
| T1a | `faces`, `continuation` clause on incidence, `bottom_cover`, `forward`, `backward`. | Spec 0 F:3608; `CertifiedChunks.cover`. | H2 | DESIGN-OPEN | No |
| T1b | `base`: bottom⁻¹ on rooted lines, transported through one upper face otherwise; `rooted`, `start_zero`. | `ProperCobordism.bottom` is an embedding; `TriadProduct.upper`. | T1a | S | Yes, after T1a |
| T1c | `start`, `stop` continuous with `window`, `two_legs`, and time continuity across faces. A switch function on the bottom, positive on first legs and equal to 1 on single-chunk lines. | Mathlib `exists_continuous_forall_mem_convex_of_local`, Tietze. | T1a | M | Partly. The itinerary changes are the hard cases. |
| T1d | `side_agree` after normalization. On a partially shared side two chunk products give two parametrizations of one line; they must be reconciled inside the windows, since the products are fixed on sides. | — | H2, T1c | M–L | No |
| T1e | `unique`. | — | H2 (Diagram 10.6) | DESIGN-OPEN | No |
| T2 | `cover`, `locallyFinite` for all exchanged chunks. | `ImprovedEnds.cofinal`, `WhitneyActionR3.local_supports`. | H1, H2 | S–M | Yes, once the chunk family is fixed |

The bridge gives one `H7TargetR3 R`. The terminal needs `OwnRealizationBlockCharts`, that is H1–H6 and T1 for every
realization. Nothing in this scope supplies that.

## What depends on H1–H5, in one place

- Independent of H1–H5: all of branch C, F1, T0.
- Depends on H1–H5: all of branch E, F2, T1, T2.

## Risks in the frozen statements

1. **C3 needs invariance of domain.** The frozen `cancellationProductTarget` is true as stated, by the manifold
   certificate, but its proof passes through a theorem Mathlib does not have. A revision that adds "each attaching
   tube extends to a larger tube" to `CancellingPresentation` would remove this. It was not added because the
   present form is the weaker hypothesis and I did not want to guess the producer's tube data.
2. **`unique` is global.** See SPEC §7. If Diagram 10.6 gives a clean two-layer incidence, T1e should be replaced
   by local laws and proved.
3. **`side_eq` is an unverified reading of the source** (SPEC §4).
4. **`cancellationProductTarget` has not been proved or machine-checked for a nonempty handle family.** The only
   instance has zero handles. Its truth rests on the argument in SPEC §3 and leaves C1–C5.
