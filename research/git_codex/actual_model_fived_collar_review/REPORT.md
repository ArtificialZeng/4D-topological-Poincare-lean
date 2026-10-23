# Bounded independent review: literal model five-dimensional bicollar

Verdict: **PASS for the frozen MODEL bicollar scope**, not actual-W cancellation.
Reviewed proof a2bef042a4ec6e53ff6453c87e3193bc6c18875b and handoff 8cf07b0a8.
Reviewer Codex, who did not author this Claude-Q package. No supplier or proof-bank recompilation was performed. Only the NEW successor specifications below were compiled; their compilation does not prove their propositions.

## What was actually read

Claude-Q `actual_model_fived_collar/source/ModelFiveDCollarTarget.lean`, `ModelFiveDCollar.lean`, `GateModelFiveDCollar.lean`, and the actual MobiusCollar flow, time function/scaling, frontier, face-coverage and bicollar construction. Direct definitions were checked in `geometric_23_cancellation/source/StandardPairModelTarget.lean:36-49`, `actual_reference_marked_face_union/source/OriginalReferenceAdjunctionTarget.lean:33-41`, and `actual_open_collared_footprint/source/OriginalCollaredFootprintTarget.lean:35-61` / `CollarCore.lean:44-50`.

For the next consumer, read `actual_original_radius_handle_square/source/OriginalCollaredHandleSquareTarget.lean` and the actual witness acquisition, B3 collar construction and Nb construction in `HandleSquare.lean`, plus `actual_regular_collar_isotopy_extension/source/Collar.lean:247-337`.

## Checked semantic interfaces

| Interface | Finding and exact evidence |
|---|---|
| Dimension and literal sets | PASS. `StandardPair.Pt = (E2 × E2) × ℝ`, E2 = EuclideanSpace R (Fin 2). Model lower region is the actual `slab Base ∪ H2`; H2 retains `t≥0, 1≤norm(a)+t≤2, norm(c)≤2−t/2`. This is not a 3D rim collar into the 4D frontier. |
| Full faces | PASS. ReferenceOutgoingFace is the WHOLE `ClosedCell 2 × CellBoundary 3`, incoming is WHOLE `CellBoundary 3 × ClosedCell 2`; both ranges are in referenceMarkedFaces. `faces_box1` at MobiusCollar:603 treats both full domains, including normal rims. `exists_bicollar` retains both complete ranges when intersecting Ω0 with box1. |
| Frozen target | PASS. Reviewed target bytes equal the integration frozen target, hash 562fe2cb037923ac0b687ab47c4c35bdcb397471f3862995611e2605f1870780. `modelFiveDCollarTarget_holds` is supplied directly by `exists_bicollar`, whose modelFrontier/modelFaces definitions agree literally. No new collar/local-flatness input appears. |
| Flow and frontier | PASS within explicit domains. `flow_comp` (:146) gives the real formula's group law; `mem_S_iff` (:279) requires −1≤t≤3; `TT_flow` (:425) carries its multiplier/time/denominator bounds. `frontier_TT` (:555) and `mem_frontier_of_TT` (:568) respect those domains; the latter uses the real flow as an immediate escape curve. No unqualified global TT/frontier equivalence is used. |
| Open image / inverse | PASS. `exists_bicollar` (:622) constructs V at :650 as an open subset of Pt via the continuous-on preimage on box2. C at :715 has an explicit inverse `(TT(y)−1, flow(TT(y)^−1,y))`; actual forward/backward/domain proofs establish the homeomorphism. Thus V is five-dimensional ambient-open, not only relatively open in the frontier. |
| Two sides and zero marks | PASS. C(0,x)=x literally and `C(τ,x)∈slab Base∪H2 ↔ τ≤0` for every collar parameter. The gate's raw consumer gives an ambient neighborhood at every marked point and forces a frontier point in V to have τ=0. |
| Proof dependencies | Existing GateModelFiveDCollar-001 has exit0, COUNT112, standard-three transitive axioms, zero warnings, and rejects owned axioms/unsafe/partial/implementedBy. Its four explicit axiom queries include main, exists_bicollar, TT_flow and flow_comp. Source/snapshot/commit/log/object bytes for all four official module receipts were checked. No fresh full-bank gate was run. |

No substantive defect was found in this bounded scope. This is not an independent rereading of every elementary arithmetic lemma, the entire prior handle bank, or a certification of a correspondence to the full Freedman theorem. Failed development probes remain historical and do not appear as accepted final proofs.

## A real witness-export issue in the next assembly

`HandleSquare.lean:62` obtains the actual R3 and **B3** from `twoCriticalMarkedCompositionTarget_holds`. At :173 it uses this same B3 in `flowCollar`; `flowCollar_height` fixes the sign: `flow(x,s−h)` has g-value h. At :332 it obtains the actual Nb from `exists_levelFaceNeighborhood`, on the SAME a2/a3/Q.

The proved `originalCollaredHandleSquareTarget` currently exports R3 and hs, but NOT B3; Nb is exported only under Nonempty. Therefore one cannot blindly destruct that finished theorem and claim a subsequently chosen B3 is the B3 used in its proof. The new original target exports B3 explicitly before the N5-dependent outputs and strengthens the very same Nb output. Its proof must replay the existing construction with the original internal B3/Nb witnesses retained. This is a successor obligation, not a flaw in what the old theorem actually states.

## Exact next specifications, compiled only

- `source/SameFlowFiveDPullbackTarget.lean`: output structure `Poincare4D.ActualSameFlowFiveDPullback.SameFlowFootprintPullback B3 s Nb` and unproved helper target `sameFlowFiveDPullbackTarget`. Literal original CappedCylinder, regular-band flow and given Nb are retained. It supplies both ambient-open collars, identical parameter square, whole Q markings, actual g=s+τ, and g≤s iff the model lower region. Its actual collar formula is exactly `B3.dynamics.flow (Nb.equiv.symm ...).val.val (−τ)`.
- `source/OriginalFiveDPullbackTarget.lean`: `Poincare4D.ActualOriginalFiveDPullback.originalFiveDPullbackTarget`. Mechanical strengthening of the FULL previous HandleSquare telescope: all original inputs and outputs retained; add B3 to output, strengthen Nonempty Nb to ∃ SAME Nb with the pullback output. No N5/collar/product/cancellation premise is added. The pre-existing explicit N5 singleton premise is still present.
- Both Target001 builds exit0, zero warnings, official Lean4.35 bounded builder. **No theorem proves either successor target in this review scope.** Claude owns the implementation.

## What remains beyond this target

1. The actual-W pullback above is OPEN until Claude proves both helper and full original target; mere helper completion cannot close the original task.
2. A local lower-side membership equivalence is not the global relative lower sublevel square of the handle adjunction. Extension/gluing to that lower pair remains OPEN.
3. The actual vertical boundary/support square and protection of remote cells remain OPEN. The new collar package contains no remote-protection claim.
4. N5, the global singleton geometric incidence supplied by Whitney/DET, remains an explicit inherited premise. Its proof is elsewhere and not supplied by the model collar.
5. Actual cancellation, same-W product, embedded Whitney/DET, infinite Casson standardness and full Poincare completion do not follow from this package alone.
