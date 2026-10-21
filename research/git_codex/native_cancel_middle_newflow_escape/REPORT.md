# Actual same-S middle finite exit — author result

Status: **AUTHOR COMPILED; scoped middle finite-exit target closed.** Human review: **NOT_REVIEWED**. The original Freedman4D goal remains **NOT_COMPLETE**. This is an author proof package, not an independent referee report.

The exact target was first frozen and actually typechecked in `NativeMiddleNewFlowEscapeTarget-001`. Its statement is unchanged. The final producer is `NativeMiddleNewFlowEscape.nativeMiddleNewFlowEscapeTarget_proof`.

## Exact output and raw input

On the original `W = CappedCylinder (U : Set P)` with its actual `fiveModel` boundary, take the original `D`, old relative flow `F`, memberships `hp/hq`, smooth `g`, positive epsilon, original chart-radius inequalities and level gap, and the SAME `C : CanonicalBufferCone D F hp hq epsilon` and `K : NativeFullCancelConsts C.data C.sigma epsilon`.

Set `CC := <C,K>`, literally `k := canonicalFieldParameters D F hp hq hg hepsilon hchart hlt CC`, and

`M := k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁`.

The theorem internally produces a genuine `Phi : Flow Real W`, actual `IsMIntegralCurve` curves for **this same `k.field`**, joint C-infinity smoothness in the actual corner models, and

`forall x in M, exists t : Real, 0 <= t and Phi t x notin M`.

There is no raw `Good`, `Boundaryless`, new-flow, uniqueness, compactness, derivative or successful-exit premise. The existing canonical cone/full constants contain the previously produced original numerical/geometric data. The theorem does not select replacement constants or a replacement field.

## Actual proof

1. `NativeMiddleNewFlowDerivatives.pushes_zero` proves that both actual chart pushes vanish on `lo₂ <= g x <= hi₁`. It uses DS185's actual support regions and original Morse normal forms at the literal canonical cutoff radii. This includes the closed endpoints.
2. `dfV_old` derives the old rate -1 from the honest original regular-flow domain: time zero of its old orbit avoids all original small critical balls. Existing native transverse identities then give `dfV_field`, `dζ_field`, and `rates` for the SAME S:
   - `g' = -1 + 2 beta`;
   - `zeta' = -2 lambda beta' • zeta`;
   - `R' = -4 lambda beta' R`, where `R = norm(zeta)^2`.
   The derivative frame uses the actual `fromTangentSpace` maps; the original q chart index remains in all coordinate types. No DS196 q-chart derivative result is used.
3. `compact_middle` derives the actual M's compactness from the original D's compact support and original negative-height condition through the existing `NativeCompactGradientSlab` producer. Canonical buffer inequalities supply the containing closed inner slab. Compact M is an output; compactness of S or a desired tube is not assumed.
4. `norm_sq_le` proves `R <= delta'^2` from membership in the actual closed flow carrier, its actual q-chart coordinate witness, and the native Morse level identity.
5. Apply the generic compact Lyapunov-pair consumer with primary R and secondary
   `L2 = (1 - 2 R / delta'^2) * g`.
   Lambda positivity and delta' nonzero are derived from the canonical parameters. The primary rate is nonpositive. Its zero set inside M lies in `R=0` or `R=delta'^2`. At the first set beta=1 and g'=+1; at the second beta=beta'=0 and g'=-1. In BOTH cases R'=0 and L2'=+1. Thus the compact invariant limit-set contradiction yields finite nonnegative exit.
6. The final raw producer internally calls the frozen actual same-field flow producer (root commit `7cac8638a4b79b50126fbe156a8dc82a5ea84bba`) with the literal CC, then instantiates the actual middle-exit theorem. No flow certificate is promoted to a new raw premise.

The separately exported `middle_exit ... CC Phi hcurve` works for **any** actual Flow of the same field. A later consumer can therefore pass the other-arm producer's literal Phi directly, without reconciling independent existential choices.

## Generic proof provenance and the one missing dependency

`FlowCompactLyapunov` explicitly credits the reference `Cancellation/Flow/CancelFlow.lean:20–88,494–643`. It ports the topological Flow/Lyapunov argument, rather than importing the reference cancellation field or its Boundaryless section. Its theorem types contain no manifold or Boundaryless input.

The existing environment had no `Mathlib.Dynamics.OmegaLimit` object. Root explicitly authorized compilation of this ONE pinned, unmodified Mathlib source if its direct imports were present. Both `Mathlib.Dynamics.Flow` and `Mathlib.Topology.Separation.Hausdorff` were already compiled. The official 435 compilation of OmegaLimit succeeded. No further dependency or old bank was recompiled. An owned shallow symlink overlay preserves existing Mathlib resolution while exposing the new object. The actual dependency receipt is named `build/Mathlib.Dynamics.json` (the wrapper's suffix behavior retained verbatim).

The pre-overlay environment was reconstructed by removing only the documented overlay addition; its hash exactly matches the target and dependency receipts. See `environment/ENVIRONMENT_HISTORY.json`. It is explicitly identified as reconstructed, not represented as a captured process snapshot. Every actual source compile has before/after source hashes, an actual pre-execution source snapshot, command/cwd, actual UTC start/finish, return code, log and object hashes.

## Actual kernel checks

| Item | Final actual receipt | Result |
|---|---|---|
| Frozen exact raw target | NativeMiddleNewFlowEscapeTarget-001 | rc0 |
| Generic compact consumer | FlowCompactLyapunov-006 | rc0, no diagnostics |
| Actual same-S derivatives | NativeMiddleNewFlowDerivatives-007 | rc0, no diagnostics |
| Actual raw producer | NativeMiddleNewFlowEscape-006 | rc0, no diagnostics |
| New owned + exact raw consumer gate | AuditMiddleNewFlowEscape-001 | rc0 |

The gate checked ALL **28** declarations owned by the four new mathematical modules, including private/generated declarations and an automatically generated congruence lemma: Target 5, generic 7, actual derivatives 9, producer 7. Each has axioms contained in `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial or implementedBy declaration. The separately typed exact raw consumer passes the same restrictions and prints the original W/fiveModel/raw-C/K type. Failed attempts, their pre-execution source snapshots and actual receipts are retained.

## Source bindings

- `AuditMiddleNewFlowEscape.lean`: `1b7fdb307aadfe9016d082b61eea37986aeabf317befa9ecc832b384201062d7`
- `FlowCompactLyapunov.lean`: `7d9259ff8a3bc14130e27910874a2660dc32d5ba634df6d23ac70677c99073ce`
- `NativeMiddleNewFlowDerivatives.lean`: `1cb4efcc2a4a8bf924f0851bcc3b648f4a87e3d0e57c359522661e17a00ef6b3`
- `NativeMiddleNewFlowEscape.lean`: `9c7c62af550a9c8e67722d61a6f69562b21697477b5dbf02f737bad7b172a671`
- `NativeMiddleNewFlowEscapeTarget.lean`: `5507f18cd67d710706662afbce5b11cff776d1cc4f4c8531343b494b6a82e978`

## Scope boundary

This proves only finite exit from the actual middle M. It does not identify the exit face, produce p-ball entry, establish all-strip escape, prove the full Good package, construct a cancelled Morse function or a product, prove DET/Whitney, or settle the original theorem. Frozen earlier sources and peers' active scopes were not edited. No Git, shared state, UI or extra model calls were used.
