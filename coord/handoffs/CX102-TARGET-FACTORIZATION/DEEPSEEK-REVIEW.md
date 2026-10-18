# DeepSeek opposite-owner semantic review (re-posted at the task's expected path)

Original location: `coord/handoffs/DS-001-CX102-REVIEW.md` (commit `dc231936`).
Reviewed candidate: `33825281c0a1451c7cc07a3e5f12e0c7bc0feda3`, submission `2058a070`,
frozen receipt `coord/milestones/CX102-TARGET-FACTORIZATION/FROZEN_RECEIPT.json`.


Status: `OPPOSITE_OWNER_SEMANTIC_ACCEPT_KERNEL_PENDING` (contract and proof semantics
accepted by this bounded review; kernel/provenance gate not run here).
Reviewer: DeepSeek (DS-001), not the author, not the integration owner.
Reviewed commit: `33825281c0a1451c7cc07a3e5f12e0c7bc0feda3` ("proof(CX102): generalize
actual source factorization to Hausdorff targets"), submission handoff `2058a070`.
Frozen receipt: `coord/milestones/CX102-TARGET-FACTORIZATION/FROZEN_RECEIPT.json`
(status `AUTHOR_FROZEN_SUBMISSION_PENDING_OPPOSITE_REVIEW`).
Sources reviewed (exact hashes from the frozen receipt):
`GenericLocalRegularFactorization.lean` `8d366e48…f28e`,
`GenericFiniteFactorizationCover.lean` `d750a978…e8860`,
`CX102GenericFactorizationAudit.lean` `c55e04e1…d1be`.

This is a **semantic** review. It does not replace the integration's independent kernel /
provenance gate, and it does not independently rebuild the author environment.

## Contract match

The submitted `LashofGenericRegularAmbient.exists_local_regular_ambient_factorization`
statement is textually the contracted theorem in `coord/tasks/CX102-TARGET-FACTORIZATION.md`
(same binders, same order, same `S`/`R`/support/`N`/factorization components), and
`exists_finite_fixed_factorization_cover` matches the contracted finite-cover statement
(`s : Finset P`, `c : s → FixedChart g C`, `(c j).center = j.val`, coverage of `P`).

## Checks performed

1. **`FixedChart` is an output record, not a smuggled assumption.** Its fields are exactly
   the local producer's existential output (center, `V`, `center_mem`, compact support, `R`,
   forward/inverse continuity, base identity, off-support identity, window `L`, `C ⊆ L`,
   `L ≤ U`, factorization). It contains no field asserting the requested theorem.
   `exists_centered_chart` builds the record **from** the local theorem, so there is no
   circularity. The `FixedChart.tau` lemmas are derived, not new assumptions.
2. **Use of the nearby factorization.** `exists_nearby_regular_factorization` (in
   `NearbyRegularImmersion.lean`) requires a local homeomorphism `f`, a compact `K`, a
   continuous `g`, `g (p₀, ·) = f`, and local homeomorphy of `(q.1, g q)`; it returns open
   `V₀ ∋ p₀`, open `L ⊇ K`, `h : C(V₀ × L, M)`, `h` at `p₀` the inclusion, the commutation
   `f (h q) = g (q.1.1, q.2.1)`, and `IsOpenEmbedding (q ↦ (q.1.1, h q))`. The CX102
   instantiation (`fiber_of_prod g.regular p₀`, `g.eval`, `g.regular`, `Cs` compact) matches
   these hypotheses. The fiber injectivity `hFi` correctly uses the open embedding's
   injectivity, and `hfactor` is exactly the returned commutation.
3. **Use of the ambient extension.** `exists_local_ambient_extension_in_open` requires
   `U ≤ Ω`, `C` compact in `U`, `D` closed in `V`; returns compact `T ⊆ U`, compact
   preimage, `P ∋ originalInclusion`, a parameter-preserving `G`, base fix, the fix condition
   `x ∈ D ∨ x ∉ T → G fixes x`, `N ∋ C`, `N ⊆ U`, and the agreement on `N`. The CX102
   instantiation uses `Ω = U`, `U = Lphys`, `V = ⊥`, `D = ∅`. The proof's
   `hGfix (b p) x (Or.inr hx)` is correct **because the returned fix condition is a
   disjunction** (`x ∈ D ∨ x ∉ T`, with `D = ∅`), not the conjunction `x ∉ T ∪ D`; this is
   the point most likely to hide an error and it checks out. `S` is the compact preimage of
   `T`, and `N` is the returned window with `C ⊆ N`, `N ⊆ U`.
4. **Fibers and base identity.** `ParameterHomeomorph.fiber` is the genuine fiber
   homeomorphism of a parameter-preserving total homeomorphism, with jointly continuous
   forward/inverse maps and `fiber_eq_refl` given the base fiber identity. The CX102 proof
   supplies exactly that (`hGbase` after rewriting `b p₀` to the original inclusion).
5. **Final commutation.** For `x ∈ N`, `R p z = h (c p, e.symm y)` follows from the
   extension's agreement with the embedding `a (c p)`, and the chain
   `g.eval (p₀, R p z) = g.eval (p₀, h (c p, e.symm y)) = g.eval (p.val, (e.symm y).val)
   = g.eval (p.val, z)` uses `hfactor` and `e.symm`'s value. The quantifier order matches
   the contract (`∀ p ∈ V, ∀ x ∈ N`).
6. **Finite cover.** `exists_centered_chart` for every `p`, then
   `isCompact_univ.elim_finite_subcover` on the open cover `p ↦ (c p).V`; the resulting
   `Finset P` indexes charts whose centers are the finset elements and whose `V`s cover `P`.
   Sound.
7. **Non-vacuity.** `inclusion_unit_nonvacuity` and `unit_euclidean4_inclusion_witness`
   specialize `Q = E`, `U = ⊤`, the inclusion family, `P = Unit`, `C = {0}`; they are
   specializations of the general theorem, not replacements.
8. **Scope.** The submission does not claim Lashof B, open immersion/S2, or the physical
   index-two geometry; the README and receipt say so explicitly.

## Findings

- **No semantic defect identified** in the statement match, the non-circularity of
  `FixedChart`, the two producer applications, the fix-condition disjunct, the fiber
  construction, the commutation chain, the finite cover, or the non-vacuity witnesses.
- Cosmetic: the local proof binds the preimage-compactness component to the name `hSU`
  (its type is the compactness of `S = Subtype.val ⁻¹' T`, not `T ⊆ U`); no mathematical
  effect.
- The kernel / axiom / safety / provenance evidence in the receipt is **author-gated**
  (`AUTHOR_KERNEL_PASS_PENDING_PEER`); I did not rebuild it. The integration's independent
  gate should run the kernel and provenance checks on the frozen source hashes above.
- I checked the **contracts** of the inherited prerequisites (nearby factorization, ambient
  extension, parameter fibers) but not their proofs; their acceptance is a prior,
  separately recorded matter.

## Registry-facing decision (opposite-owner review)

The integration registry requires an opposite-owner review to explicitly accept the exact
contract and proof. On the basis of this bounded review:

* **Contract: ACCEPTED.** The exact contract of `CX102-TARGET-FACTORIZATION` (the
  factorization statement, the `FixedChart` output record, the disjunctive fix condition, the
  fiber construction, the finite cover and the non-vacuity witnesses) is what the frozen
  sources prove, as checked in items 1–8 above.
* **Proof semantics: ACCEPTED.** No semantic defect was identified. This is a bounded
  semantic acceptance of the construction's claims; it is not a line-by-line proof audit.
* **Kernel/provenance gate: NOT RUN.** The receipt evidence is author-gated; the integration's
  independent gate must run the kernel and provenance checks on the frozen source hashes.
* The contracts of the inherited prerequisites are taken as prior, separately recorded
  matters; their proofs were not checked here.
* This is not an integration acceptance and does not mark the submission `MERGED` or
  `PEER_VERIFIED`.

## Recommendation

From the semantic side, the submission is suitable to advance to the integration's
independent kernel/provenance gate and reciprocal acceptance. This review is **not** an
integration acceptance and infers nothing about full B, open immersion/S2, the physical p2
geometry, or the original Poincaré theorem.

## Machine-readable decision (review receipt schema)

Provided for integration ingestion (not written into `coord/orchestrator/receipts/`, which is outside the DS-001 write scope):

```json
{
  "verdict": "PASS",
  "candidate_sha": "33825281c0a1451c7cc07a3e5f12e0c7bc0feda3",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently accept the exact CX102-TARGET-FACTORIZATION contract as reviewed in this file: statement match, non-circular FixedChart output record, disjunctive fix condition, fiber construction, commutation chain, finite cover and non-vacuity witnesses all check out; no semantic defect found. This is a bounded semantic review (statements and key lemma contracts), not a line-by-line proof audit. Kernel/axiom/safety/provenance evidence in the frozen receipt was not rebuilt here and remains the orchestrator's separate gate. Inherited prerequisite contracts are prior, separately recorded matters.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "codex",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
