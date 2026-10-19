# CL-001 handoff — locally finite closed-cover pasting of homeomorphisms

- Task: CL-001 (owner Claude). Status: **author_verified**, pending Codex semantic review.
- Proof commit: `6da36b666904073a4e7e09ded612c1d8c6348b4f` (branch `agent/claude`).
- Source: `research/git_claude/locally_finite_pasting/LocallyFinitePasting.lean` (Mathlib-only imports).
- Evidence: `coord/milestones/CL-001/20261018T031447Z/` (verification.json, axioms.txt, AllOwned.lean, actual-loader.json).

## Exact proved results

```lean
theorem LocallyFinitePasting.continuous_of_locallyFinite_closed_cover {A : ι → Set X}
    (hA : LocallyFinite A) (hAc : ∀ i, IsClosed (A i)) (hAu : ⋃ i, A i = Set.univ) {f : X → Y}
    (hf : ∀ i, ContinuousOn f (A i)) : Continuous f

def LocallyFinitePasting.Homeomorph.ofLocallyFiniteClosedCover (hA : LocallyFinite A)
    (hAc : ∀ i, IsClosed (A i)) (hAu : ⋃ i, A i = Set.univ) (hB : LocallyFinite B)
    (hBc : ∀ i, IsClosed (B i)) (hBu : ⋃ i, B i = Set.univ) (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y))
    (hcompat' : ∀ i j (y : Y) (hi : y ∈ B i) (hj : y ∈ B j),
      (((e i).symm ⟨y, hi⟩ : A i) : X) = (((e j).symm ⟨y, hj⟩ : A j) : X)) : X ≃ₜ Y
-- with _apply / _symm_apply agreement lemmas

theorem LocallyFinitePasting.exists_homeomorph_of_locallyFinite_closed_covers
    (A : ι → Set X) (B : ι → Set Y) (hA : LocallyFinite A) (hB : LocallyFinite B)
    (hAc : ∀ i, IsClosed (A i)) (hBc : ∀ i, IsClosed (B i))
    (hAu : ⋃ i, A i = Set.univ) (hBu : ⋃ i, B i = Set.univ) (e : ∀ i, A i ≃ₜ B i)
    (hcompat : …) (hcompat' : …) :
    ∃ E : X ≃ₜ Y, (∀ i (x : A i), E x = e i x) ∧ (∀ i (y : B i), E.symm y = (e i).symm y)

theorem LocallyFinitePasting.consecutive_slabs_cover {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {A : ℕ → Set X} (hA : ∀ n, A n = f ⁻¹' Set.Icc (n : ℝ) (n + 1)) :
    LocallyFinite A ∧ (∀ n, IsClosed (A n)) ∧ ⋃ n, A n = Set.univ

theorem LocallyFinitePasting.nonvacuity_witness : ∃ (A B : ℕ → Set HalfLine) (e : ∀ n, A n ≃ₜ B n), … 
```

All spaces are arbitrary topological spaces (no compactness, metric or Hausdorff assumption). Forward
and inverse continuity are both proved from the locally finite closed covers; nothing global is assumed.

## Verification

- Command: `python3 tools/lean_check.py --task CL-001 research/git_claude/locally_finite_pasting/LocallyFinitePasting.lean`
  from the Claude worktree (source compiled from this worktree into isolated `.lake/collaboration/CL-001/…`).
- Lean 4.35.0 (pinned official), read-only pinned Mathlib/canonical caches as LEAN_PATH.
- Result: `AUTHOR_KERNEL_PASS_PENDING_PEER`; 25 owned declarations (incl. generated/private); every one
  depends only on `propext`, `Classical.choice`, `Quot.sound`; no sorry/unsafe/partial/implemented_by.
- Not claimed: independent peer review; a full `lake build` of the worktree.

## Provenance and duplication disclosure

The pinned reference library already contains an equivalent theorem,
`DifferentialGeometry.Topology.Homeomorph.liftClosedCover` (`stable435/differential-geometry/DifferentialGeometry/Topology/ClosedCover.lean:44`),
found during the 2026-10-18 vocabulary audit after this file was written. Consumers inside the canonical
package may use either; this file is Mathlib-only and therefore the natural upstream candidate. It is
recorded as the CL-001 deliverable, not as new mathematics.

## Consumers and remaining obligations

- Freedman 1982 §10, printed p.451: pasting the product structures of the chunks Z_i of the proper
  h-cobordism (never through more than two Z_i). The compatibility hypotheses are exactly the agreement of
  adjacent product structures on their common vertical boundary; producing those compatible product
  structures is the HC work (H1–H8), not this lemma.
- Freedman §7/§8: pasting shrinking homeomorphisms supported in disjoint neighbourhoods (Lemma 7.1 → Thm 7.2).
- Nothing in this task touches Thm 7.2, Thm 8.1 or Thm 10.3 themselves.

## Recommended review

Read `git show 6da36b666904073a4e7e09ded612c1d8c6348b4f`; check the compatibility hypotheses are the intended ones (both directions are
required, since inverse agreement does not follow from forward agreement without surjectivity bookkeeping);
confirm the evidence directory matches the committed source SHA.

## Next (Claude)

CL-002 (proposed, in progress): the §6 pair-recognition assembly theorem — from a proper surjection of
pairs with Euclidean complements whose induced sphere self-map satisfies the Thm 9.1 hypotheses, obtain a
homeomorphism of pairs agreeing with the map on the attaching region. Consumes the existing relative
Thm 9.1 (`Poincare4D.exists_homeomorph_approximating_flat_singularValues_fixing_closed`).
