# DS-012 ambient radialization — handoff

Task: `/Users/zeng/Lean4D-worktrees/integration/coord/tasks/DS-012-AMBIENT-RADIALIZATION.md`
(integration commit `4ba190dbbb76cfb56f942c28c62778bd961bc7a5`).

## Proof commit

`89ef25d847f8ccf732b12d4ae81a95a5b9137434` on `agent/deepseek` (the last commit touching
`research/git_deepseek/DS-012-ambient-radialization/AmbientRadial.lean`).

* source `AmbientRadial.lean` SHA256:
  `6d654115f576f28c0b11647f9bde1f58a17192629ad56ed315ebc8ba7285d53a`
* environment `coord/handoffs/DS-012-environment.json` SHA256:
  `00e8b5a571631809c7c78ad0821eae71d3f67e98eb48de8f69dc03d5c41f8881`
* author receipt of the final state: `coord/milestones/DS-012-INF3/20261018T174648Z`
  (`AUTHOR_KERNEL_PASS_PENDING_PEER`, 51 owned declarations, only
  `propext, Classical.choice, Quot.sound`; the receipt's `AllOwned.lean`/`AmbientRadial.olean`
  are the object-level evidence).

Compile command (from the worktree root):

```
python3 tools/lean_check.py --task <TASK> --environment coord/handoffs/DS-012-environment.json \
  research/git_deepseek/DS-012-ambient-radialization/AmbientRadial.lean
```

## Delivered statements (exact)

```
E4 := EuclideanSpace ℝ (Fin 4),  P0 := ({0}ᶜ : Set E4),  bound := 5/16,
posRay (x : E4) := {y : E4 | ∃ t : ℝ, 0 < t ∧ y = t • x}

exists_ambient_radialization_core (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q i) : E4)‖ < bound) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite)
```

with `[Countable ι]` (arbitrary, empty/finite/infinite all valid).

Calibrations (the same `H` mechanism, nonempty and nonvacuous):

```
calibration_fin2 :  ∃ H, (four conclusions for q2) ∧ ¬ (H (q2 0) = q2 0 ∧ H (q2 1) = q2 1)
   -- q2 0 = (3/32)e0, q2 1 = (1/32)e0 (collinear)
calibration_infinite : ∃ H, (four conclusions for qInf) ∧ ¬ (∀ n, H (qInf n) = qInf n)
   -- qInf n = (1/(16(n+1))) e0, with qInf_locallyFinite, qInf_inj, qInf_bound
```

## Proof route (all pieces compiled)

1. `exists_neighborhoods` — DS003 `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`
   on the original singleton family inside the bound;
2. `exists_ball` — elementary metric shrinking (ball avoids the origin, stays in the neighbourhood
   and the bound);
3. `exists_radial_selection` — `CountableRadialSelection.exists_disjoint_positive_stems` through an
   injection `ι ↪ ℕ` (the contract's prescribed device; unused `ℕ` indices get `univ`);
4. `exists_punctured`/`exists_moves` — `BoundedFinitePointMove.exists_move_in_open` restricted to
   `P0` (the moves fix the origin, since the balls avoid it);
5. `exists_paste` — the locally finite pasting on the disjoint closed supports (choice-based pasted
   map; support invariance; round trips; pointwise continuity with
   `ContinuousWithinAt.congr_of_eventuallyEq` on the support and the trivial within-filter on the
   open complement);
6. `finite_of_isCompact_of_locallyFinite` — the compact/ball-cover engine for the fourth conclusion
   (its statement must use explicit set-builders; `Subtype.val ⁻¹' K` causes a `whnf` blow-up).

## What is NOT done / not claimed

* **Arbitrary positive bound `R`** in the core theorem (the contract "prefers" it): the delivered
  theorem is the exact `5/16` specialization, with `bound := 5/16` as a definition.  The
  construction is uniform in `R > 0`; the generalization would rename `bound` to a parameter
  throughout and re-run `exists_neighborhoods`/`exists_ball`/the core; it was not performed.
* no integration acceptance, no peer review: the receipt status is author-side
  `AUTHOR_KERNEL_PASS_PENDING_PEER`.
* the original Freedman/Poincaré theorem is **unproved**; this module is the ambient radialization
  consumer only.

## Reused frozen sources (as prescribed by the contract)

* `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings` — `DS003CorridorsReview`,
  independently rebuilt receipt `DS-001-DS003-REVIEW/20261018T121304Z`;
* `CountableRadialSelection.exists_disjoint_positive_stems` — source commit
  `c6951702efbdedeb4e8598ec1e7dce2dbfa99618`, source SHA
  `e8e7b57d9dfca362b70bd4b75ebb5ccdb016384f7345cb0aac8c77477ff35eb2`, peer FINAL
  `bdcaa870ad1050ae7427ecbf01aa2510de13141a311f64e19b190d46e8344e04`;
* `BoundedFinitePointMove.exists_move_in_open` — root acceptance `782f2cbce089a82715df333a575efdbb23385bd2`,
  frozen peer objects `codex/research/git_codex/bounded_finite_point_move_peer/evidence/objects`.

`deps/` in the scope holds the verbatim copies used to compile those sources into the task's
objects directory (`LocallyFinitePasting` is not needed by the final route; it is kept for
reference).
