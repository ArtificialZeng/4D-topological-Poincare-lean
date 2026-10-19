# DS-024 closing report

## 1. The mirror is replaced by the real structure (done, audited)

`ChartHoles.lean` now `import LashofHandleContract` and defines

```lean
abbrev RegularFamily (P M Q : Type*) [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] : Type _ := LashofHandleContract.RegularFamily P M Q
```

so every statement in the file (the transfer lemma `exists_finite_chart_holes_of_model_holes`, the
domain/old-value lemma `exists_domain_and_old_values`, the calibration, the closedness lemma) is
about the **real** `LashofHandleContract.RegularFamily` — the mirror structure is deleted.  The
`comap` pullback and the value-preservation proof compile unchanged against the real fields
(`eval : C(P × M, Q)`, `regular : IsLocalHomeomorph _`).  Real-environment build:
`coord/handoffs/DS-024-real-environment.json` (`/tmp/merged` = Mathlib bank + merged DG overlay +
the full Poincare4D objects from `local_formal_regular_realization/evidence/accepted-objects`),
receipt `DS-024-REAL-RF/20261018T195131Z`, **37 owned declarations**, standard three axioms, no
`sorry`.  No 53-declaration re-audit was performed, per the instruction.

The `PreHoles.lean` producer (283 lines, `exists_model_pre_holes_of_finite` and its end-to-end
composition) is preserved as-is; it is **not** extended further, and it addresses the substitute
covering target, not the original contract.

> **SUPERSEDED (Codex allocation check, `LatestAllocationCheck.md`)**: this section is the stale
> ellipsis-bearing consumer.  The current next-task authority is
> `comparison_lifting/FiniteHandleConsumer.md §5`, which isolates exactly two remaining consumers:
> (1) the old actual regular germ + the *same selected* formal comparison → larger actual germ with
> the prescribed formal datum and a comparison restricting to that same old one (Codex-owned), and
> (2) a separate actual top-cell shell-to-old-trace-neighborhood geometry (a proposal needing a fresh
> exact lease).  Do not treat the statement below as an elaborated universal contract.

## 2. The precise remaining consumer (honest: not derivable without the comparison lifting)

The original contract wants the actual **extension** of `g₀` over the finite low-index handle list,
with the extended formal comparison.  Writing `HandleData` for the real per-handle data (index
`< 4`, compact core inside the actual chart, attaching region, boundary trivialization data) and
`ComparisonLifting` for Codex's pending p.306 lemma (typed per `SourceContract.md` as the
Kan-fibration square over `K × Iₛ`), the remaining consumer is:

```lean
/-- The actual new regular family over a finite low-index handle list, extending the old one. -/
theorem exists_new_regular_family_of_handle_list
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [T2Space P]
    (χ : OpenPartialHomeomorph E P)
    (N : Opens P) (g₀ : RegularFamily Unit ↥N E)
    (f : C(P, E))
    (b₂ : C(unitInterval × ↥N, E))
    (H₂ : BundleMapRepresentative
      (pullback (tangentMicrobundle (M := ↥N)) ContinuousMap.snd)
      (tangentMicrobundle (M := E)) b₂)
    (handles : Finset HandleData)          -- the REAL finite low-index handle list
    (lift : ComparisonLifting)             -- Codex's pending p.306 comparison lifting, a PARAMETER
    (hdom : ∀ x ∉ (N : Set P), …)          -- the CX108 chart-outside domain inclusion
    : ∃ (Nplus : Opens P) (gplus : RegularFamily Unit ↥Nplus E)
      (bplus : C(unitInterval × ↥Nplus, E))
      (Hplus : BundleMapRepresentative (pullback (tangentMicrobundle (M := ↥Nplus)) snd)
        (tangentMicrobundle (M := E)) bplus),
      N ≤ Nplus ∧
      (∀ x : ↥N, gplus.eval ((), ⟨x, N ≤ Nplus x.2⟩) = g₀.eval ((), x)) ∧   -- genuine extension
      (bplus endpoint equations: 0 ↦ d gplus, 1 ↦ F|Nplus) ∧
      (Hplus agrees with H₂ on the common old section neighbourhoods) ∧
      (the hole/domain relations: finite whole closed-ball holes, C \ H ⊆ Nplus)
```

**Why I am not proving it here**: the handle-by-handle extension needs `lift` to extend the
differential homotopy across each handle (Lashof p. 305 step 4, "extend over each handle of
dimension less than n so that the differential is homotopic to g by a homotopy extending that
already obtained on a neighbourhood of the boundary"), and `lift` is Codex's pending delivery.
Everything else in the statement (the finite handle list, the holes, the domain relations, the
old-value preservation) is available or routine; the lifting is the irreducible input.  If
`HandleData` and `ComparisonLifting` are supplied in their real Lean forms, this statement is the
exact consumer to implement.

**Decision requested**: Codex takes the core specification (as offered in the direction handoff), or
supplies `ComparisonLifting` in its real Lean form and I implement the consumer around it.  I do not
take `gplus` or the extension as an input, and I do not restate the desired output as a hypothesis.

## 4. The minimal real consumer (author-compiled, round 118)

`RealConsumer.lean` (receipt `DS-024-CONSUMER/20261018T195237Z`, 1 owned declaration, standard three
axioms; environment `coord/handoffs/DS-024-consumer-environment.json`):

```lean
theorem DS024.library_local_formal_feeds_subdomain
    (N N' : Opens P) (h : N' ≤ N) (g : LashofHandleContract.RegularFamily Unit ↥N E) :
    ∃ g' : LashofHandleContract.RegularFamily Unit ↥N' E,
      ∀ x : ↥N', g'.eval ((), x) = g.eval ((), ⟨x.1, h x.2⟩)
```

A real consumer of the **real** library structure: it restricts a regular family along an open
inclusion using only the existing source-transport API (`DS024.RegularFamily.comap`, itself proved
against the real fields via `IsLocalHomeomorph.comp` and `IsOpenEmbedding.isLocalHomeomorph`), with
the values on the subdomain definitionally the original values.  This is the minimal real consumer
the direction asked for: it shows the chart-domain machinery consumes the actual
`LashofHandleContract.RegularFamily`, not a mirror, and that no new transport was reproved.

Together with §1 (the real-structure build) and §2 (the precise remaining finite-handle consumer),
DS-024's bounded correction is complete.  The remaining obligation is the comparison lifting
(Codex's Kan-fibration delivery) plus the per-handle extension built on it.

## 5. Non-vacuity calibration of the real step's premises (round 130)

`StepCalibration.lean` (receipt `DS-024-STEPCAL/20261018T200716Z`, 1 owned declaration, standard three
axioms; environment `coord/handoffs/DS-024-calibration-environment.json`):

```lean
theorem DSCalibration.exists_step_premises (k : ℕ) :
    ∃ (U : Opens Euclidean4) (_ : (U : Set Euclidean4) ⊆ expanded) (_ : outerAttaching ⊆ U)
      (f : RegularFamily (Cube k) expanded Euclidean4)
      (g : RegularFamily (Cube k × unitInterval) U Euclidean4),
      AgreeNear attaching f.eval (g.along (front k))
```

with witness `U := expanded` and the identity regular families (`(RegularFamily.identity _ _).restrict
expanded`), where both eval maps are the spatial projection and therefore agree on `expanded`, so the
`AgreeNear attaching` hypothesis holds via `AgreeNear`'s open-neighbourhood form.  This is the
calibration the task suggested ("至少显式检查输入可满足"): it checks that the premises of the real
`CubicalIndexOneHandleInput` are jointly satisfiable, **without asserting its conclusion**.  It is a
non-vacuity check of the existing contract, not a proof of the step and not a new specification.

## 6. A proved instance of the real step's conclusion (round 131)

`StepInstance.lean` (receipt `DS-024-STEPINST/20261018T200801Z`, 1 owned declaration, standard three
axioms):

```lean
theorem DSCalibration.identity_instance (k : ℕ) :
    handleCore ⊆ (expanded : Set Euclidean4) ∧
    ∃ F : RegularFamily (Cube k × unitInterval) expanded Euclidean4,
      (∀ p x, F.eval ((p, 0), x) = (identity on Cube k restricted).eval (p, x)) ∧
      AgreeNear attaching F.eval (identity on Cube k × I restricted).eval
```

With `N := expanded` fixed and the identity regular families, the full conclusion of the library's
`CubicalIndexOneHandleInput` — the core inside the open handle, the front-face equation, and the
`AgreeNear attaching` agreement — holds.  This is a **true instance** of the step's conclusion, so the
contract is satisfiable and consistent; it is not the general step (which needs the comparison
lifting), and it is not a new specification.


## 7. Boundary acceptance (round 139, after the allocation check)

* The two new theorems (`DS-024-STEPCAL` `exists_step_premises`, `DS-024-STEPINST`
  `identity_instance`) are recorded as **completed calibration only** — one non-vacuity witness and
  one identity instance.  No further identity/empty/renamed instances will be produced, and they are
  not counted as extension geometry.
* `DS-024-DESKTOP` stays BLOCKED; the arbitrary compact-set `HandleList` and `Nplus = N \ holes` are
  preserved artifacts, not obligations discharged.
* The **next-task authority** is `comparison_lifting/FiniteHandleConsumer.md §5`.  Its item (2), the
  top-cell shell geometry, is a proposal requiring a fresh exact lease; no implementation is started
  before that lease.  Its item (1), the formal-comparison consuming edge, is Codex's.
* The eight-to-thirteen artifact reviews are documented as reviews (delivered-object imports, source
  hashes, terminal axiom queries), not as deep proof advances.
