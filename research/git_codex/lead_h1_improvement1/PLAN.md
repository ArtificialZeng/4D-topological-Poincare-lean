# LEAD-CX-H1-I1 plan

Exact goal: `∀ R, Poincare4D.H1.improveTarget R 0`, with the frozen ambient instances.
Use `Poincare4D.H1.improveTarget_of_stageFree`, hence `sel = id` in `ofSandwich`.

* I1a: for `A = originalTail R k`, its compact-component locus `C = A \ ActualClosedTailCompactRegion.retainedSet R k` is closed, compact, and clopen relative to A. Reuse the actual instant push and `RetainedClosedComponents.isClopen_preimage_retained`. `component_clopen` proves each component clopen; `finite_compact_components` gives a finite set of representatives for all compact components. The compact-locus supplier is used directly in the defining-function construction.
* I1b: `retainedSet R k = A \ C` is closed (`original_retention_topology`); its complement has compact closure (`isCompact_closure_retained_compl`). Consequently it contains a sufficiently deep original tail.
* I1c: construct `NeatFrontier U (retainedSet R k)` with fields `ρ`, `c`, `smooth`, `eq`, `regular`, `bottom_regular`, `top_regular`. A smooth nonnegative cutoff equals one near C and zero near the retained closed set. Subtract a constant exceeding the maximum of `R.function - level k` on C. Any new zero lies in the retained set, where the function agrees locally with `R.function - level k`.
* I1d: `Inv1 (retainedSet R k)` via `retained_component_noncompact` and the subtype-to-ambient connected-component image formula. Convert to `InvUpTo 1 n`.

Modules: H1I1Components, H1I1Defining, H1I1Target, H1I1Audit. Probe first. Strike limits per module: 15 failed probes / 3 failed official builds. Official receipts only under build/. All original theorem completion claims excluded.

## Final statement names

I1a: `component_clopen`, `finite_compact_components`, `deleted_clopen`. I1b: `deleted_compact`, `deleted_closed`, `retained_eq_diff`, `retained_closed`, `retained_deep`. I1c: `retained_neat`, with helper `critical_congr`. I1d: `retained_inv1`, `retained_invUpTo_one`. Endpoint: `Poincare4D.H1.improveTarget_zero_holds`.

## Exact final statements

The following declarations have the shared context `{P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}`. Names are in `Poincare4D.H1I1`, except the endpoint in `Poincare4D.H1`.

### I1a

```lean
theorem component_clopen (R : OriginalRealization U) (k : ℕ) (x : originalTail R k) :
    IsClopen (connectedComponent x)

theorem finite_compact_components (R : OriginalRealization U) (k : ℕ) :
    ∃ s : Finset (originalTail R k),
      (∀ x ∈ s, IsCompact (connectedComponentIn (originalTail R k) x.val)) ∧
      ∀ x : originalTail R k,
        IsCompact (connectedComponentIn (originalTail R k) x.val) →
        ∃ y ∈ s, connectedComponent x = connectedComponent y

theorem deleted_clopen (R : OriginalRealization U) (k : ℕ) :
    IsClopen ((Subtype.val : originalTail R k → W U) ⁻¹' deletedSet R k)

```

### I1b

```lean
theorem deleted_closed (R : OriginalRealization U) (k : ℕ) :
    IsClosed (deletedSet R k)

theorem deleted_compact (R : OriginalRealization U) (k : ℕ) :
    IsCompact (deletedSet R k)

theorem retained_eq_diff (R : OriginalRealization U) (k : ℕ) :
    retainedSet R k = originalTail R k \ deletedSet R k

theorem retained_closed (R : OriginalRealization U) (k : ℕ) :
    IsClosed (retainedSet R k)

theorem retained_deep (R : OriginalRealization U) (k hi : ℕ) :
    ∃ b, hi ≤ b ∧ originalTail R b ⊆ retainedSet R k

```

### I1c

```lean
theorem retained_neat (R : OriginalRealization U) (k : ℕ) :
    Nonempty (NeatFrontier U (retainedSet R k))

```

### I1d

```lean
theorem retained_inv1 (R : OriginalRealization U) (k : ℕ) :
    Inv1 (retainedSet R k)

theorem retained_invUpTo_one (R : OriginalRealization U) (k n : ℕ) :
    InvUpTo 1 n (retainedSet R k)

```

### Frozen endpoint

```lean
theorem improveTarget_zero_holds : ∀ R : OriginalRealization U, improveTarget R 0

```

`retained_neat` constructs all fields `ρ`, `c`, `smooth`, `eq`, `regular`, `bottom_regular`, and `top_regular`; no added geometric hypotheses. `RevH1.improveTarget_of_stageFree` constructs `LocalImprovement.sel = id` with `a = T.provenance.lo`; its remaining closed/neat/deep/outside fields follow from the displayed statements.
