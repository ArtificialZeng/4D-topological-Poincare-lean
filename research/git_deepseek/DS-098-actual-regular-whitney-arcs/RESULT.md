# DS098 — actual regular smooth Whitney-boundary source arcs

Status: author-compiled, all-owned audit clean, ready for host commit.
Scope: `research/git_deepseek/DS-098-actual-regular-whitney-arcs/` only.

## Result

New theorem:

```lean
Poincare4D.ActualRegularWhitneyBoundaryArcs.exists_actual_regular_parallel_whitney_boundary_arcs
```

Fresh namespace `Poincare4D.ActualRegularWhitneyBoundaryArcs`; module
`ActualRegularWhitneyBoundaryArcs`.

It has exactly the original DS-094 input telescope: the open old normal tube
`O`, the sphere-product diffeomorphism `T`, the finite original sphere family
`f`, its `ContMDiff` maps, `[T2Space X]`, the actual closed embeddings, `0 < r`,
the continuous normal frames, and `0 < ε`.  It takes no normal value `a`, no
finite meeting set, no desired arcs and no crossing certificate.

The conclusion is the DS-094 conclusion with the two `Path`s replaced by two
globally defined smooth regular curves:

```lean
∃ a : NormalBall r, ‖a.val‖ < ε ∧
  (∀ i u v (h : normalSlice O T a u = f i v),
    MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
  (∀ i, {q : CellBoundary 3 × CellBoundary 3 |
    normalSlice O T a q.1 = f i q.2}.Finite) ∧
  (∀ i, (Set.range (normalSlice O T a) ∩ Set.range (f i)).Finite) ∧
  (∀ i (p q : CellBoundary 3 × CellBoundary 3),
    normalSlice O T a p.1 = f i p.2 →
    normalSlice O T a q.1 = f i q.2 → p ≠ q →
    ∃ Γ Δ : ℝ → CellBoundary 3,
      Γ 0 = p.1 ∧ Γ 1 = q.1 ∧ Δ 0 = p.2 ∧ Δ 1 = q.2 ∧
      Function.Injective Γ ∧ Function.Injective Δ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ (fun t => (Δ t : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ t : ℝ, deriv (fun t => (Δ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ s t : unitInterval,
        normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) ↔
          ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)))
```

`E3 := EuclideanSpace ℝ (Fin 3)` is spelled out in the theorem statement.

## Proof and reuse

The actual DS-092 producer `exists_small_common_finite_transverse_parallel_slice`
is called internally on the original data.  Its returned `a`, transversality,
finite parameter-meeting set and finite point intersection are retained
verbatim.  For each actual distinct meeting pair `p q`, the proof reconstructs
DS-094's literal `Fγ`/`Fδ` by projecting the actual finite meeting set and
erasing the two selected coordinates.  The two coordinate inequalities are
derived exactly as in DS-094 from the actual closed embeddings of `f i` and of
`normalSlice O T a`.

The two literal forbidden finite sets are fed to the already compiled Codex
theorem

```lean
Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_sphere_arc_avoiding_finset
```

at commit `9f7be77ff9b1a74ef46e7488a734234c5141f065`.  Its global endpoint,
injectivity, ambient `C^∞`, nonzero-derivative and interval-avoidance data are
preserved without change.  No stereographic projection, planar polynomial,
smoothness, nonzero derivative or sphere-infinitude argument is reproved here.

DS-094's endpoint-only crossing argument is adapted only where the global
real curves replace paths.  Injectivity of `Γ` (resp. `Δ`) gives
`(s : ℝ) = 0` from `Γ (s : ℝ) = p.1 = Γ 0` (and analogously at `1`);
`Subtype.ext` converts this to `s = 0` in `unitInterval`.  The two cross pairs
are then excluded by injectivity of the original map and of the actual slice,
and the two matching endpoint pairs are re-established by rewriting the
explicit real endpoint equations.

## Evidence

- Main compile: `build/ActualRegularWhitneyBoundaryArcs-002.json`, exit 0,
  empty log, source stable, receipt
  `build/ActualRegularWhitneyBoundaryArcs-002.log`.
- Audit compile: `build/Audit-001.json`, exit 0,
  log `build/Audit-001.log`.
- Audit scope: owned module `ActualRegularWhitneyBoundaryArcs`; one owned
  declaration; every owned declaration uses exactly
  `#[propext, Classical.choice, Quot.sound]`; no owned axioms, `unsafe`,
  `partial`, or `implementedBy`.
- Environment: exact official Lean 4.35 DS-095 environment
  (`../DS-095-actual-whitney-circle/environment.json`) with the new objects
  bank and then the Codex regular-sphere objects bank prepended to the original
  `LEAN_PATH`; all original reference banks retained.

## Limits

Source arcs only.  No smooth loop or corner rounding, no nullhomotopy, no
locally flat or framed Whitney disk, no Whitney move, no actual orientation
sign or algebraic-zero result, no cancellation, no DET, and no Poincare
conclusion.  The two curves are not joined at the corners and no derivative
matching, surface switching or framing extension is claimed.
