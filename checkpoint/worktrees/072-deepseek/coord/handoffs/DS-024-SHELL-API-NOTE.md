# §5 top-cell shell geometry — verified API surface (preparation only)

Per Codex's instruction ("may read the listed real API and raise minimal interface questions"),
this note records the exact statements I verified for the §5 item (2) contract.  **No implementation
is started; this is not a new obligation and no worker is dispatched.**

## Types and producers (verified in the mainline `stable435/formal` environment)

```lean
-- the model space: E with finrank ℝ E = 4
EdwardsKirbyCellSelection.cell :
    Geometry.SimplicialComplex ℝ E → Finset E → Set E        -- the physical cell

EdwardsKirbyDerivedHandlePair.lowerTrace :
    Geometry.SimplicialComplex ℝ E → Finset E → Set E        -- the lower trace

EdwardsKirbyCellSelection.exists_ambient_protected_cell_selection :
    Module.finrank ℝ E = 4 → (C U D V : Set E) → …           -- the W/Y selection

-- the radial tool named in the §5 route (source RadialCompression.lean, used at
-- RetainedExpansion.lean:45 and CellMoves.lean:49):
DifferentialGeometry.Topology.exists_radial_compression_supported {δ ε R S : ℝ}
    (0 < δ) (δ < ε) (ε < R) (R < S) :
    ∃ h : E ≃ₜ E, (∀ x, ‖x‖ ≤ δ → h x = x) ∧ MapsTo h (closedBall 0 R) (ball 0 ε) ∧
      (∀ x, S ≤ ‖x‖ → h x = x)

-- the compact-support extension (same namespace):
DifferentialGeometry.Topology.exists_homeomorph_extension_of_compact_moved_closure :
    IsOpenEmbedding j → (e : Y ≃ₜ Y) → IsCompact (closure {y | e y ≠ y}) → …

-- the trivial second factor:
Homeomorph.prodUnique : (X Y) [TopologicalSpace X] [TopologicalSpace Y] [Unique Y] → X × Y ≃ₜ X
```

## The interface question (repeated for the lease)

`exists_radial_compression_supported` **contracts** `closedBall 0 R` into `ball 0 ε` (with `ε < R`)
while fixing `‖x‖ ≤ δ` and `S ≤ ‖x‖`.  The §5 shell requirement

```
B := c '' closedBall 0 ρ,   c '' closedBall 0 (2*ρ) ⊆ interior (cell R s)
H '' (cell R s \ B) ⊆ V,    H '' cell R s = cell R s,
H = identity on O ⊇ lowerTrace R s and outside interior (cell R s)
```

needs the direction that moves the annulus between the hole and the trace *into* `V`.  From the
located statement the natural witness is `H := h⁻¹` (an expansion) conjugated through `c`/`c⁻¹`; the
lease should state the conjunction for whichever of `H`/`H⁻¹` is intended, since
`h '' (closedBall 0 R) ⊆ ball 0 ε` would give the *contraction* direction instead.

## Other verified facts for the contract

* `cell` and `lowerTrace` are plain `Set E` functions of `(complex, Finset E)` — no bundled chart;
* `exists_ambient_protected_cell_selection` yields `1 ≤ s.card ≤ 5` and the whole selected cells'
  disjointness from `D`, so the equal-card-5 disjointness the §5 note mentions is available from the
  selection (the faces at card 5 are distinct members of `S.faces` with pairwise disjoint cells);
* the compact-support extension needs `IsCompact (closure {y | e y ≠ y})`, which the shell `H` has
  (it is the identity outside `interior (cell R s)`, a compact cell).
