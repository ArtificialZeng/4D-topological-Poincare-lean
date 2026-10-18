# DS-012 worker outputs (round 107)

Two parallel DeepSeek workers produced, compiled and here committed (audited together, receipt
`DS-012-WORKERS/20261018T183300Z`, 9 owned declarations, standard three axioms):

* `workers/BallChart.lean` — the chart-cell lemmas for a small ball inside an open embedding:
  `isOpen_image_ball`, `mem_image_ball_iff`, `image_ball_inj`, `image_ball_ne_puncture`.
* `workers/LFBackward.lean` — the locally-finite transfers:
  `LocallyFinite.preimage_openEmbedding` and `LocallyFinite.image_homeomorph'`.

## Plan these serve: the chart-supported conjugation (next)

The merged `DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension` (present in the pinned
bank) provides exactly the extension tool:

```
exists_homeomorph_extension_of_compact_moved_closure (hj : IsOpenEmbedding j) (e : Y ≃ₜ Y)
    (he : IsCompact (closure {y | e y ≠ y})) :
    ∃ H : X ≃ₜ X, (∀ y, H (j y) = j (e y)) ∧ (∀ x ∉ j '' closure {y | e y ≠ y}, H x = x) ∧ ...
```

so with `Y = P0`, `j = fun x : P0 => u x` (an open embedding), `e = the radialization H`, and
`he` from `H` fixing `{‖x‖ ≥ 5/16}` (moved set inside the ball, compact closure), one gets
`Ψ : M ≃ₜ M` with `Ψ (u x) = u (H x)` and `Ψ` the identity outside the transported moved set.
Then the whole family's charts are centered at `Ψ (H_M (f i))` for the compression `H_M`, i.e. at the
compressed ORIGINAL centers under a single genuine ambient homeomorphism of `M`; the consumer restores
the original centers with `(Ψ ∘ H_M)⁻¹`.

## Build notes (learned the hard way)

* `LEAN_PATH` order matters: the pinned bank must come before the `radial_family_joint_bank` (whose
  `DifferentialGeometry` tree is incomplete), and my own objects before every foreign bank (they
  contain a stale `AmbientRadial.olean` without `generic_hypotheses`).
* The subtype open-embedding lemma (`Topology.IsOpenEmbedding` for `fun x : P0 => (x : E4)`) is not
  exposed under the names probed so far (`subtype_val`/`subtypeVal`/`subtype`); it must be built from
  `Topology.IsOpenEmbedding.mk` with `isOpen_compl_singleton`, or the construction routed through a
  bundled `P0 ≃ₜ ({u 0}ᶜ)` chart homeomorphism.
* `IsClosed.image` and `Metric.isCompact_closedBall` are not the right names in this bank;
  `isCompact_closedBall` and `IsCompact.of_isClosed_subset` are available.

## Correction (round 108): the CompactSupportExtension route does NOT apply

Probing the interface in the pinned bank showed that both extension lemmas require a **compact**
moved closure in the model:

```
exists_homeomorph_extension_of_isOpenEmbedding ... {K : Set Y} (hK : IsCompact K) ...
exists_homeomorph_extension_of_compact_moved_closure ... (he : IsCompact (closure {y | e y ≠ y}))
```

and `extendHomeomorphOpen` instead needs `K` **closed inside the open `U`**, which forces the
homeomorphism to be supported away from the boundary.  The DS-012 contract explicitly forbids adding
a global compact-support requirement to `H`, and a radialization whose centers approach the origin
(e.g. `qInf n = e0/(16(n+1))`, the contract's own calibration) genuinely has moved points
approaching `0`, so `closure {x : P0 | H x ≠ x}` fails to be compact in `P0` (its `E4`-closure
contains `0 ∉ P0`, hence it is not closed in `E4` and not contained in any compact subset of `P0`).
This is precisely why the register's consumer chain uses the **closed-margin transport**
(`CX-PUNCTURE-CLOSED-MARGIN`, merged) rather than a compact-support extension — the composition I
already built (`whole_original_family`) is the correct architecture, and the `H⁻¹` restoration is a
consumer step.

Useful by-product, proved and ready for reuse (see the test in this round's log): the subtype open
embedding

```
theorem isOpenEmbedding_subtype_val : Topology.IsOpenEmbedding (fun x : P0 => (x : E4)) where
  eq_induced := rfl
  injective := fun a b h => Subtype.ext h
  isOpen_range := by rw [Subtype.range_val]; exact isOpen_compl_singleton
```

compiles in the bank, and so does its composition `hu.comp isOpenEmbedding_subtype_val`; the missing
Mathlib names here are `IsClosed.image`/`Metric.isCompact_closedBall`, while `isCompact_closedBall`
and `IsCompact.of_isClosed_subset` are available.

## Full-chain stage 1 (round 109): the punctured chart cell and its coordinates

`ChainPart.lean` (audited, receipt `DS-012-CHAIN1/20261018T183626Z`, 9 owned declarations, standard
three axioms; environment `coord/handoffs/DS-012-chain-environment.json`):

```
cell (u)          := u '' (ball 0 (5/16) ∩ P0)        -- the small punctured chart cell
isOpen_cell, cell_nonempty
coordsOfCell y hy : P0                                 -- the coordinate of a cell point (avoids 0)
coordsOfCell_mem_ball, coordsOfCell_val
```

This is the first stage of the full chain `compression → radialization → charts → original manifold`:
the cell avoids the puncture (`({0}ᶜ)`) so coordinates stay in `P0`, is open (the chart is an open
embedding) and nonempty (via `e0` scaled into the ball), and `Classical.choose` supplies the
coordinates with their two properties.

Remaining stage (next): feed `OriginalCenterCompression.exists_original_center_compression` with this
cell (its `hbad : {i | f i ∉ cell}.Finite` hypothesis is the input), obtain `H_M` with
`∀ i, H_M (f i) ∈ cell`, form `q i := coordsOfCell (H_M (f i)) _`, prove `Function.Injective q`,
`LocallyFinite (fun i => {q i})` (via `LocallyFinite.preimage_openEmbedding` on the subtype chart and
the injectivity of `u`), the bound `‖q i‖ < 5/16`, then apply `DSCompose.whole_original_family` and
state the centre formula `u (H (q i))`.

Build note: `Classical.choose_spec` projection on the dependent pair needs the *two-step* form
(`have h := (Classical.choose_spec hy).1; exact h.1`) and `simpa [coordsOfCell, Metric.mem_ball,
dist_zero_right]`; the dependent `obtain` fails with "Dependent elimination failed".
