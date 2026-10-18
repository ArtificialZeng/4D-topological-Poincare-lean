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

## Strengthened chain (round 111, second half)

`ChainFull.lean` (audited, receipt `DS-012-CHAIN-FULL/20261018T185043Z`, 1 owned declaration, standard
three axioms) exposes the radialization's four conclusions inside the chain:

```
DSCenterChain.original_centers_to_charts_full ... :
  ∃ H_M q, (∀ i, u (q i) = H_M (f i)) ∧ (∀ i, ‖q i‖ < 5/16) ∧ Injective q ∧
    LocallyFinite (fun i => {q i}) ∧
    ∃ H T, (∀ i, ‖H (q i)‖ < 5/16) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i))) (posRay (H (q j)))) ∧
      (∀ i, (T i).center = punctureMap u hu (H (q i))) ∧
      LocallyFinite (fun i => (T i).tube) ∧ (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube)
```

This is exactly what the whole-hole push-off needs (`hbound` on the radialized centres) plus the
radial separation, so `WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff` can be applied
with `R = 5/16`.

`workers/Split.lean` (worker output, compiled; audit receipt `DS-012-SPLIT`) supplies
`splitHomeomorph : E4 ≃ₜ (ℝ × E³)` (built by hand: `Fin 4 ≃ ℝ × Fin 3` via `Fin.snoc`/`castSucc`,
`LinearEquiv.toContinuousLinearEquiv`, `.toHomeomorph`), `splitHomeomorph_zero`,
`chartHomeomorph = splitHomeomorph.trans (addRight (1,0))`, `chartHomeomorph_zero`, and the
coordinate formulas.

### Remaining assembly step

The push-off's `hLF` needs `LocallyFinite (fun i => c i '' closedBall 0 2)`, and the transported
family only gives the **tube** local finiteness (the registry's own noted gap: full-range LF needs a
separate bound).  The fix: use the **scaled** bridge chart
`bridgeChart := (splitHomeomorph.trans (x ↦ (1/4)•x)).trans (addRight (1,0))`, whose closed ball of
radius 2 lands inside the half-space (`first coordinate ≥ 1/2`), so the model-ball images lie inside
the tubes and the tube LF/disjointness applies.  The remaining Lean obstacle is the coordinate bound
`|(splitHomeomorph x).1| ≤ ‖x‖` (the bank's `PiLp.norm_apply_le` has the `WithLp.ofLp` form); after
that the composition is `exists_whole_original_holes_pushoff u hu (5/16) bound_pos (H ∘ q) hbound' c
hc hsep hLF' hcenter'`.

## L1-L3 chart-domain bridge (round 113)

`workers/ChartDomainLF.lean` (audited, receipt `DS-012-L1L3/20261018T191414Z`, 6 owned declarations,
standard three axioms):

* `PunctureClosedMargin.transportRegularRayChart_chartDomain` — the transported chart domain is the
  puncture image of the original chart domain (`Set.range_comp`, no hypothesis);
* `chartDomain_transport_locallyFinite` — with the **full-range bound**
  `hfull : ∀ i x, ‖(r i).F x‖ ≤ R` over all of `ℝ × E³` (genuinely necessary: the half-space
  properness controls only the tube; the negative-first-coordinate side can drift);
* `chartDomain_transport_pairwise_disjoint` — only `hbound`/`hdisj` needed;
* `transport_family_chartDomain_geometry` — the audit's L2;
* `DSCenterChain.toChart_pairwiseDisjoint_closedBall` /
  `toChart_locallyFinite_closedBall` — the audit's L3.

Key observation for the chain: `ChainFull.hunit` gives `hfull` with `R = 1` by `le_of_lt`, and
`ChainFull`'s internal `hLF'`/`hdisj` are already the model chart-domain LF/disjointness — so the
push-off's `hLF`/`hdisj` need no tube-to-chartDomain detour, and **L4 is a short composition**.
