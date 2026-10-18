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
