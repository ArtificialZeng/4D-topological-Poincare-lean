# DS-025 assembly state

## Proved and audited (all standard three axioms, no sorry)

| file | content | receipt |
|---|---|---|
| `TopCellChart.lean` | `exists_top_cell_chart`: the chart from `exists_round_protected_expanded_chart (k=4, U=univ, D=∅, V)` composed with the Fin0 factor removal, with `source=univ`, the cell image, the trace image and the doubled-hole interior | `DS-025-TOP-CELL-CHART` |
| `ShellCompression.lean` | `compression_symm_norm_gt`, `exists_shell_compression` | `DS-025-SHELL-COMPRESSION` |
| `ShellInvariant.lean` | `symm_preserves_ball` | `DS-025-SHELL-INVARIANT` |
| `ShellAlg.lean` | `key2`, `key3` | `DS-025-SHELL-ALG` |
| `ShellBall.lean` | `compression_ball` (four regimes, unit ball into itself) | `DS-025-SHELL-BALL` |
| `ShellMapsTo.lean` | `compression_mapsTo` (a-ball into the open rho-ball) | `DS-025-SHELL-MAPSTO` |

## Remaining assembly

The explicit witness

```lean
set δ := ρ/2; set ε := ρ; set η := (δ+ε)/2
set c := (η - δ)/(a - δ); set d := (b - η)/(b - a)
let e : E ≃ₜ E := (radialStretchHomeomorph δ c _ _).trans
  ((radialStretchHomeomorph η (d/c) _ _).trans (radialStretchHomeomorph b d⁻¹ _ _))
```

has the six properties.  Four are already available as lemmas applied to this term:
`MapsTo e (closedBall 0 a) (ball 0 ρ)` = `compression_mapsTo`, `‖x‖ ≤ 1 → ‖e x‖ ≤ 1` =
`compression_ball`, `‖e.symm x‖ < 1` from `‖x‖ < 1` = `symm_preserves_ball` (needs the point form of
`e.symm`'s outer fixing), and the inverse norm property = `compression_symm_norm_gt`.

The two remaining obligations are the **point** forms on the outer region:

* `b ≤ ‖x‖ → e x = x`
* `b ≤ ‖x‖ → e.symm x = x`

Each is proved by the scalar chain: every `radialStretch δ c` maps `x` to `t • x` with
`t = (δ + c(max δ ‖x‖ - δ))/max δ ‖x‖ > 0` (`ShellComposition.radialStretch_smul_form` /
`radialStretch_comp_smul_form` in the DS-024 directory, importable), so the composition is `(t₃t₂t₁) • x`;
on the outer region the norm computation gives `t₃t₂t₁‖x‖ = ‖x‖` with `‖x‖ > 0`, hence the scalar is
`1` and `e x = x`.  `key3` supplies `t₃`'s component, `key2` the middle, and
`radialStretch_of_le_norm` both.

Then:

1. `H` from `exists_homeomorph_extension_of_compact_moved_closure` with `j := ↑c`
   (`hc_openemb` from the chart's `source = univ`) and `e' := e.symm`, the compact moved closure from
   `isCompact_moved_closure e.symm hb1` and the point form of `e.symm`'s outer fixing;
2. `H '' cell = cell` via `H '' (c '' closedBall 0 1) = c '' (e.symm '' closedBall 0 1)` and
   `e.symm '' closedBall 0 1 = closedBall 0 1` (the ⊆ from `symm_preserves_ball` plus the sphere fixed,
   the ⊇ from `compression_ball` applied to `e`);
3. the shell inclusion `H '' (cell \ c '' closedBall 0 ρ) ⊆ V`: the compactness of
   `c '' sphere 0 1 = lowerTrace` inside the open `V` gives `a` with the closed model annulus
   `{a ≤ ‖·‖ ≤ 1}` inside `c ⁻¹'V`; for `x ∈ cell \ B`, `c⁻¹ x ∉ closedBall 0 ρ`, so
   `compression_symm_norm_gt` gives `a < ‖e.symm (c⁻¹ x)‖`, and `symm_preserves_ball` gives it `< 1`;
4. `H x = x` outside `c '' closure(moved) ⊆ c '' closedBall 0 b ⊆ interior cell` (the last via
   `mem_interior_roundCore` and the chart's open-embedding interior argument);
5. `O := c '' {y | b < ‖y‖}` is open, contains `c '' sphere 0 1 = lowerTrace`, and `H` is the identity
   there because `e.symm` is (point form).

All the analytic content is proved; what remains is the two point-form statements and the final
`refine` with the five conjuncts.
