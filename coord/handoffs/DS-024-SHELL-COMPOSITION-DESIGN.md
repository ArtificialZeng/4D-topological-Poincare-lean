# §5 shell: the compression composition design (verified regime analysis)

Status: **design + verified algebra**, not yet implemented in Lean.  Pieces already proved:
`DS-024-SHELL-CHART` (the chart), `DS-024-SHELL-RADIAL` (compact moved closure),
`DS-024-SHELL-STRETCH` (`norm_radialStretch_le`).

## The construction (from `RadialCompression.lean`)

With `0 < δ < ε < R < S`:

```
η := (δ + ε) / 2          (so δ < η < ε)
c := (η - δ) / (R - δ)    (0 < c < 1)
d := (S - η) / (S - R)    (d > 1, so d⁻¹ < 1)
h₁ := radialStretchHomeomorph δ c
h₂ := radialStretchHomeomorph η (d/c)
h₃ := radialStretchHomeomorph S d⁻¹
h  := h₁.trans h₂.trans h₃          -- applies h₁ first, then h₂, then h₃
```

Key identities (checked by `field_simp`/`ring`):
`c * (R - δ) = η - δ`, `d * (S - R) = S - η`, `(d/c) * c = d`.

## The four regimes (hand-verified)

Writing `y₁ = ‖h₁ x‖`, `y₂ = ‖h₂ (h₁ x)‖`, `y₃ = ‖h₃ (h₂ (h₁ x))‖`:

| regime | `y₁` | `y₂` (if `y₁ ≥ η`, else `y₁`) | `y₃` (if `y₂ ≥ S`, else `y₂`) | final |
|---|---|---|---|---|
| `‖x‖ ≤ δ` | `‖x‖` (fixed) | `‖x‖` (since `≤ δ < η`) | fixed (`< S`) | `x` (identity) |
| `δ ≤ ‖x‖ ≤ R` | `δ + c(‖x‖-δ) ∈ [δ, η]` | `≤ η` fixed | fixed (`< S`) | `≤ η < ε` |
| `R ≤ ‖x‖ ≤ S` | `η + c(‖x‖-R)` | `η + d(‖x‖-R) ∈ [η, S]` | fixed (`≤ S`) | `≤ S < 1` |
| `S ≤ ‖x‖` | `δ + c(‖x‖-δ)` | `η + d(‖x‖-R)` | `S + d⁻¹(y₂ - S) = ‖x‖` | `x` (identity) |

So `h` fixes the inner ball of radius `δ` and the outer region `S ≤ ‖·‖`, compresses the annulus
`[δ,R]` into `[δ,η]` and `[R,S]` into `[η,S]`, and preserves the open unit ball **in both
directions** (for `‖h x‖ < 1` the inverse argument is the mirror: `[η,S] ↔ [R,S]`,
`[δ,η] ↔ [δ,R]`, `[0,δ]` and `[S,∞)` fixed).

## The Lean obligation

The full statement to prove (next step):

```lean
theorem exists_compression_ball_preserving {δ ε R S : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hεR : ε < R) (hRS : R < S) (hS1 : S < 1) :
    ∃ h : E ≃ₜ E,
      (∀ x, ‖x‖ ≤ δ → h x = x) ∧ (∀ x, S ≤ ‖x‖ → h x = x) ∧
      (∀ x, ‖x‖ ≤ R → ‖h x‖ ≤ ε) ∧
      (∀ x, ‖x‖ < 1 → ‖h x‖ < 1) ∧ (∀ x, ‖h x‖ < 1 → ‖x‖ < 1)
```

The work is the norm bookkeeping: `norm_radialStretch_of_le_norm` at each stage, the identities
above, and the point-identity on the outer region (each stretch is `t • x`, so the composition is a
positive multiple and the norm equality forces the factor to be `1`).  `norm_radialStretch_le`
(already proved) covers the `[δ,R]` and inner regimes.

## Why this is needed

The compact-support extension `exists_homeomorph_extension_of_compact_moved_closure` needs a
homeomorphism `e'` of the **open ball** (an open embedding), so the compression must preserve the open
ball in both directions — that is exactly the last two conjuncts above.
