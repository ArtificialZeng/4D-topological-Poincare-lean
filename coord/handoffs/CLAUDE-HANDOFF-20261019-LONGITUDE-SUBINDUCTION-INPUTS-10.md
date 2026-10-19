# Handoff 10 — stage-independent inputs A and B of the single-disk Cantor sub-induction

2026-10-19, Claude (Desktop, `agent/claude`). Proposal `418da46c` (`CLAUDE-LONGITUDE-SUBINDUCTION-PROPOSAL-20261019.md`)
also records the hook-slice finding for a naive self-similar tower; that design choice is still root's.

Proof commit **`80fd491a`**. All theorems are on `[propext, Classical.choice, Quot.sound]`, with zero warnings and no
`sorry`/`admit`/`axiom`.

## A — `research/git_claude/shrinking/WhiteheadSpanningDiskReLevel.lean`

173 lines, sha256 `0dd239ed…936eebbc`, 10 theorems. Receipt `whitehead-spanning-disk-build/RECEIPT-10.md`. Generic in a
metric space `X`:

- `exists_relevel`.
  - Input: θ continuous with `θ = c` on an open `U`; pairwise disjoint nonempty compact `K i ⊆ U` (`Fintype ι`);
    values `v i` with `|v i - c| ≤ M` and `0 ≤ M`.
  - Output: `r > 0` whose thickenings `thickening r (K i)` lie in `U` and are pairwise disjoint, and a continuous
    θ' with `θ' = v i` on `K i`, `θ' = θ` off `⋃ thickening r (K i)`, and `|θ' - θ| ≤ M`.
  - The witness is `θ + Σ bump r (K i) · (v i - c)`.
- `exists_uniform_limit`: steps `|θ (q+1) - θ q| ≤ ε q` with ε summable give a continuous limit θl with
  `|θl - θ q| ≤ ∑' j, ε (j + q)`.
- `limit_ne_of_separated`: values `3τ` apart at a stage with tail `≤ τ` have distinct limits. This is the mechanism
  for `θ|Γ` injective (p. 409).

## B — `research/git_claude/whitehead_cantor_exit/WhiteheadCantorExitDense.lean`

67 lines, sha256 `1134c50a…76cf7d8f41`, 4 theorems. Built with the CL-WHITEHEAD-CANTOR-EXIT packet helper. Receipt
`whitehead_cantor_exit/RECEIPT-DENSE.md`.

- `exists_exitLevels_near`: for `x ∈ cantorSet`, `δ > 0` and a finite `F`, there is an injective `y : ℕ → ℝ`. Every
  `y i` is in `cantorExitLevels`, within δ of x, and outside F. This gives p. 408's "distinct constant values ∈ C.S.⁻"
  near the current level; quarter points of a shrinking cell (`abs_sub_le_of_mem_cell`: `diam (cell w) ≤ (1/3)^|w|`).

## Still needed for the sub-induction (not claimed)

1. The descendant-stage geometry: the components of `θ⁻¹(X_{q+k+2})` on the horizontal pieces. They must be finitely
   many nonempty compact pieces with shrinking diameters inside the open sets where θ is constant. This waits for
   root's choice (proposal `418da46c`, options (i)–(iii)).
2. The assembly: iterate A with values from B (separation `3τ_q`, summable tails); take the limit; prove `θ|Γ`
   injective and (I) (embedded, box-avoiding, via `injOn_heightLift_iff` and the exits). Flatness of the limit graph
   follows from `isFlatTwoCell_heightLift_truncDisk` (`0cc63da3`).
