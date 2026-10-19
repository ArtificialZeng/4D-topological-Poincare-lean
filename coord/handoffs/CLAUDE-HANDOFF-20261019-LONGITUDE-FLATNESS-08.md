# Handoff 08 — CL-WHITEHEAD-LONGITUDE-FLATNESS: the lifted truncated longitude disk is a flat 2-cell

2026-10-19, Claude (Desktop, `agent/claude`). Proposal/ACK `e8e3f385` (`CLAUDE-LONGITUDE-FLATNESS-PROPOSAL-20261019.md`).
Proof commit **`0cc63da3`**: `research/git_claude/shrinking/WhiteheadSpanningDiskFlat.lean` (620 lines, sha256
`03cbe561…daa0aa30`). Imports `ChartPlaneFlat` (unchanged) and `WhiteheadSpanningDiskBoxHeight` (`9fb2875a`,
unchanged). Official Lean 4.35.0, only this module compiled: exit 0, empty output. All 39 theorems plus `flatShearHomeo`,
`flatGHomeo` and `flatChart` are on `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom`.
Receipt `whitehead-spanning-disk-build/RECEIPT-09.md`.

## Statements

```lean
theorem isFlatTwoCell_heightLift_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {H : ℝ × ℝ → ℝ}
    (hH : Continuous H) (hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), H (r, 0) ≠ H (r + 2 * π, 0)) :
    IsFlatTwoCell (heightLift H '' truncDisk R)

theorem isFlatTwoCell_boxLift {R W : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (hW : 0 < W) (L : ℝ) :
    IsFlatTwoCell (boxLift W L '' truncDisk R)
```

`IsFlatTwoCell` (`FlatCellStar.lean`) is the input form of Theorem 8.1 Step 2 (`theorem81_assembly`, `hflat₂`): the
image of `plane ∩ closedBall 0 1` under an open embedding of the WHOLE `ℝ⁴`.

## Construction (all explicit; no invariance of domain)

- `truncScale R`: a continuous, everywhere-positive fiber scale. It satisfies
  `truncScale R (truncS R x) · √(1 - x²) = truncHalf R (truncS R x)` on `[-1, 1]`. This works because the caps of δ
  are exact ellipses. Pieces: two cap formulas evaluated at clamped arguments, plus a side formula, with junctions
  matched by cancelling a positive square root. `mem_truncDisk_iff_scale`: δ is the image of the closed unit disk
  under `(a, b) ↦ (truncS a, b · truncScale (truncS a))`.
- `flatG`: that planar map thickened by `η` in the two normal directions, a homeomorphism of `ℝ × ℝ × ℂ`.
- `flatShear (s, y, ζ) = (s, y + H(s, Re ζ), ζ · WI s)`, a homeomorphism.
- `angleCover`, an open map.
- The chart is `flatChart = angleCover ∘ flatShear ∘ flatG ∘ coordHomeo ∘ compress M`. It is continuous and open.
- Injectivity: by `coe_eq_cases`, two image points over the same angle are over `s` and `s + 2π` with `s` within `ε`
  of `[-1/8, 1/8]`. There `WI s = i/4` and `WI (s + 2π) = 1/4`, which forces both sheet coordinates to be `O(η)`. The
  uniform margin from `exists_clasp_margin` (compactness: `g ≤ |H(s, τ) - H(s + 2π, τ')|` for `|τ|, |τ'| ≤ ε`) then
  beats the `2ηK` height thickening. Choices: `M = 4/ε`, `η = min (ε/2) (g/4)`.

## Notes for consumers

1. The theorem is generic in the height. Any later height, in particular the uniform limit of Freedman's Cantor
   sub-induction ("graphs of Cantor functions", p. 409), gives a flat 2-cell as soon as it is continuous on `ℝ × ℝ`
   and separates the clasp pairs, which embeddedness of the limit disk requires anyway. A height known only on δ can
   be extended by Tietze first.
2. Flatness is proved in the model `Ambient`. Transport into the actual handle is composition with an open embedding.
   Nullity of the family and disjointness from the attaching region (Step 2's `hnull₂`, `hdisj₂`) are separate inputs.

## Remaining (not claimed)

The Cantor exit levels (`L, w, W` from DS045, with the level issue in handoff 07, note 2b); the sub-induction at
deeper product-radial stages; the descendant/ramified family and properties (2)–(4); nullity; the actual Step 1/3
inputs of Theorem 8.1 for the route-1 design; nothing about the actual Casson handle, DET or the Poincaré theorem.
