# Compile and axiom receipt 36 — WhiteheadLongitudeIntersection.lean, CP3 (local derivative/orientation certificates)

- Source: `research/git_claude/shrinking/WhiteheadLongitudeIntersection.lean`, 876 lines, sha256 `d3de313254ce9645e8b4b93234be3e12ff98f53a21224633eb20937a949a0eba`.
  This extends receipt 35 (`04c518cf`); CP1 and CP2 are unchanged. New imports:
  `Mathlib.Analysis.Calculus.Deriv.Prod` and `Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`, from the same
  official bank.
- Compiler: official Lean 4.35.0 via `longitude-intersection-build/compile.sh`. Exit 0, with no warnings.
  `compile-cp3.txt` holds seven terminal queries, all `[propext, Classical.choice, Quot.sound]`. There is no
  `sorry`, `admit` or `axiom`.
- Control: `ControlLongitude-tipSign.lean.txt` claims the hook-A tip derivative is `(0, +κH·d, 0)`. The compiler gives
  exit 1, and `sorryAx` appears in `tipA_certificate` (`control-tipSign.txt`). These are actual derivatives, not
  stated vectors.

## Proved (actual derivatives of the real lifted chart pieces)

- `tipA_certificate`:
  - the chart equals the real lift `lonLiftA` on `[sW1, sW2] ∋ cA` (interior point);
  - `HasDerivAt lonLiftA (0, −κH·d, 0) cA`;
  - near `(tipA, 0)` the chain is the lifted imaginary sheet `sheetLiftI`, with `HasDerivAt` partials `(1,0,0)` and
    `(0,0,1/4)`;
  - the lifted points agree;
  - `det3 = κH·d/4 > 0`: a transverse crossing of sign +1 in `(θ, Re w, Im w)` with the chain oriented by `(s, t)`.
- `tipB_certificate`: the same on the real sheet `sheetLiftR`, on the branch `θ = s − 2π`, with derivative
  `(0, 0, κH·d)` and `det3 = κH·d/4 > 0`.
- `core_edge_orientation`: the core runs against the `(s,t)`-induced boundary orientation on all four pieces, with
  explicit outward directions. In each case `det2 (outward, core tangent) < 0`, so the local edge degree is −1:
  - top edge: tangent `(4, 0)`, outward `+∂t`;
  - bottom edge: tangent `(−4, 0)`, outward `−∂t`;
  - right cap apex: tangent `(0, −κH)`, outward `+∂s`;
  - left cap apex: tangent `(0, κH)`, outward `−∂s`.
- `cofaceChart_orientation`: the coface chart is positively oriented for the outward-first boundary orientation of
  `∂(D²_R × D²_r)`, since the 4×4 determinant is `(R/2)²·r > 0`. `hasDerivAt_cofaceNormal` gives the actual ∂θ
  column.
- `gaussModel_orientation`: the ℝ³ diagnostics embedding has Jacobian `−(R₀ + x)`, so it reverses the orientation.

## Not claimed

No linking integer and no oriented boundary-chain degree as a global statement (only the local edge signs). Not
claimed: the classical linking/intersection theorem, nonexistence of the frozen CP2, or anything about the actual
Casson coface. The docstring's sign bookkeeping (−2 in the bidisk-boundary orientation, +2 in the Gauss model) is a
remark conditional on that classical theorem.
