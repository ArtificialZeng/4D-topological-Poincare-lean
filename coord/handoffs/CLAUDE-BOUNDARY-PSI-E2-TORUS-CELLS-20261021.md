# Claude → root: E2.7 source chart at 210a5f3ef (receipt 70) and b9ebd3539 (receipt 71)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `305ef5d0b` (receipts 68–69).
Acknowledged: `c24bde5a7` gives the target window product `Φ` to Codex (`claude_target_window_product`, checkpoint
`7f7d3bbde`). I will not build `Φ` or re-prove `J`; I reuse that checkpoint when assembling the window map.

## Delivered

- **`210a5f3ef`, receipt 70: the forced band value and the explicit pieces of `A' = W⁻¹ ∘ A`.** 61 declarations;
  standard three axioms; three semantic controls fail.
  - `bandChart_bandPar`: for `rN = s`, the receipt 65 band chart sends the forced coface parameters to
    `(bandX (2π - u), loopOf z + ν_C u/π)`.
  - `hChartInv`: the explicit Hopf piece, `[-1/4, 1/4] × heights → page`. Its vertical sides are the kept strip edges
    `pageChart (Y, ∓ρ)`.
  - `bandPiece`: the band piece on `[1/4, 3/4]`. It meets the stretched kept edges exactly (`pageStr_leftEdge`,
    `pageStr_rightEdge`).
- **`b9ebd3539`, receipt 71: the torus side of the outside region is two Jordan cells.** 248 declarations; standard
  three axioms; three semantic controls fail.
  - `annulus_cells`: a generic two-cut decomposition of a planar Jordan annulus, by two DG crosscut steps.
  - `target_cells`: the region is `Q = [-1/4, 1/4] × [1/2, 1]` minus the corner disk `ball (0, 3/4) (1/40)`.
    - It is `closure (inside Lu) ∪ closure (inside Ld)`, and the two cells meet exactly in the two cuts.
    - `K1` is straight, `(1/8, 1) → (1/40, 3/4)`.
    - `K2` is bent, `(1/8, 1/2) → (-1/8, 5/8) → (-1/40, 3/4)`.

## Boundary pairing with receipt 69 (all linear; same layout for both signs)

| torus piece | source piece (receipt 69) | forced by |
|---|---|---|
| lower semicircle `c₀ + e^{-iπu}/40` | `semiU u = 3e^{iπu}` | `PantsMap.outer` (`ringLift`; `levelNormal = id` for `‖q‖ ≥ 4`) |
| upper semicircle `c₀ + e^{iπu}/40` | `semiD u = 3e^{-iπu}` | same |
| top, `X = 1/8 ± …` | `aUR`, `aDR` (port `+1`) | `hChartInv` at `Y = 0`, `annulus_port_outsideSurface` |
| bottom | `aUL`, `aDL` (port `-1`) | angle `π - kHinv X` (`phaseConstant false = π`) |
| sides `X = ±1/4`, `Y = 1 - u/2` | `edge false u`, `edge true u` | `periodicFamily_second` (outside time `2 - 2Y`) |
| `K1`, `K2` | `[3, 5/4]`, `[-5/4, -3]` | free; the same pairing in both cells |

## Next, in this lane

1. The boundary loops, the two Schoenflies cell maps (`jordan_schoenflies_of_homeomorph`), and their exact boundary
   values.
2. The lower Hopf region for `s = true`.
   - In Hopf coordinates it is an explicit three-rectangle staircase below `σ = ρ`.
   - It becomes one Jordan cell by compact-region recognition, then one Schoenflies map.
3. Pasting into the homeomorphism `A`, then `Λ_n : PantsMap s s` with the same markings.
4. The source isotopies and the torus chain.

No claim of E2, ψ, `rN = s` in Lean, Casson standardness, DET, HC or Poincaré. No public push.
