# CP2: the global gluing of ψ (design and hand verification; NOT a Lean proof)

Same task, CL-ACTUAL-BOUNDARY-PSI, after E2 (receipts 85–93: `isoRel_mono`, `exists_window_param`). The goal is
`ψ_small : radiusBoundary s ≃ₜ BoundarySphere 1` at `ρ = smallRadius (tubeRadius (sgn s))`, with the forced parent and
coface values. Then `ψ := (actualSmallBoundaryHomeomorph s).trans ψ_small` (Codex transport `61d69555`) and CP3 follows.

## Why the source cover has to be proved

`BoundarySphere 1` and `radiusBoundary s` carry no charts in the library. `DifferentialGeometry`'s
`surjective_of_continuous_injective` needs `ChartedSpace E` on both sides, so invariance of domain cannot replace a
cover. The map is therefore built from the target to the source, `χ : BoundarySphere 1 → radiusBoundary s`.
- The target cover is explicit, which gives continuity by closed pasting.
- Injectivity comes from piecewise injectivity plus source separation.
- Surjectivity comes from the source cover.
- `χ` is a continuous bijection from a compact space to a T2 space, so it is a homeomorphism, and `ψ_small := χ.symm`.

## Target cover (explicit coordinates)

The pieces are:
- `P_X = parentOuter '' OuterTorus 1`, the parent solid torus.
- `W_X = T '' Parameters`, the corrected coface.
- `N_X`: the slab levels. In the coordinate box these are `(θ, q)`, `θ ∈ [1/4, 2π − 1/4]`, `q ∈ levelPants θ`.
- `B_X = targetWindowActual s` (Codex, `actualWindowHomeo`), at `θ ∈ [2π − 1/4, 2π + 1/4]`.

Every level `θ mod 2π` lies in `[1/4, 2π − 1/4] ∪ [2π − 1/4, 2π + 1/4]`.

## `χ` on each piece

| piece | `χ` | source |
|---|---|---|
| `P_X` | `parentOuter a ↦ smallSourceOuter a` | forced (Codex transport) |
| `W_X` | `T a ↦ smallSourceCoface a` | forced (Codex transport) |
| `N_X` | `(θ, q) ↦ slabPoint Λ_n θ q` | E1, receipts 53, 57, 77 |
| `B_X` | `x ↦ windowCol (Ξ⁻¹ (Φ⁻¹ (actualWindowHomeo⁻¹ x)))` | E2, receipts 60, 93, Codex `Φ` |

The seams are already proved on the source side:
- `N_X ∩ P_X`: `slabPoint_outer`.
- `N_X ∩ W_X`: `slabPoint_arcI/III`.
- `N_X ∩ B_X` at the floor: `floor_page`, with `Ξ (p, 0) = (A p, 0)` and `Φ (m, 0) = Θ⁻¹ m`.
- `N_X ∩ B_X` at the ceiling: `ceil_page`, with `Ξ (p, 1) = (G1⁻¹ p, 1)` and `Φ (m, 1) = windowR (Θ⁻¹ (ρ m))`.
- `W_X ∩ B_X` (hook lateral surfaces, inside the floor and ceiling surfaces): `floor_band`, `ceil_band`.
- `P_X ∩ B_X`: the outer ring. `Ξ` is fixed over the corner, and the contract's outer equation gives the level
  `thF' + t/2`. On the source side, `windowCol` over outer page points has phase `thF + t/2`.

## Source cover: the open book of the plumbing boundary

**OB1 (outside).** `outsideGood = {‖q‖ < 3 ∧ ‖v‖ < nr}`. So an outside boundary point has `‖q‖ = 3` (the outer solid
torus, i.e. the parent) or `‖v‖ = nr`. In the second case it is `outsideAction (φ, (q, nr·sp q))` with
`e^{iφ} = v/(nr·sp q)`, an orbit point of the page point `(q, nr·sp q)`.

**OB2 (local).** `localGood = {‖p.1‖ < nr ∨ ‖p.2‖ < nr}`. So a local boundary point has `‖p.1‖, ‖p.2‖ ≥ nr`, and its
Hopf product `p.1 · twist p.2` has norm `≥ nr² > 0`.
- The local action multiplies the Hopf product by `e^{±is}` (speed `+1` for `negative = false`, `−1` for `true`) and
  preserves both norms.
- So `localAction (∓(arg h − phaseConstant), ·)` lands in `localCondition`. The point is an orbit point of a page point.

**OB3 (return).** By `parentAction_surface_iff`, the page points on the orbit of `p` are exactly `τ^k p` at times `2πk`.

**OT (orbit tiling).** Put `c_k = 2πk + ceilAt (τ^k p)` and `f_k = 2πk + floorAt (τ^k p)`.
- `c_k < f_k < c_{k+1}` (`ceilAt_lt_floorAt`, `floorAt_lt_top`), and `c_k → ±∞`.
- So every phase `φ` lies in some `[c_k, f_k]` (slab over `τ^k p`) or `[f_k, c_{k+1}]` (window column over `τ^k p`).

**ST (slab tiling over one page point `p̄`, chart coordinate `x`).**
- Far from the strip support the slab at level `θ` is the pure flow (`slabMap_far`), and `[ceilAt, floorAt] = [θC, θF]`.
- On the strip `|x| ≥ ρ`, `levelHgt θ x` is continuous and strictly increasing in `θ` (`levelHgt_strictMonoOn`). Also
  `levelStr θ` maps `[ρ, ρ₁]` onto `[eR θ, ρ₁]` and fixes `|x| ≥ ρ₁`. The slab points over `p̄` are the levels `θ` with
  `p̄ ∈ pageStr θ (keptPage)`, at heights `levelHgt θ x`. By IVT they fill `[levelHgt θC x, levelHgt θF x]`, which is
  `[ceilH x, floorH x]` for `|x| ≥ ρ`.
- On the tube shadow `|x| < ρ`, level `θ` is visible over `x` iff `x ≥ eR θ` or `x ≤ eL θ`.
  - For `x ≥ ρ/2` its height is `hR θ = ρ sin vR θ`, and `x ≥ eR θ` iff `x² + hR θ² ≥ ρ²`.
  - The hidden part of every level is strictly inside the tube. On `[ρ/2, ρ)`, `x < eR θ` gives `x² + hR² < ρ²`. On
    `|x| < ρ/2`, `|levelHgt| ≤ ρ max(|sin vR|, |sin vL|)`, and `|vR|, |vL| ≤ (π + 1/2)/4 < π/3`, so
    `x² + levelHgt² < ρ²/4 + 3ρ²/4`.
  - So the visible heights are `[levelHgt θC x, levelHgt θF x] \ (−√(ρ²−x²), √(ρ²−x²))`. Its top part ends at
    `floorH x = max (levelHgt θF x, √(ρ²−x²))` and its bottom part at `ceilH x = min (levelHgt θC x, −√(ρ²−x²))`.
  - These are exactly the window floor and ceiling (`ceilBump = −√(ρ²−x²)` on `|x| < ρ`).
- The open tube is excluded, and the tube circle `‖w‖ = ρ` is the coface edge (CP1).

**SC (source cover).** `radiusBoundary s = smallSourceOuter '' _ ∪ smallSourceCoface '' _ ∪ slab image ∪ window image`.
This follows from `filledBoundary_eq_union` (lower piece ∪ child coface), OB1–OB3, OT and ST.

## Source separation, for injectivity of `χ`

- slab vs window: phases on one orbit, with OT disjointness except at `φ = f_k` (floor seam) and `φ = c_{k+1}` (ceiling
  seam). The return-law argument is `boundaryAction_page_turns`, as in `injective_windowCol`.
- slab vs parent and slab vs coface: `slabPoint` meets them exactly on its outer and hole circles (receipt 53).
- window vs parent: the parent solid torus meets the window only along the outer ring.
- window vs coface: only along the hook lateral surfaces, i.e. the floor and ceiling band parts.

## Order of implementation (each a compiled receipt)

1. OB1–OB3: the open book of the plumbing boundary.
2. OT: the orbit tiling.
3. ST: the slab tiling over a page point, both regions.
4. SC: the source cover.
5. Target cover and `χ` (pasting, continuity).
6. Seams and cross-piece injectivity.
7. `ψ_small`, `ψ`, CP3 (`exists_actual_boundary_psi`, `corrected_signed_framed_checkpoint`).

Step 5 needs Codex's `Φ` only through `FullProductExists`. Until `Φ` lands, steps 5–7 are stated with
`FullProductExists s` as an explicit hypothesis. That hypothesis is reported, never discharged by assumption.

## Not claimed

Any Lean statement beyond receipt 93.
