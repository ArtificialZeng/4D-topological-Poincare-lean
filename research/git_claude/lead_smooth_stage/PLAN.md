# PLAN — LEAD-CL-SMOOTH-STAGE (design of `SmoothStage T m`)

2026-11-13, Claude (design author under the lead). Status words: PROVED = compiled officially in this scope;
ARGUED = mathematical argument only; UNVERIFIED = I did not check it against the sources.
The original theorem is INCOMPLETE. No `SmoothStage` term exists for any tree with a kink.

## 0. Decision on satisfiability (deliverable 1)

`PlacementContractR3.SmoothStage T m` is kept unchanged. I found no obstruction, and I have no construction.

- `blockSrc i` contains no boundary or corner point of the block. Both sources have strict inequalities
  (`outsideSource`: `‖p.2‖ < normalRadius`, base in the open `freeBase`; `diskSource`: `dist < 1/2`,
  `‖p.2‖ < normalRadius`), and `blockMap` is typed into `blockInterior sign = (boundarySet sign)ᶜ`.
- PROVED (`StageInterior`): for `d ≤ m` the block interior is open in `Stage T m`, the block map is an open
  embedding on it, distinct blocks have disjoint interior images, and no interior point lies in `blockBoundary`
  (so none lies in `physicalBoundary`). Hence the `block_charts` clause constrains the smooth structure only on
  an open subset that misses the boundary and every seam.
- PROVED (`CanonCharts`): the canonical charts are pairwise smoothly compatible in the Stage.
- ARGUED: the rest of the Stage is a topological 4-manifold with boundary `physicalBoundary` (the accepted
  `correctedFiniteAtlasTarget_holds` proves this for one parent with its children), and a smooth structure
  restricting to a given one on the open block interiors needs only charts that are homeomorphisms and are
  diffeomorphisms on the open pieces. Corner rounding gives such charts (section 4). The requirement
  "boundary = `physicalBoundary`" is the correct topological boundary: seam rims are boundary points (a
  three-quarter space), open seam points are interior points.
- Consequence: no refutation module and no `SmoothStageR4Target.lean` were written. The consumers
  (`GeometricTower`, `SBDefiningData`, the row-4 targets) keep the revision-3 statement.

## 1. Why every seam statement must be relative

The union of the block boundaries of the Stage is connected through each seam rim. An open neighbourhood of a
closed seam therefore meets the remaining charts in physical-boundary points (the parent boundary just outside
the rim, the child normal sheet just above the rim). The canonical charts contain no boundary point, so
compatibility there cannot be derived from them. A seam statement with only `T, m, d, w` as inputs and an
existential atlas cannot be assembled. This is the gap behind the Codex stop, in addition to the missing parent
formula.

The frozen design therefore has three layers (`source/SmoothStageTargets.lean`):

| Object | Role |
|---|---|
| `StageBase T m` | smooth half-space structure on the complement of all closed seams, compatible with `canonChart` |
| `SeamCollar B s` | explicit two-sided collar `Γ` of the closed seam `s`, with two piece charts compatible with `B` |
| `RoundedSeam B s` | charts covering the closed seam, off the other seams, compatible with `B` |

- `smoothStage_of_seams` (PROVED): `B` and a `RoundedSeam B s` for every `s` give `SmoothStage T m`.
- `singleSeamRoundingTarget` (OPEN): `SeamCollar B s → Nonempty (RoundedSeam B s)`. Model calculus only.
- `stageBaseTarget` (OPEN): a base with a collar at every seam. All block geometry is here.

## 2. Fixed relative coordinates and the explicit neighbourhood

Fix a seam `s = (d, w)`, `d < m`. Notation: parent `v = (T.children d w).1`, port `k = (T.children d w).2`,
`N = T.kinkCount (d+1) w`, `r = normalRadius`, `R = outerRadius N = 4(N+1)`,
`δ = ExplicitFiniteGeneratorTubes.radius (T.sign d v) k` (`s.delta`), `tw = correction (T.sign (d+1) w)`.

A model point is `q = (x, ζ) ∈ ℂ × ℂ`: `Re x` is the real lift of the phase `τ`, `Im x` the signed depth
(`≤ 0` parent, `≥ 0` child), `ζ` the transverse tube coordinate, related to the child normal by `η = (r/δ)ζ`.

```
seamModel δ ε     = {q | |Im x| < ε ∧ ‖ζ‖ < δ + ε ∧ (Im x ≤ 0 ∨ ‖ζ‖ ≤ δ)}
seamModelCore δ   = {q | Im x = 0 ∧ ‖ζ‖ ≤ δ}                      -- the closed seam
seamModelBoundary = {q | (Im x = 0 ∧ δ ≤ ‖ζ‖) ∨ (0 ≤ Im x ∧ ‖ζ‖ = δ)}
U = Γ '' seamModel δ ε                                              -- the explicit open neighbourhood
```

`SeamCollar` requires of `Γ : ℂ × ℂ → Stage T m`: period 1 in `Re x`; injective modulo that period; an open
embedding on every phase window `|Re x − τ₀| < 1/4` (so `U` is open); the depth-zero trace is the original
corrected mark at `(circleCoordinate N).symm (Re x)` with normal `(r/δ)ζ`; `U` meets the closed seams only in
the core; `Γ q ∈ physicalBoundary ↔ q ∈ seamModelBoundary`.

### 2.1 Child inclusion (complete formula)

For `Im x > 0`:

```
Γ q = blockIn (d+1) w (outsideInclusion (base, normal))
base   = (R − Im x) • e(Re x)                    e(τ) = exp(2πiτ)
normal = e(Re x)^tw * ((r/δ) • ζ)
```

This is `childCoord` (frozen here, same formula as `ThreeStageSmoothAtlas.childCoord`). For `‖ζ‖ < δ` the point
is the canonical outside chart of the child at `childCoord q` (`SeamCollar.child_interior`). At `Im x = 0` it is
`correctedMark` (`correctedMark (z, n) = outerMark (z, phase(θ z)^tw · n)`). Suppliers: the child half of
`outsideArcSeamChart_holds`; `ExplicitFiniteTubeProtection.disjoint_tube_outerCollar` keeps the child's own tubes
out of the collar, so `ε` can be any number below the width of `FiniteChildOuterCollar.collar` and below `δ`.

### 2.2 Parent inclusion on `Im x ≤ 0` (what the Codex plan left open)

For `‖ζ‖ < δ` the three-stage work already contains one continuous map, given by three exact formulas that
agree on their overlaps. Write `D = −Im x ≥ 0`, `sign = T.sign d v k`.

| Region of `τ = Re x` | Parent point | Source of the formula |
|---|---|---|
| outside arc, away from the junction cones | `outsideChart` at `parentCoord q = (blockCenter k + gamma(2−2τ, Re ζ), (r − D)·exp(i·normalAngle sign (2−2τ) (Re ζ) (Im ζ)))` | `SeamTarget.lean`, `outsideArcSeamChart_holds` |
| local arc, away from the junction cones | `localInclusion` of `collarReal sign ((τ, ζ), D)`; radii `r + (±σ + √(σ²+D²))/2 − D` | `HalfCollarTarget.lean`, `localArcHalfCollar_holds`, `localArcCollarInj_holds` |
| the cones at `τ = 1/2` and `τ = 0 ≡ 1` | `diskChart (k, j)` at `jParent q = jDisk (jLocal + jWeight·(jOut − jLocal))`, `jWeight = 1 − smoothTransition(2 s_j (τ − τ_j)/D)` | `JunctionTarget.lean`, `seamJunction_holds` |

`jParent` equals `parentCoord` exactly for `s_j(τ − τ_j) ≤ 0` and `collarReal` exactly for
`s_j(τ − τ_j) ≥ D/2`. So the parent inclusion on the open tube is `Γ⁻ = ` these three formulas, for all phases.
Those theorems are stated for depth `1 ↔ 2` of a three-stage tower; the formulas depend only on
`(sign, k, N, tw)`, so the transport to `(d, d+1)` of `Stage T m` is a carrier lemma (PROOF_DAG A5).

The extension to `δ ≤ ‖ζ‖ < δ + ε` is NEW and is the main open design item. Requirements:

1. Depth zero, `‖ζ‖ ≤ δ`: unchanged (the original `explicitAttachMap`, with its piecewise-linear weight, its
   graph breakpoints for negative kinks, the concave corner at `σ = 0` and the speed jump at the junctions).
2. Depth zero, `‖ζ‖ > δ`: a parametrisation of the parent boundary that is smooth with respect to the off-seam
   structure `B`. The original formulas continued verbatim are only piecewise smooth there (the breaks
   `σ = ±gap/2`, `t = π/2, 3π/2` and the junction slices continue across the rim), so verbatim continuation is
   NOT compatible with any base whose boundary structure is the natural sheet structure.
3. Negative depth: smooth with smooth inverse, as now.

Proposed formula (ARGUED, not compiled): keep the true depth `D` in the radii `collarRadius1/2` and in
`(r − D)`, and replace the regularisation parameter of `smoothWeight`, `smoothGraph` and of the junction cone
weight by

```
D̃(D, ζ) = √(D² + λ(‖ζ‖)²),   λ = 0 on [0, δ],  λ > 0 on (δ, δ+ε),  λ smooth and flat at δ, |λ'| small.
```

For `‖ζ‖ ≤ δ` nothing changes. For `‖ζ‖ > δ` every regularised expression is smooth up to depth zero. The radii
`(σ, D) ↦ (ρ₁, ρ₂)` are the natural rounding coordinates of the concave corner torus (`collarRadialInv` is the
inverse, smooth off `σ = D = 0`), so away from the corner they agree with the radial sheet structure as
structures. Injectivity needs a new estimate: `∂/∂D̃` of each regularised map is bounded by 1 and the maps are
uniformly bi-Lipschitz in `(τ, ζ)`, so a small `|λ'|` keeps them injective. Margins to be checked (UNVERIFIED):
`gammaJacobianTarget` gives invertibility for `|u| < 1/16` and `δ < 1/16`; the tube margin of
`ExplicitFiniteTubeProtection`; `disjoint_explicitAttachMaps`; the common box of `CorrectedAtlasParent`
(`ρ > normalRadius` in child units) shows that the explicit tube extends past the rim as an open embedding in
the C⁰ category.

## 3. The two piece charts of a collar

They are data of `SeamCollar` and are the only contact between a seam and the base.

```
parentPiece = seamModel ∩ {Im x < 0 ∨ δ < ‖ζ‖}         parentChart τ₀ (Γ q) = (−Im x, Re x, Re ζ, Im ζ)
childPiece θ₀ = seamModel ∩ {0 < Im x, ζ·e^{−iθ₀} ∈ slitPlane}
                                                        childChart τ₀ θ₀ (Γ q) = (δ − ‖ζ‖, Re x, Im x, argNear θ₀ ζ)
```

Both must be compatible with every chart of `B` (`parentChart_base`, `childChart_base`).

## 4. Rounding in the fixed relative coordinates (`singleSeamRoundingTarget`)

Charts of the rounded seam, all written in `q = (x, ζ)`:

- Crossing charts, on `Γ '' ({‖ζ‖ < δ} ∩ phaseWindow τ₀)`: the `AmbientPatch.half` of `Γ` restricted to that
  open subset of `ℂ × ℂ`. Two windows differ by an integer translation of `Re x` (`inj`), so
  `AmbientPatch.half_compat` applies with `τ = ` that translation.
- Rim charts, on `Γ '' ({δ − ε < ‖ζ‖} ∩ phaseWindow τ₀ ∩ angular window θ₀)`. Put `ρ = ‖ζ‖ − δ`, `σ = Im x`.
  The model is the sector `{σ ≤ 0 ∨ ρ ≤ 0}` in the `(ρ, σ)` plane. With

  ```
  u = −(ρ + iσ)·e^{−iπ/4}        (the missing open quadrant is a neighbourhood of the negative real axis)
  w = u^{2/3}  (principal branch, 0 ↦ 0)
  rim chart (Γ q) = (Re w, Re x, Im w, argNear θ₀ ζ)
  ```

  the sector `|arg u| ≤ 3π/4` goes homeomorphically onto the closed right half-plane, with inverse `w ↦ w^{3/2}`.
  Both maps are real-analytic off `0`. `Re w = 0` exactly on `seamModelBoundary`, which gives `reads` from
  `SeamCollar.boundary`.
- Compatibility. Rim–rim transitions are translations in `Re x` and in the angle. Rim–crossing transitions
  live on `δ − ε < ‖ζ‖ < δ`, where `u ≠ 0` and polar coordinates of `ζ` are smooth. Rim and crossing charts
  against `parentChart` and `childChart`: the maps `(ρ, σ) ↦ w` and back are smooth as maps of
  half-spaces away from `u = 0`, and `u = 0` is a seam point, which lies in no base chart (`B.off_seams`).
  Against a base chart `f` at a point `z = Γ q` off the seams: `q` is in `parentPiece`, or in a `childPiece`, or
  has `Im x > 0, ζ = 0`; use `compat_of_local` through `parentChart`, `childChart`, or the canonical outside
  chart of the child (`child_interior` and `B.canon`).
- No two-collar comparison occurs: every chart of one seam uses the same `Γ`. This is why the collar must be a
  single map around the whole circle, and why the cone weights of `jParent` matter.

## 5. Assembly (PROVED)

`smoothStageOf B R`: the atlas is `canonChart` for every block and label, the charts of `B`, and the charts of
every `R s`. Pairwise compatibility:

| Pair | Reason |
|---|---|
| canonical / canonical | `canon_compat` (original block transitions; disjoint interiors) |
| base / canonical, base / base | fields of `StageBase` |
| seam / base | `RoundedSeam.base` |
| seam / canonical | locality through `B`: a block-interior point is off every seam |
| seam `s` / seam `s' ≠ s` | locality through `B`: a common point is off every seam (`off_others`) |

Coverage: a seam point lies in a seam chart, any other point in a base chart. The boundary is read by every
chart (`boundaryOf`), with no appeal to chart independence. `block_charts` is `AmbientPatch.diffeoOf`.
The seam neighbourhoods need not be disjoint; they only have to avoid the other closed seams.

## 6. The base (`stageBaseTarget`), tree-free plan (ARGUED)

One block `FiniteKinkPlumbing.Space sign`, charts at boundary points off the closed tubes and, for a non-root
block, off the outer face:

1. Outside normal sheet: `(h, base, θ) ↦ outsideInclusion (base, (r − h)e^{iθ})`.
2. Plumbing sheets and the concave corner torus of kink `k`: `(D, σ, α₁, α₂) ↦ (ρ₁(D,σ)e^{iα₁}, ρ₂(D,σ)e^{iα₂})`
   with `ρ₁ = collarRadius1 D σ`, `ρ₂ = collarRadius2 D σ`. One formula for both sheets and the corner.
3. Root only: the outer face `‖base‖ = R` and the convex rim, rounded by `z ↦ z²` in the quadrant
   `(R − ‖base‖, r − ‖normal‖)`.
4. Near each tube, out to radius `δ + ε`: the parent piece chart of section 3.

Chart 4 is compatible with charts 1 and 2 outside the rim only if the collar uses the regularisation `D̃` of
section 2.2 (or another device with the same effect). Charts 1 and 2 agree as structures across the port faces (affine port gluing,
`FiniteOrientationTransitions.chartMap_overlap_transition`). Coverage of the boundary can follow
`FiniteBoundaryRegularCover.every_original_boundary_point`. The `C⁰` charts of
`actual_finite_regular_boundary_atlas` are not smooth charts and are not reused as charts.
