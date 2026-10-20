# Blueprint — the actual boundary identification ψ (CL-ACTUAL-BOUNDARY-PSI, dispatch `74a9db1b9`)

Goal: `exists_actual_boundary_psi`, i.e. for each `s` a homeomorphism `ψ : actualBoundary s ≃ₜ BoundarySphere 1`
with

```
ψ (filledToSingle (outerIn a))              = parentOuter a                                  (whole torus)
ψ (filledToSingle (childPoint 0 (cofaceParam 0 a))) = cofaceParam 1 (signedTubeParam₀ (s xor true) (gauge rL rN a))
```

The gauge bits `rL rN` are COMPUTED by the construction (a per-sign table), not supplied. Then
`corrected_signed_framed_checkpoint` follows by the existing `framedFaceStatement_of_filledBoundary`.

## Shape of the construction

Build the inverse `Φ : BoundarySphere 1 → actualBoundary s` as an explicit continuous bijection. It is compact to T2,
so `Continuous.homeoOfEquivCompactToT2` gives ψ := Φ.symm. Φ is pasted on a closed cover of the target
`X = BoundarySphere 1 = P_X ∪ V_X`, where `P_X = {‖q‖ = 8}` and `V_X = D(8) × S¹_α`.

| target piece | Φ on it | status |
|---|---|---|
| `P_X = parentOuter(OuterTorus 1)` | forced: `parentOuter a ↦ filledToSingle (outerIn a)` = `lowerPoint (ballPoint (sideOf q) q v)`, `(q, v) = ((3/8)·a.1, phase(a.1)^{correction} · a.2)`, `correction = −2·(±1)` | CP1 (this round) |
| `W_X = T(Parameters)` | forced: `T a ↦` child cell `(a.2/2, r·e^{i a.1})`; its corner `‖a.2‖ = 2` is the folded tube point `lowerPoint (ballTube (t(a), r e^{i a.1}))` | CP1 (this round) |
| exterior `R_X = V_X − int W_X` | the Whitehead-link identification onto `lowerPoint(M-region off the open sub-tube)/fold` | CP1→CP2, below |

Well-posedness (proved in CP1): `‖(T a).1‖ = 4‖tubeChart(·).2‖ ≤ 2 < 8`, so the target coface misses `P_X`. On the
source side the coface already misses the parent torus (CP1 of the earlier packet).

## The exterior: one meridian disk on each side, then a ball

- **Target meridian disk** `Σ_X = D(8) × {π}`. At `α = π` both strands are straight: `WI = 1/4`, frame `AI = 0`,
  base `±1`, cross-section radius `8·wtr`. Slab `N_X = D(8) × [π−δ, π+δ]`. The rest
  `B_X = D(8) × [π+δ, 3π−δ]` is a ball containing W's clasp: hooks A and B in the window around `α ≡ 0`
  (`WhiteheadHookSliceGeometry` classifies the slices).
- **Source meridian disk** `Σ_Y` is the library's capped compression (`GeneratorCompression…`,
  `GeneratorWholeCompressionDisk.spanningDisk`):
  - the actual cut Seifert surface `{v = normalRadius·surfacePhase(q)}` (`GeneratorSeifertSurface.outsideCondition`,
    pair-of-pants phase);
  - the local Hopf band (`localCondition`);
  - two zero-child caps, i.e. two meridian disks of the coface.

  Its boundary is the corrected outer longitude. A product neighbourhood comes from the phase family
  `α_Y = arg v − arg surfacePhase(q)`, constant shifts of the same graph; on the tube `α_Y = Im w`.
- **E1 (slab map).** `N_X → N(Σ_Y)` is a product map in the phase coordinate. W's two straight pieces go to the
  coface collars over the two caps. **The gauge bits are read off here:**
  - `rL`: the strand-I direction against the cap's ribbon direction;
  - `rN`: the tubeChart frame against the caps' upper-semicircle orientation.
- **E2 (clasp ball).** `B_X → B_Y`, two balls, each with a clasp tangle whose arcs are forced. Reduce to explicit
  data near the tangle:
  - cut each side by its level disk through the clasp into two trivial tangles;
  - take explicit bridge disks and collars;
  - fill the complementary 3-balls with the library 3D Schoenflies (`WholeChartStraightening`) plus cone extension.
- **CP2 (glue).** Paste on `{P_X, W_X, N_X ∩ R_X, B_X ∩ R_X}`. Check every seam: `∂P_X`, `∂W_X`, the two slab faces,
  and the feet fold. Surjectivity uses `filledBoundary_eq_union`; injectivity is piecewise plus seams.

## First missing equations, in order

1. Explicit embedding of the phase product neighbourhood of the capped compression (from its `GeneratorCompression…`
   pieces) and its exact intersection with the coface collars.
2. The target slab map with exact W-strand parameters at `α = π` (from `tubeChart_arcI/arcIII`).
3. The clasp-ball identification (E2).

Honest scale: several thousand Lean lines over several checkpoints. No step is "automatic from S³".

## Refinement after CP1 part 1 (`ab09cbe7e`)

- **Source meridian disk, exactly.** The library capped compression lives in the SAME `RestrictedFilled`:
  `GeneratorCompressionSphere.cancellation := SingleKinkCancellation.cancellation`, valid because
  `tubeRadius < ExplicitProtectedTube.radius`.
  - The kept Seifert surface is glued along the two tube longitudes `restrictedTube (θ, ±r)` (`keptAttach`).
  - The two caps are child cells `(d, endNormal b)` with `endNormal b = ±r` (`capMap`). In coface parameters they
    are the meridian disks at `u = 0` (`w = r`) and `u = π` (`w = −r`).
- **Target meridian disk.** With `sOf π = π` (arc I) and `sOf 0 = 2π` (arc III), the forced images
  `T(π, ·)` and `T(0, ·)` are FLAT meridian disks:
  - `T(π, ·)`: around base `+1` at `α = ΘI(π) = π + 3/4`;
  - `T(0, ·)`: around base `−1` at `α = ΘIII(2π) = π − 3/4`.

  Both have radius `4·2·wtr = 1/32`, since `WI = ±1/4` and the frame angle is 0 there. So the target meridian disk
  is a GRAPH `Σ'_X = {α = f(q)}` over `D(8)`:
  - `f ≡ π + 3/4` on the strand-I disk and `f ≡ π − 3/4` on the strand-III disk;
  - `f` on `‖q‖ = 8` is read from the source Seifert boundary through the forced parent map.

  Its slab is `{α ∈ f(q) + [−δ, δ]}`.
- **Gauge computation route.** The slab normal direction must be ONE orientation along the whole meridian disk:
  - Near `∂P`, the source phase `α_Y = arg v − arg surfacePhase(q)` increases with the target normal angle, by
    `sourceOuter_v`: `v = phase^{correction} · a.2`.
  - At the caps, the source `α_Y = Im w = r sin u` has `dα_Y/du = ±r` (at `u = 0` and `π`).
  - The target `dα/du` is `+4` (arc I) and `−4` (arc III).

  Matching all three fixes the longitude bit `rL`; on this sketch `rL = true`, still to be confirmed against the
  exact `phaseConstant`/`epsilon` conventions. The cap disk orientation against the tubeChart frame (`frameMap`
  with the strand flag, and the `xor s true` conjugation) fixes `rN`. The table is produced per sign `s`.
- **Exterior after the slab.** Both complements are balls holding a two-arc clasp tangle.
  - Source: the two coface hooks around `u = ±π/2`, where `α_Y = ±r` is extremal.
  - Target: arc `u ∈ [π, 2π]` through hook A, and arc `u ∈ [0, π]` through hook B.

  This is the E2 identification.

## Refinement after E1 part 1 (`1c512e661`)

- **Source exterior in plumbing coordinates.** Take outside coordinates `(q, v)` with `|v| = normalRadius` and the
  Seifert phase `α_Y = arg v - arg sp(q)`. Then the source exterior is `(PP × S¹ - tube)/G`:
  - `PP = D(3)` minus the two port disks.
  - The port tori are glued by `G_α(θ₁) = ±α + pc - θ₁`. The monodromy of the page fibration is a Dehn twist `τ_c`
    along the port curve.
  - With a footprint-wide phase, the tube is the round tube `{(γ(t,u), v) : u² + v² ≤ r²}` around `γ_PP × {0}`
    (`outsidePoint_normal`).
- **Source tangle ball.** Cut off the slab `|α_Y| ≤ δ`. What remains is `F × I ∪ h_∩ ∪ h_∪`, where `F` is the punctured
  torus page, `h_∩` is attached along `γ × 0` and `h_∪` along `τ⁻¹γ × 1`.
- **Target clasp window** (`α ∈ [θB - η, θA + η]`, below the connectors).
  - The ∩ (both legs plus hook A) lies in the plane `Im q = 0`.
  - The ∪ (legs at `±i` plus hook B) lies in the plane `Re q = 0`. This uses `tubeChart_hookA/B` and `WI = liq` for
    `θ < 3/8 - 1/128`.
  - `D_A := {Im q = 0} - (C_∩ ∪ ∩-tube)` and `D_B := {Re q = 0} - (C_∪ ∪ ∪-tube)` are DISJOINT planar meridian disks of
    the clasp complement. On the axis, `D_A` lies above hook A and `D_B` below hook B. Their intersection numbers with
    the meridians `(x, y)` form the identity matrix, so cutting along them gives a 3-cell.
  - The capping disks meet along the axis segment `σ` between the hook tips: `C_∩ ∩ C_∪ = σ`.
- **E2 correspondence.**
  - `C_∩ ∩ H ↔ τ⁻¹γ × I` and `C_∪ ∩ H ↔ γ × I`. These two vertical annuli meet along `{p₀} × I ↔ σ`.
  - `D_A, D_B ↔ a₁ × I, a₂ × I`.
  - The four quadrants `{±Re q > 0, ±Im q > 0}` of the window correspond to the four product pieces `F_i × I`. Each
    quadrant's product structure rotates from the face `Im q = 0` to the face `Re q = 0` near the axis; this is the
    clasp's twist.
  - Collars of `W` and of the coface are explicit on both sides: `tubeChart` for `|ζ| < 3`, and the actual tube for
    `r ≤ |w| ≤ ExplicitPeriodicTube.radius`.
- **Gauge.**
  - `rL = true` is forced locally (`coorient_true`/`coorient_false`).
  - `rN = s` is tentative. It comes from the ribbon frame at the fold being negatively oriented, together with the cap
    bases `-lq - wtr·conj ζ` and `lq + wtr·ζ` and the `xor s true` conjugation.

## Refinement after E1.2′ (`570d8f9cf`, receipt 51): flat target levels, tilted source levels

- **Exact obstruction to untilted slabs.** On a flat target level `θ ∈ [1/4, 2π - 1/4]` the tube is two horizontal
  `arcMap` disks:
  - arc III at `u = vR θ = (θ - π + 3/4)/4`;
  - arc I at `u = π - vL θ`, with `vL θ = (θ - π - 3/4)/4` (`rL = true`).

  A one-phase source surface (meridians `u`, `π - u`) therefore meets arc III and arc I at target heights `3/2` apart.
  That exceeds the connector-free `∪`-leg interval `(-15/128, 3/8 - 1/128)`, so one connector always falls in the window.
- **E1 (big slab, level-preserving).**
  - Target: `D(8) × {θ}` minus the two arc disks, for `θ ∈ [1/4, 2π - 1/4]`.
  - Source: the tilted level `slabMap θ` over the kept page, plus the meridian cells `capSlab θ b`. The heights are
    `ρ sin vR` (right) and `ρ sin vL` (left), and the forced parent phase `θ` far away.
  - The map is `(q, θ) ↦ slabMap θ (Λ_θ q)`. The only existential part is a planar pants homeomorphism `Λ₀`, with
    prescribed values on three circles.
- **E2 (window).** `D(8) × [-1/4, 1/4]`: both hooks, no connectors.
  - Target: four quadrant cells by `Im q = 0` and `Re q = 0` (hook A and the `∩`-legs lie in the first plane, hook B
    and the `∪`-legs in the second). Each is an explicit product, since its bites hang off its faces.
  - Source: the flow window `F × I` with two domes (along `γ` at the bottom and `τ⁻¹γ` at the top). The walls are over
    parallel copies `γ_x`, `τ⁻¹γ_x'` (transverse once, inside the twist region) and two arcs `a₁`, `a₂`.
  - Cone extension in each cell. Brown (`exists_side_disks_of_height_collar`) is only the fallback.
- **Source structure (library flow).** `parentAction` has period `2π` on the page. Its time-`2π` map is a twist
  supported in the plumbing region (`localAction` weights). The 2π page law is `boundaryAction_page_eq`. So
  `M ∖ P` is the mapping torus of `τ = flow(2π)` on the page.

## E1.3b (receipt 53): the big slab map is conditional on one planar pants map

- `slabPoint Λ θ q = lower (slabMap θ (Λ (levelNormal θ q)))` is continuous and injective on the slab domain. It meets
  the coface edge exactly in `smallSourceCoface (π - vL θ, z)` and `smallSourceCoface (vR θ, z)`, and the parent rim in
  `smallSourceOuter (q, nr·e^{iθ})`.
- What remains on the E1 side:
  - **E1.3c**: construct `Λ : PantsMap s s`, i.e. a continuous injection `refPants → kept page` with the three
    prescribed boundary parametrizations.
  - **E1.4**: the slab image and its membership in `radiusBoundary`.
- The `rN` bit of `Λ` is the orientation-consistency condition on those three parametrizations.

## E1.3c design: constructing `Λ : PantsMap s rN` with library planar topology only

All tools below are existing library theorems. Only the bookkeeping is new.

### 1. Planar model

`Φ := GeneratorWholeCompressionDisk.diskPlane` at radius `ρ`. It is the library's homeomorphism of the capped
compression onto `D(4)`. Hypotheses: `ρ < π`, `ρ < protected radius`, `ρ ≤ ribbon radius`.

- `Φ` is literal on the outside kept piece: the base coordinate, `keptPlane`. So the page outer circle is `|z| = 3`
  pointwise.
- The outer annulus goes to `3 ≤ |z| ≤ 4`.
- The central piece (local kept part and both caps) goes onto `N` = port disks ∪ ribbon strip, through an existential
  Schoenflies map.
- `CapA := Φ(cap false)` is attached at the left edge `x = -ρ`, the upper (outer) ribbon edge `u = -ρ`.
- `CapB := Φ(cap true)` is attached at the right edge, the inner edge `u = +ρ`.
- Both are closed Jordan domains inside `N`. The kept page is `K_Φ = D(3) - (CapA° ∪ CapB°)`.

### 2. Straightening

The round targets are `B_A = closedBall(3/8, 3/256)` and `B_B = closedBall(-3/8, 3/256)`, i.e. `(3/8)·` the reference
holes. Both lie outside `N`.

`G := twist_B ∘ e_B ∘ twist_A ∘ e_A`, built as follows.

- `e_A := Homeomorph.exists_image_closed_region_eqOn_compl`, applied in `U = ball(0,3) - CapB`. It sends `CapA` to
  `B_A`, and is the identity off `U`.
- `twist_A` is supported in a round collar of `B_A`. It comes from `exists_homeomorph_cylinder_of_same_orientation`
  plus a cone extension, and makes `G ∘ Φ ∘ leftEdge = (3/8)·refHoleI`.
- `e_B` and `twist_B` are built the same way, with `U = ball(0,3) - (collar of B_A)`.
- `G` is compactly supported and fixes `|z| = 3` pointwise.

### 3. Orientation, which is the rN bit

Each twist needs the induced circle map to be increasing. This is decided locally at the arch top `t = 1/2`, where the
ribbon edge is literal and `∂CapA` coincides with the edge.

- Charts: `κ(x,h) = γ(1/2 + x, -ρ - h)` is the ribbon map. Its Jacobian at `t = 1/2` is
  `2(3/2 - (9/4)pr·sin(u/2))·((7/8)pr·sin(u/2) + 1/4) > 0`. On the round side, use the polar chart of `B_A`.
- Library theorems used:
  - `LocalDegree.embeddingOrientationParity_eq_of_boundary_trace`;
  - `euclideanLocalDegree_sub_eq_one_of_eqOn_compl_isCompact` (`G` has degree 1);
  - parity composition.
- Together they give the monotone direction of the trace `t ↦ arg(G(γ(t, -ρ)))`.
- For hole III the edge chart `γ(1/2 + x, ρ + h)` has the opposite parity, and `refHoleIII` carries one extra conj. So
  ONE `rN`, chosen classically, makes both twists possible. Whether it equals `s` is not needed, because the gauge bits
  are existential.

### 4. The pants map

`Λ q := Φ⁻¹(G⁻¹((3/8)·q))`, read back as a kept page point through `compressionMap` and the lower closed embedding.

- The outer values hold because `G` fixes `|z| = 3` and `Φ` is literal there.
- The hole values hold by the twists.
- Continuity and injectivity follow by composition.
- Membership in the kept page holds because the points avoid the open caps and the open outer annulus.

## E2 restated after E1 (receipts 51–58): two genus-2 handlebodies with fully prescribed boundary maps

### The coface

The coface is `D²_z × S¹_u`: the handle's core disks, one per meridian angle `u`.
- The boundary circle `‖z‖ = 2` runs along the LOOP `γ`; loop angle `z/2`, through `loopOf`.
- In the target, `{u} × D²_z` is the round hole of radius `1/32`, so ∂(hole) is the loop direction.

### The window coface ranges

- Hook A, the `∩` range: `u ∈ [0.910, 2.606]`. Both ends lie in the FLOOR level `θ = 2π - 1/4`: arc III ends at
  `vR(2π-1/4) = 0.910`, and arc I starts at `π - vL(2π-1/4) = 2.606`.
- Hook B, the `∪` range: `u ∈ [4.052, 5.748]`. Both ends lie in the CEILING level `θ = 1/4`.
- **Target.** `W_t = D(8) × [-1/4, 1/4]` minus the hooks. Hook A is `D²_z × [0.910, 2.606]`, rising from the floor's
  two holes; hook B hangs from the ceiling.
- **Source.** `W_s` is the flow column between the slab levels `θ = 2π - 1/4` (floor) and `θ = 1/4 + 2π` (ceiling,
  through the monodromy `τ = flow(2π)`).
  - Near the band the column is LONG: heights from `0.79ρ` up through `π` to `2π - 0.51ρ`. Far from the band it is
    short: `[2π - 1/4, 2π + 1/4]`.
  - Its bottom is the kept page at the floor level, plus the tube-top annulus `loop × [0.910, 2.606]`. This is the
    band pushed up by the flow, i.e. the attaching annulus of the coface's `∩` part.
  - Its top is the kept page at the ceiling level plus the tube-bottom annulus, both read through `τ`.
  - So `W_s ≅ F × I`, where `F` is the full page (a punctured torus).

### Boundaries

Both boundaries are `floor ∪ (annulus A) ∪ ceiling ∪ (annulus B) ∪ outer annulus`.
- `χ = -1 - 1 + 0 = -2`, so genus 2.
- The boundary map is FULLY prescribed:
  - floor and ceiling: `slabPoint` at `θ = 2π - 1/4` and `1/4`, the SAME `Λ` through `levelNormal`;
  - annuli: `smallSourceCoface`;
  - outer annulus: `smallSourceOuter`.

### Extension criterion

The map extends to a homeomorphism `W_t → W_s` iff it carries a meridian system to a meridian system. Equivalently,
both are products over `F` with bottom-to-top transports `μ_t` and `τ`, and the extension exists iff
`[levelNormal_{1/4} ∘ levelNormal_{2π-1/4}⁻¹ ∘ μ_t] = [Λ⁻¹ τ Λ]` in `MCG(F, ∂F)`. The class `[Λ⁻¹ τ Λ]` does not depend
on `Λ`, because on the pants part `Λ` is fixed by its boundary values, up to `MCG(pants, ∂) = Z³`, which is central.
This is the precise consistency check. If it fails, the prescribed framing or gauge is inconsistent, and the honest
outcome is a precise mathematical-error report, not a weaker target.

### Implementation route

1. **Source product chart of `W_s`.** Full-page coordinates are `Λ` on the kept page, and the explicit band
   `pageChart (z, x)`, `|x| < ρ`. The flow time is normalized between the two slab levels, using the explicit
   `pageHgt`/`pageStr`.
2. **Target straightening of `W_t` to `F × I`.** Use explicit level-wise maps away from the hook tips. At the two tips
   (one maximum, one minimum of the height on the hook cores), use the meridian disks `D_A ⊂ {Im q = 0}` and
   `D_B ⊂ {Re q = 0}` and the cell and cone route.
3. **Compute `μ_t` and `τ`** (the library local twist on the page), and check the class equation.
4. **Isotopy and extension.** With the classes equal, an isotopy rel boundary gives the level-wise window map.
   Alternatively: cut along the meridian disks into 3-balls, fill each by a cone, and paste.
