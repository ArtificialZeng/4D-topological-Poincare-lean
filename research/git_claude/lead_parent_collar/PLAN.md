# PLAN — LEAD-CL-PARENT-COLLAR: the extended parent collar `Γ⁻` (SmoothStage A2/A3)

2026-11-13, Claude (Opus 5.5). Status words: PROVED = official build in this scope (receipt in `build/`);
ARGUED = mathematics only; UNVERIFIED = not checked against the sources. The original theorem is INCOMPLETE.

## 0. Notation

Seam `s = (d, w)`, parent block `Space sign`, port `k`, child count `N`, `negative = sign k`, `δ = radius sign k`
(`< 1/16`, `gammaJacobian_holds`), `r = normalRadius = 1/8`, `gap = 1/8`, `ε_ = epsilon negative = ±1`,
`pc = phaseConstant negative`, `L₀ = leftParameter`, `R₀ = rightParameter`. A model point is `q = (x, ζ)`,
`τ = Re x`, `D = −Im x ≥ 0` (parent depth). We fix `ε` with `0 < ε < δ` and `δ + ε ≤ 1/16` (possible since
`δ < 1/16`), so every model point has `|Im ζ| ≤ ‖ζ‖ < 1/16 =: h`.

## 1. The regularisation profile and the regularised depth

`λ : ℝ → ℝ` with: `C^∞`; `λ = 0` on `(−∞, δ]`; `λ > 0` on `(δ, ∞)`; `|λ s − λ s'| ≤ L |s − s'|` with
`L ≤ 1/4`; `λ ≤ κ` (small, see §5). Example: `λ s = c · smoothTransition((s − δ)/ε)`, `c` small (the Lipschitz
constant of `smoothTransition` is finite by compactness of `[0,1]` and constancy outside). `s ↦ λ‖ζ‖` is
`C^∞` on all of `ℂ` because `λ` vanishes near `[0, δ]`.

```
D̃(D, ζ) = √(D² + λ(‖ζ‖)²)            (regDepth)
```
`D̃ ≥ |D|`, `D̃ = D` on `‖ζ‖ ≤ δ, D ≥ 0` (core preservation, also `RevParentRegularization`),
`|D̃(D,ζ) − D̃(D,ζ')| ≤ |λ‖ζ‖ − λ‖ζ'‖| ≤ L |‖ζ‖ − ‖ζ'‖|`, and `D̃ > 0` iff `D ≠ 0 ∨ ‖ζ‖ > δ`.
`D̃ = 0` iff `D = 0 ∧ ‖ζ‖ ≤ δ`: exactly the closed seam core. `D̃` is `C^∞` on `{D̃ > 0}`, which contains
the whole open annulus `{δ < ‖ζ‖}` at ALL depths `D ∈ ℝ` (so also slightly "outside" the block: this is what
"smooth with boundary" needs).

**Rule.** The regularised depth `D̃` replaces `d` in every REGULARISATION parameter (`smoothGraph`,
`smoothWeight` inside `collarBase`/`collarAngle`, and the cone weight). The TRUE depth `D` stays in every RADIUS
(`collarRadius1/2 D σ`, and `r − D` in `parentCoord`). For `λ = 0` this is literally the old formula.

## 2. The corrected formula on the full parent side `{−ε < Im x ≤ 0, ‖ζ‖ < δ + ε}`

Corner coordinates of the local collar (the A1 corner/sheet chart coordinates `(D, σ, α₁, α₂)`):
```
u = lineMap L₀ R₀ (2τ)
b = collarBase negative D̃ (u, Re ζ)                       -- (σ, β)
a = collarAngle negative D̃ (b.1, b.2, Im ζ)              -- (σ, α₁, α₂)
collarCoordR q = (D, σ, α₁, α₂)                           [PCollStatements.collarCoordR]
collarRealR q  = (collarRadius1 D σ · e^{iα₁}, collarRadius2 D σ · e^{iα₂})   [collarRealR]
```
Junction `j` (port `(k, j)`, `X = τ − τ_j`, `s_j = jSide j`), in port polar coordinates:
```
jLocalR q = jLocal with D̃ in collarBase/smoothWeight, D in collarRadius1/2      [jLocalR]
jWeightR q = 1 − smoothTransition(2 s_j X / D̃)              if D̃ > 0
           = 1 if s_j X ≤ 0, 0 otherwise                       if D̃ = 0   (ZERO-DEPTH TRACE BRANCH)
jPolarR q = jLocalR q + jWeightR q · (jOut q − jLocalR q)                          [jPolarR]
```
The branch `D̃ = 0` is exactly the old `jWC` on the core (`jWC` already has this branch; the totalised
`x/0 = 0` value `jWeight = 1` of `RevParentRegularization` is never used). `jOut` is unchanged (`r + Im x = r − D`).

`Γ⁻ q` (block-valued `G q`, `τ` read mod 1 in `[−1/4, 3/4)` say):
| region | value |
|---|---|
| `D̃ = 0` (core, `D = 0, ‖ζ‖ ≤ δ`) | `explicitAttachMap sign (fun _ => N) k (circleCoordinate.symm τ, (r/δ)ζ)` (the original trace) |
| outside arc `τ ∈ [1/2, 1]`, `D̃ > 0` | `outsideInclusion` at `parentCoord q` (unchanged, no regularisation needed) |
| cone `0 ≤ s_j X ≤ D̃/2`, `D̃ > 0` | `cdisk sign (k, j)` at `jDisk (jPolarR q)` |
| local middle `D̃/2 ≤ τ ≤ 1/2 − D̃/2`, `D̃ > 0` | `localInclusion sign k (closedPlumbingHomeomorph.symm (collarRealR q))` |

Agreement on the closed region overlaps: `jWeightR = 1` for `s_j X ≤ 0` (= `jOut` = `parentCoord`) and `= 0` for
`s_j X ≥ D̃/2` (= `jLocalR`, = `collarRealR` through `patchCoord`, as `patchCoord_jLocal`); this is the
argument of `JunctionChartOpen` with `D` replaced by `D̃` in the cone width (ARGUED). Continuity at the core:
`collarRealR`, `jLocalR` are continuous in `D̃` down to `0`; `jWeightR·(jOut − jLocalR)` is continuous because
`jOut − jLocalR → 0` on the slice `X = 0` at `D̃ = 0` (same argument as the continuity of `jPolarC`), and the
`D̃ = 0` values are the original trace (`eam_jPoint`, `localArcFormula`, `outsideArcFormula_holds`).

## 3. The estimate that replaces the false unit bound

The review (`RevParentRegularization.weight_unit_bound_fails`) shows the scalar `smoothWeight` has parameter
slope up to `1/(2·gap) = 4`, not `≤ 1`. The correct estimate is for the FULL INVERSE CORNER COORDINATE MAP.
For `d ≥ 0` let
```
cornerInv negative d (σ, α₁, α₂) :  I = α₂ + ε_ α₁ − pc          (Im ζ; independent of d)
                                    β = α₁ − ε_ · smoothWeight d σ · I
                                    (u, Re ζ) = collarBaseInv negative d (σ, β)
```
`cornerInv d` is an exact left and right inverse of `(u, ζ) ↦ collarAngle d (collarBase d (u, Re ζ), Im ζ)` for
EVERY `d` (pure algebra, `ε_² = 1`).

**Estimate E (PROVED, `PCollEstimate.cornerInv_re_lip`).** For `d, d' ≥ 0` and every `y = (σ, α₁, α₂)`:
```
|Re ζ_d(y) − Re ζ_{d'}(y)| ≤ (1 + 16·|I(y)|) · |d − d'| .
```
Ingredients (all PROVED in `PCollEstimate`): for `0 ≤ d' ≤ d`, `0 ≤ √(a²+d²) − √(a²+d'²) ≤ d − d'` for every `a`
(`sq_mono`, `sq_up`: same sign for every `a`), hence `|smoothGraph d t − smoothGraph d' t| ≤ |d − d'|`;
`|smoothWeight d σ − smoothWeight d' σ| ≤ |d − d'|/(2 gap) = 4|d − d'|` (consistent with the review's
counterexample `1/4 ≤ 4·3/32`); `t ↦ t − smoothGraph d t` is 4-Lipschitz (`tgraph_lip`).
Negative sign: `Re ζ = β + σ − smoothGraph d (β − σ)`, slope `≤ 4·4|I| + 1`; positive sign: `Re ζ = 2β − π`,
slope `≤ 2·4|I|`. With `|I| < h = 1/16`: `K := 1 + 16h ≤ 2`.

(Forward direction, ARGUED only: `‖∂_d collarCoordR‖ ≤ 1/2 + 4|Im ζ| ≤ 1` — so PLAN 2.2's "bounded by 1" is
TRUE for the full forward coordinate map when `|Im ζ| ≤ 1/8`, but injectivity needs the inverse bound E.)

## 4. Why E gives injectivity, an open image, a smooth inverse, the boundary equivalence

**Injectivity (PROVED for the corner map, `PCollInj.collarCoordR_injective`).** If `collarCoordR q =
collarCoordR q'` then `D = D'`, `σ = σ'`, `I = Im ζ = Im ζ'`. Let `d = D̃(q)`, `d' = D̃(q')`. Then
`Re ζ = Re ζ_d(y)`, `Re ζ' = Re ζ_{d'}(y)` for the common `y`, so by E and §1:
`|Re ζ − Re ζ'| ≤ K |d − d'| ≤ K L |‖ζ‖ − ‖ζ'‖| ≤ K L |Re ζ − Re ζ'|` (equal imaginary parts). `K L ≤ 1/2 < 1`
forces `Re ζ = Re ζ'`, hence `d = d'`, and `cornerInv d` returns `u = u'`, so `τ = τ'`. This holds on the WHOLE
slab `{|Im ζ| ≤ h}` and all `D ∈ ℝ`, `τ ∈ ℝ` (no window, no smallness of `D`).

**Global inverse and open image (PROVED for the corner map, `PCollHomeo.pcollCornerHomeo_holds`).** Given `y` with `|I(y)| < h` and `D`, the map
`r ↦ Re ζ_{D̃(D, r + iI)}(y)` is a `KL`-contraction of `ℝ` (E plus §1). Its fixed point `r*(D, y)` is continuous
in `(D, y)` (uniform contraction), and `Q(D, y) = (cornerInv-u, r* + iI, D)` is a two-sided inverse of
`collarCoordR` between the slabs `{|Im ζ| < h}` and `{|α₂ + ε_α₁ − pc| < h}`. So `collarCoordR` is a homeomorphism
of these open slabs of `ℝ⁴` (PROVED: image of the slab = the open target slab, `cornerQ` continuous left inverse);
the image of every open subset of the slab is then open (ARGUED, one line from the two-sided inverse). Composing
with the A1 corner chart (polar coordinates with the true radii, which `collarRadialInv` inverts) gives the open
embedding into the block (ARGUED; needs the A1 corner chart as an open embedding of the block, not yet written).

**Smooth inverse.** On `{D̃ > 0}` `collarCoordR` is `C^∞`. Its derivative is block-triangular (`D`, `σ`, `I`
rows are explicit), and the remaining `Re ζ`-row is `1 − KL·(…)`-perturbed identity: the linearised fixed-point
map has norm `≤ KL < 1`, so the derivative is invertible; the inverse function theorem gives a `C^∞` local
inverse, which equals the continuous global inverse `Q`. (ARGUED.)

**Boundary.** The first corner coordinate is literally `D`; the A1 corner chart reads the block boundary as
`D = 0`. Outside arc: `‖normal‖ = r − D`. Cone: normal radius `ρ = r − D + (1 − w)(√(σ² + D²) − |σ|)/2 ≤ r − D/2`
for `D > 0` (ARGUED: uses that the old trace has `ρ = r` at the port). So `G q ∈ boundarySet ↔ D = 0`.

## 5. Junction and outside parts (what is still DESIGN work)

**ERRATUM (revision 2).** The junction paragraph below is WRONG (review F1): the new terms are not `O(L)`, and
the rev-1 cone is not injective for the positive sign. Superseded by `PLAN_R2.md` and `PCollStatementsR2.lean`.

- Outside arc: no change, `D̃` does not enter. Smooth with boundary against the A1 normal-sheet chart
  `(h, base, θ)` because `(τ, ζ) ↦ (gamma(2−2τ, Re ζ), normalAngle(…))` is a local diffeo on `|Re ζ| < 1/16`
  (`gammaJacobian_holds`; `∂θ/∂Im ζ = 1`). Injectivity across the arc as in `outsideArcSeamChart_holds`.
- Junction cone with `D̃`: the strong-monotonicity pairing of `JunctionBlend` gains error terms
  `smoothTransition'·(2X/D̃²)·∂D̃·(jOut − jLocalR) = O(L)` (on the support `|X| ≤ D̃/2`, `|jOut − jLocalR| =
  O(|X| + D) = O(D̃)`) and `∂_d jLocalR · ∂D̃ = O(L)`; and `∂_{Im x} D̃ = D/D̃ ∈ [0,1]` rescales the cone term
  `k` of `cone_bounds`. ARGUED: strong monotonicity survives for `L ≤ c_J`, `c_J` depending only on
  `smoothTransition` (`jp`, `jB`). NOT computed: this is the open quantitative item (statement
  `pcollA3JunctionTarget`).
- Margins: `δ + ε ≤ 1/16` keeps `gammaJacobian` and `exists_box` (`δ < 1/16`) applicable on the extended disk;
  `κ ≤ η/2` keeps cones inside the junction box `jSrc`; tube separation (`disjoint_explicitAttachMaps`,
  `ExplicitFiniteTubeProtection`) for the extended tube radius `δ + ε` is UNVERIFIED (needs the actual minimal
  distance between ports; field `off_tubes` of `ParentCollar`).

## 6. Statements and plug (PCollStatements, frozen)

- `ParentCollar sign k N` (A2, block level, tree-free): `G`, periodicity, injectivity mod 1, open embedding on
  every phase window of the parent side, exact trace, boundary `↔ Im x = 0`, off other tubes and off the outer
  mark, local/outside formula pinned, negative-depth smoothness against `blockFamily` (`compatOn`, both ways).
- `pcollA2Target`: every `(sign, k, N)` with `δ = radius sign k` has a `ParentCollar`.
- `pcollCornerTarget` (A2+A3, local region): `collarCoordR` is `C^∞` on `{D̃ > 0} ∩ slab`, injective there, open
  image, `C^∞` inverse.
- `pcollA3OutsideTarget`, `pcollA3JunctionTarget`: the outside and cone parts.
- `pcollEstimateTarget` (E), `pcollInjTarget` (injectivity of §4), `pcollCornerHomeoTarget`: PROVED.
- `pcollParentHalfTarget`: plug. From a `ParentCollar` of the seam's parent block, `Γ := blockIn ∘ G` satisfies
  the frozen `SeamCollar.parent` field verbatim, the parent half of `seam` (through `parentMark`), and has
  `parentChart τ₀` with the frozen `parentChart_source`/`parentChart_apply`. `parentChart_base` is then the
  statement that the base `B` contains these charts and that A3 holds against the A1 charts (A5).

## 7. Sizes (estimates)

| item | lines | who |
|---|---:|---|
| E + injectivity + global continuous inverse/open image (corner map) | done (~620, `PCollEstimate`, `PCollInj`, `PCollHomeo`) | — |
| existence of an admissible profile `λ` (`IsProfile`, `L ≤ 1/4`, `λ ≤ κ`) | 60–120 | W |
| `C^∞` + invertible derivative + IFT inverse of `collarCoordR` on `D̃ > 0` | 300–500 | E |
| A1 corner chart `cornerParam` and `G = cornerParam ∘ collarCoordR` in the local middle | 200–300 | W |
| junction cone with `D̃` (monotonicity with `O(L)` errors, `c_J`) | 600–1000 | E/D |
| assembly of `G`: regions, continuity at the core, periodicity, off-tube margins, `ParentCollar` | 500–800 | E |
| plug `pcollParentHalfTarget` (needs A0) | 200–300 | W |
