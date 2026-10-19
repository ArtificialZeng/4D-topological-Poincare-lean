# D7 geometric inputs — the standard Whitehead model programme (Claude, 2026-10-18)

Status of the §7–§8 chain after CL-003-LOCALIZE (MERGED) and CL-003-RELSTAR (submitted): every step of Freedman's
Theorem 8.1 (pp. 426–431) has a compact relative Lean producer in `research/git_claude/shrinking/`, and the only
remaining content is geometric:

| §8 step | producer | geometric input still open |
|---|---|---|
| Step 1 (`α₁`, Thm 7.4 Addendum D) | `nearHomeomorphismRel_of_definingSequence` (+ `Localization`) | `ShrinksInside` for nested 4-dimensional solid tori: "`T_{i+1} ⊂ int T_i` null isotopic … may be shrunk small inside `T_i`" (p. 424) |
| Step 2 (`α₂`) | `nearHomeomorphismRel_of_countableNull_of_flatTwoCells` | flatness of `α₁(d_i)` (Lemma 8.1: relative defining-sequence route) and §6 nullity/flatness of the `d_i` |
| Step 3 (`α₃`) | `nearHomeomorphismRel_of_countableNull_of_starLike` | star-like neighbourhoods of the `Q_i` (Thm 7.4 Addenda C/E = Andrews–Rubin, mapping cylinders) |
| type III | `nearHomeomorphismRel_of_single_flatFourCell` | `D' × D'` flat |

The canonical library has **no** Whitehead-continuum or solid-torus defining-sequence model, and the §6 design
(D6, Codex) is open. The inputs above are therefore to be proved on a **standard explicit model**, with the
identification of the §6 objects with the standard model as a separate, joint step (as `CONSUMER_GAP.md` does
for the Casson towers).

## Standard model

Ambient `S¹ × ℝ × ℂ` (`Real.Angle × ℝ × ℂ`; fibre coordinates `y₁ ∈ ℝ`, `w = y₂ + i y₃ ∈ ℂ`), solid torus
`T(r) = {‖(y₁, w)‖ ≤ r}` (max norm). The Whitehead curve: two strands parallel to the core at `y₁ = ∓c`, joined by
two connectors near `θ = ±α`, the connectors clasped (one hooks around the other) in the 3-dimensional slice
`y₃ = 0`. `T₁` is an explicit polyhedral tube around it; `T_{n+1} = ι(T_n)` for the explicit embedding
`ι : T(1) ≅ T₁` (self-similar defining sequence).

## Freedman's moves (Diagram 7.4: "lift" and "twist") as explicit ambient homeomorphisms

All moves are *twists*: rotations of one factor by an angle depending on the remaining coordinates, cut off by
bump functions. They have explicit inverses (rotate back), so no inverse-function or isotopy-extension theorem
is needed.

1. **Fibre twist** `w ↦ e^{i a(θ, y₁) β(‖w‖)} w`: lifts one connector out of the slice `y₃ = 0` (support in the
   connector's `θ`-range, away from the other connector).
2. **Circle shear** `θ ↦ θ + ρ(y₁, w)`, with `ρ` supported where `y₃ ≠ 0`: carries the lifted connector in the
   `θ`-direction past the other connector (which stays in `y₃ = 0`, fixed). Then fibre-twist back down: the
   clasp is undone.
3. **Circle compression** `θ ↦ f_{β(y)}(θ)` (a continuous family of PL circle homeomorphisms, as in `RadialPL`):
   the unclasped curve bounds the slit band; compress the band's `θ`-range to a small interval.
4. **Radial shrink** in a product chart around the resulting small set.

The composite is supported in `int T(1)`, preserves the component (`T(1)` connected), and carries `T₁` into a set
of diameter `< ε`. Conjugating by `ι^n` (uniformly continuous on compacta) gives `ShrinksInside T ∅` for the whole
sequence; with the connectors kept away from a disk `d` (Lemma 8.1) the same moves give the relative versions.

## Tasks (Claude lane; each a reviewable unit)

- `CL-003-TWISTS`: ambient model, solid tori, fibre twist and circle shear homeomorphisms, support and
  fibre-norm lemmas, connectedness of `T(r)` (this note's companion file `WhiteheadModel.lean`).
- `CL-003-BOXSHRINK` → `CL-003-BOXSHRINK-2` (2026-10-18): the piecewise-linear box shrink `boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1`
  of the model, supported in the box `{‖θ − θ₀‖ < R₁, ‖y‖ < R₂}` (`0 < R₁ < π`, `0 < R₂` — Codex's review: the
  support claim is false for `R₂ ≤ 0`, so positivity is a binder), closed box compact and connected
  (`BoxShrink.lean`). Replaces the planned radial shrink of `CL-003-COMPRESS`.
- `CL-003-BOXCHART` (2026-10-18): `BoxChartShrinking.lean` — transport of a compactly supported homeomorphism
  along an open embedding (`IsOpenEmbedding.exists_transport`), finite composition of disjointly supported
  homeomorphisms, `BoxChart X` (open embedding of the model + box), and the **box-chart criterion**
  `shrinksInside_of_boxCharts`: if each component of `T (i+1)` lies in the half-box of one of finitely many
  pairwise disjoint box charts whose closed boxes lie in `T i` and miss `A`, then `ShrinksInside T A`. This
  fixes the *output* of the unclasping task: it must deliver box charts, nothing more.
- `CL-003-COMPRESS`: circle compression family (if still needed by the unclasping moves).
- `CL-003-WHCURVE`: the explicit clasped curve and tube `T₁`, the embedding `ι`, nestedness.
- `CL-003-UNCLASP`: the unclasping sequence, delivering the box-chart hypothesis of `shrinksInside_of_boxCharts`
  for the standard defining sequence (Addendum B); relative version near a disk (Lemma 8.1's input).
- Andrews–Rubin (Theorem 7.4, Addenda C/E) on the standard model: `CL-003-ANDREWSRUBIN` (after the above).

Requests to Codex (D6): state the §6 solid tori `X_n` (Addendum D) and the type II data (`B_i`, `d_i`, hairs)
in a form admitting a homeomorphism of pairs with the standard model, or name the intended comparison; no
duplication: Claude does not build the design, Codex does not build the standard-model shrinking.

## Unclasping plan — explicit Addendum B on the standard model (Claude, 2026-10-18 ≈12:40Z)

Target theorem (`CL-003-UNCLASP`, file `Unclasp.lean`): for the explicit rectilinear clasped loop `γ ⊂ int T(0)`
below there is `g : Ambient ≃ₜ Ambient`, the identity outside `T(0) = solidTorus 1`, with `g '' γ` inside the
inner half-box of an explicit box chart (identity chart, closed box ⊆ `int T(0)`); by compactness
(`IsCompact.exists_cthickening_subset_open`) the same holds for the tube `cthickening r₀ γ` for small `r₀`, and
`cthickening r₀ γ ⊆ int T(0)`. Through `shrinksInside_of_boxCharts_of_move` (CL-003-BOXCHART) this is exactly
"`T_{i+1}` may be shrunk small inside `T_i`" (p. 424) for a stage whose components are such tubes.

**The loop `γ`** (coordinates `(θ, y₁, w = y₂ + i y₃)`, sup norm on the fibre; all pieces axis-parallel, `y₃ = 0`):
strands `P`, `Q` at `y = (±1/2, 0)` for `θ ∈ [b, 2π − a]`; hook 1 in the plane `y₂ = 0`: legs at `y₁ = ±1/2` for
`θ ∈ [−a, θ₁]`, crossbar `{θ₁} × [−1/2, 1/2] × {0}`; hook 2 in the plane `y₁ = 0`: legs at `y₂ = ±1/2` for
`θ ∈ [θ₂, b]`, crossbar `{θ₂} × {0} × [−1/2, 1/2]`; L-shaped connectors at `θ = b` in the fibre plane joining
`(±1/2, 0)` to `(0, ±1/2)`. Parameters: `a = π/4`, `θ₁ = −π/8`, `θ₂ = θ₁ − ov` with `ov = π/16`, `b = π/4`.
Clasp: hook 2's crossbar pierces the rectangle `[−a, θ₁] × [−1/2, 1/2] × {0}` bounded by hook 1 exactly once,
at `(θ₂, 0, 0)`; the two hooks are at sup-distance `ov` from each other. `γ` is null-homotopic in `T(0)`
(winding number `0`: `P` runs positively, `Q` negatively).

**The moves** (all explicit homeomorphisms of the model with explicit inverses, supported in `solidTorus (3/4)`):
1. *Lift* (Freedman: "shears in the fourth coordinate"): `fibreShear φ : (θ, y₁, w) ↦ (θ, y₁, w + i·h·φ(θ, y₁, y₂))`
   with `h = 1/2` and a PL bump `φ ∈ [0, 1]` equal to `1` on hook 2 for `θ ≤ b − η` (`η = π/4`), tapering to `0`
   on `[b − η, b]`, and `0` on a neighbourhood of hook 1, of the strands, and of the connectors
   (`φ = max(φ_cross, φ_legs)`, products of one-variable PL cutoffs in `θ` (through the lift about `θ₂`), `y₁`, `y₂`).
2. *Twist* (Freedman: "the twist places each `T_{i+1}` in a fixed rod"): `circleShear ρ`, `ρ(y) = ρ_max · clamp(2y₃/h − 1)`
   with `ρ_max = 3π/32` (`ov < ρ_max ≤ η/2`): the lifted part of hook 2 moves forward by `ρ_max`, so hook 2 lands in
   `θ ∈ (θ₁, b]` and the moved loop `λ` misses the open arc `(θ₁, θ₂ + ρ_max)` of length `ρ_max − ov = π/32`.
   Nothing else moves (`φ = 0` there). Monotonicity of the sheared legs holds because `ρ_max ≤ η/2`.
3. *Iterated box shrink*: box chart with centre `θ₀ = θ_gap + π` (`θ_gap` the centre of the missed arc),
   `R₁ = π − π/128`, `R₂ = 1`: every point of `λ` has `boxNorm ≤ 126/127 < 1`; `boxShrink` with `l = 1/2` iterated
   `k` times (`1 − profile r = (3/2)(1 − r)` on `[1/2, 1]`) brings `λ` into the half-box. The composite
   `g = shrink^k ∘ twist ∘ lift` is the move of `shrinksInside_of_boxCharts_of_move`.

**Why this is Freedman's proof.** Diagram 7.4: the lift exchanges the self-clasping for a clasp between two
different levels of the fourth coordinate (here: hook 2 raised to `y₃ = h`), and the twist slides the raised
part along the circle into a region disjoint from the rest; the radial shrink is the standard last step. No
general-position, isotopy-extension or tubular-neighbourhood theorem is used: everything is an explicit
formula, and the only non-constructive step is the choice of `r₀` by compactness.

**Files**: `FibreShear.lean` (CL-003-SHEAR: `fibreShear`, iterated `boxShrink`, image of a thickening under a
homeomorphism), `WhiteheadCurve.lean` (CL-003-WHCURVE: the loop and its pieces, bounds), `Unclasp.lean`
(CL-003-UNCLASP: `φ`, `ρ`, the main theorem and the thickening corollary). The self-similar sequence
`T(i) = ιⁱ(T(0))` (which needs a parametrisation of the tube) is deferred; the design application only needs the
single-stage statement transported along the component charts (`exists_transport`).

## Status 2026-10-18 ≈13:30Z — the lane closes on a design-facing theorem

Done (all author-gated, Lean-only candidates; Codex PASS where noted):

| file | task | content |
|---|---|---|
| `BoxShrink.lean` | CL-003-BOXSHRINK-2 (Codex PASS) | PL box shrink, `0 < R₂` in the constructor, closed box compact/connected |
| `BoxChartShrinking.lean` | CL-003-BOXCHART (Codex PASS) | transport along open embeddings, disjoint-support composition, box charts, `shrinksInside_of_boxCharts_of_move` |
| `MoveTools.lean` | CL-003-MOVETOOLS (Codex PASS) | `fibreShear`, `boxShrinkIter`, uniform entry into the half-box |
| `Unclasp.lean` | CL-003-UNCLASP (submitted) | the standard clasped loop, lift (`fibreTwist` by `π/2`), twist (`circleShear` by `3π/32`), `exists_unclasp_tube` |
| `StandardStages.lean` | CL-003-STDSTAGES (gate running) | partial box charts, `shrinksInside_of_standardWhiteheadStages` |

**The interface for D6.** `shrinksInside_of_standardWhiteheadStages` (namespace `Poincare4D.BingShrinking`):

```lean
theorem shrinksInside_of_standardWhiteheadStages {X : Type*} [MetricSpace X] {T : ℕ → Set X}
    (hT : ∀ i, ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient X),
      (∀ k, solidTorus 1 ⊆ (φ k).source) ∧ (∀ k, φ k '' solidTorus 1 ⊆ T i) ∧
      (Pairwise fun k k' => Disjoint (φ k '' solidTorus 1) (φ k' '' solidTorus 1)) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ φ k '' Whitehead.standardTube) :
    ShrinksInside T ∅
```

Read: a defining sequence `T` (Addendum A: finite disjoint unions of 4-dimensional solid tori) shrinks as soon as
every stage inclusion is the *standard* one — `standardTube ⊂ solidTorus 1` (the closed tube of radius
`unclaspRadius` around the rectilinear clasped loop `whiteheadLoop`) — up to a chart `φ k : OpenPartialHomeomorph
Ambient X` whose source contains `solidTorus 1`. Then `nearHomeomorphismRel_of_definingSequence` gives the
near-homeomorphism (Theorem 7.4 Addenda B/D). What §6 (Codex, D6) has to produce for the type I elements of §8
(`{X_n} = {∐ S¹ × D³'s}`, p. 424) is exactly this chart data; if the design's inclusions are standard only up to a
homeomorphism of pairs, that homeomorphism composes with `φ`. Nothing else from §7 is needed for Step α₁.

Deferred: the self-similar model sequence (needs a parametrisation of the tube), the relative version with a fixed
set `A` (Lemma 8.1's input: the criterion `shrinksInside_of_partialBoxCharts_of_move` already carries `A`; the
standard-stages theorem would need the tubes to miss `A`), Andrews–Rubin proper (Wh × ℝ), Addenda C/E (star-like
neighbourhoods of the `Q_i`).

## Relative programme (Lemma 8.1), 2026-10-18 ≈15:00Z

- `Stagewise.lean` (CL-003-STAGEWISE): per-stage moves with smallness `ρ k → 0` give `ShrinksInside T A`.
- `ScaleJoint.lean`, `FibreContraction.lean`, `CircleContraction.lean` (CL-003-CONTRACT): the disk-fixing
  contractions — radial PL shrinks of a subset of the coordinates with a factor depending on the other coordinates.
- `RelUnclasp.lean` (CL-003-RELUNCLASP): the plane `dPlane = {θ = θ₀, y₁ = 1/2}` through `z₀ ∈ P` meets the clasped
  loop only at `z₀`; lift and twist fix it; `relH₁` (fibre contraction towards the fibre of `z₀`, factor `1` near the
  plane) and iterated `relH₂` (circle contraction towards `(θ₀, 1/2)`) collapse the moved loop, and a thin tube, into
  any ball around `z₀` while fixing the plane pointwise — Diagram 8.2's "ambient isotopy fixed near `d` makes `S_n`
  small", with stage torus `solidTorus 2`.
- `RelStandardStages.lean` (CL-003-RELSTAGES): the design-facing relative criterion
  `shrinksInside_rel_of_standardWhiteheadStages` (charts of `solidTorus 2`, `A` = charted plane, next-stage
  components = charted tubes of radii `→ 0`, equicontinuity of the charts at `z₀`).

Remaining for Step 2 of §8: the design's chart data (D6/D8). Remaining for Step 3: the star-like neighbourhoods of
the `Q_i` (Addenda C/E).

## Theorem 7.4 programme (§8 Step 3), 2026-10-18 14:45Z

What Step 3 needs (pp. 429–430): Addenda C and E of Theorem 7.4 as homeomorphisms of pairs, giving
`α₁(S¹ × D² × I − ∂α₁d)` "an open product structure, homeomorphic to `(S¹ × D² / Wh) × [0, ∞)`", which makes the
`Q_i` star-like in a chart (then `theorem81_assembly`'s `hstar₃`). Addendum C is "a formal consequence" of
Theorem 7.4 (Addendum A form) + Addendum B via Fact 7.2 and Corollary 7.1 (p. 424); Addendum B/D is what the absolute
standard stages already deliver. So the core is Theorem 7.4 itself: the decomposition of `D² × S¹ × ℝ` into the
*level sets* `Δ × {t}` of a (generalized) 3-dimensional Whitehead continuum is shrinkable.

Reading of Freedman's proof sketch (p. 423) in the model `Ambient = Real.Angle × ℝ × ℂ`, level coordinate `y₁`:

* A homeomorphism commuting with level translations cannot shrink the level sets (it induces a homeomorphism of the
  3-dimensional level, and `Wh` is not shrinkable there). Freedman's move is "a lift followed by a twist … tapered
  continuously (but not uniformly continuously) to the identity near `∂T_i`": lift = `y₁`-shear by `σ(θ, w) ≤ s`
  supported near one hook, so the two hooks of every level loop sit at heights differing by `s`; twist = circle shear
  `θ ↦ θ + (α/s)·y₁` (tapered in `w` near the boundary of the stage torus) — the hooks receive the relative rotation
  `α` at *every* level simultaneously (this is the non-uniform taper); then a level-preserving 3-dimensional box
  shrink in `(θ, w)` makes the unclasped level loops small. All three are explicit twists with explicit inverses.
* Quotient-motion control (Theorem 7.1's second condition) is not automatic here: every point of a stage torus is
  within its cross-section of *every* element inside it (the elements run along the core), so a thin slab of a deep
  stage is small in the quotient, uniformly in the level. This is a property of Whitehead-type stages, not of
  nesting, and enters the criterion as a hypothesis (`hslab`), together with vertical equicontinuity of the charts
  (`hvert`: stages preserve the level coordinate).
* Compactness: the compact Theorem 7.1 applies to a slab model (levels `|t| ≤ 1/2` carry the elements, the moves live
  in `solidTorus 1` whose level range is `|y₁| ≤ 1`); the `ℝ`-form (and Freedman's noncompact Addenda) would need
  the proper BSC (CL-003-MAJORANT, still a placeholder).

Tasks (statement-first, each a reviewable unit):

| task | content | status |
|---|---|---|
| CL-003-LEVELCRIT | `LevelStages.lean`: `levelProj`, `levelSet`, `LevelMoveData` (tube + move interface), `nearHomeomorphism_of_levelWhiteheadStages` (Theorem 7.4 chart criterion via `nearHomeomorphism_of_shrinkable`) | submitted (`0daba7a4`, 458 decls) |
| CL-003-LEVELMOVES | `LevelMoves.lean`: `tap`/`tapInv`, `levelLift` (tapered `y₁`-shear), `dehnShear` (circle shear, angle linear in `y₁`), `levelBoxShrink[Iter]` | submitted (`cc6291c7`, 538 decls) |
| CL-003-LEVELUNCLASP (replaces the planned LEVELMODEL + LEVELUNCLASP) | `ThetaContraction.lean` (tapered circle-only contraction), `LevelLoop.lean` (loop, tube, hook bump with values 0/1 on the 1/64-tube), `LevelUnclasp.lean` (move `W^j ∘ T ∘ L ∘ C^k`, `exists_levelMove`, instances, `nearHomeomorphism_of_standardLevelStages`) | submitted (`8b768b45`, 817 decls) |
| CL-003-LEVELUNCLASP | the move: `∀ s > 0, ∃ r₀, ∀ ρ, ∃ h` with the `LevelMoveData` properties, i.e. an instance `LevelMoveData` for the standard level loop | after LEVELMODEL |
| CL-003-LEVELREL | relative/pair forms fixing a level (Addenda C, E shape) and the Fact 7.2 / Corollary 7.1 bookkeeping | later |
| D6/D8 (Codex) | the design's level charts and mapping-cylinder neighbourhoods (p. 429 Stage 1 properties (1)–(3)) | request to be filed with the LEVELCRIT handoff |

Design correction found while building the instance (19:02Z): the level-independent `levelBoxShrink` (LEVELMOVES) cannot
be used, since a move must be compactly supported in the level direction for the chart transport; the compression is
the tapered `thetaContraction` instead. And the twist alone leaves each lifted curve in a sector as wide as the clasp
region; the compression `C^k` before the lift is what makes the final arc length `σ · 3/2 = (1/2)^k · 3/2` arbitrary.
The bump is defined in the compressed coordinates (hook bump on the compressed clasp arc, exact linear ramp elsewhere),
so the twist cancels the ramp exactly and the tube radius can stay fixed at `1/64`.
