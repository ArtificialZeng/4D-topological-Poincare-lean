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
