# Whitehead capsule candidate: bounded source-level geometry check

2026-10-19. Codex read-only check requested by root. This is a mathematical
derivation against the actual source, not a compiled Lean proof or an accepted
flat-disk construction. No Claude/DeepSeek mathematical source was changed.

## Source inspected

`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/WhiteheadTube.lean`
at its latest source commit `f0bad4e3115e9bcda30a7f587eeb278205a1f367`; the file
had no uncommitted changes when checked. Direct support from `LevelLoop.lean:32–33`
defines `lq = 1/4` and `liq = i/4`.

Relevant WhiteheadTube declarations:

* `wtε`, `θA`, `θB` at lines 35–38.
* `WI`, `WI_of_le`, `WI_of_ge`, `WI_re_add_im` at 89, 104, 109, 132.
* `ΘI`, `ΘIII`, `WIII` at 194–198.
* `pHA_apply`, `pHB_apply` at 392, 409.
* Four hook endpoint formulas at 427–440 and four arc endpoint formulas at
  445–448.
* Global selector `sOf`/`tubeF` and piece-selection lemmas at 963–1028;
  `tubeChart_apply`, `sOf_mem`, `coe_sOf`, `mem_tubeChart_source` at
  1540, 1549, 1555, 1563.

## Candidate and verdict

Put `a = -15/128`, `b = 2π+15/128`, `d = 1/128`, and

```
Ω = {(s,t) : ℝ×ℝ | |t| ≤ 1 ∧
       a-d*sqrt(1-t²) ≤ s ∧ s ≤ b+d*sqrt(1-t²)}
δ(s,t) = ((s : Real.Angle), (t : ℂ) * WI s).
```

**No constant or endpoint mismatch was found.** Its boundary image is exactly
the actual tube's core longitude. Its whole image has one clasp double arc;
the three-dimensional map is not an embedded disk.

Here `s` is the unwrapped *target* angular coordinate. It is not the source
parameter in `tubeChart ((s : Angle), 0)`; the boundary equality is setwise,
with the piecewise reparametrizations below.

## Boundary correspondence

The frontier of the planar capsule consists of the following four closed arcs:

1. `(s,1)` for `a ≤ s ≤ b`. Its δ-image is `(s, WI s)`, exactly arc I.
   The actual tube source parameter maps by `ΘI`, whose endpoints are `a,b`.
2. `(s,-1)` for `a ≤ s ≤ b`. Its image is `(s,-WI s)`, exactly arc III.
   `ΘIII` traverses `[a,b]` in the opposite direction.
3. `(a-d*sqrt(1-t²),t)`, `-1 ≤ t ≤ 1`. Here `WI=i/4` throughout, since
   `s≤a<3/8-1/128`. Write `t=sin φ`, `φ∈[-π/2,π/2]`; then `sqrt(1-t²)=cos φ`.
   The image is `(a-d*cos φ, (i/4)*sin φ)`, exactly `pHB_apply` at cross-section
   zero. Its amplitude is `wtε*(1/4)=1/128=d`, with the required minus sign.
4. `(b+d*sqrt(1-t²),t)`, `-1 ≤ t ≤ 1`. Here `WI=1/4`. The image is
   `(b+d*cos φ, (1/4)*sin φ)`. Modulo `2π`, this equals the original hook A at
   `θA+d*cos φ`; `φA` traverses the interval in reverse, which changes only
   the orientation, not the set.

Both hooks meet the straight edges at `t=±1`, not at displaced endpoints.
Their tips are `a-d=-1/8` and `b+d=2π+1/8` with complex coordinate zero.
The global source selector covers `(sW4,sW4+2π]`; the excluded source endpoint
is represented by the included endpoint, and the source wall agreement lemmas
give the same value. Thus this choice creates no missing point in the longitude.

The exact minimal boundary target is

```lean
δ '' frontier Ω =
  Set.range (fun u : Real.Angle => tubeChart (u, (0 : ℂ)))
```

Equivalently the right side is `tubeChart '' (Set.univ ×ˢ ({0} : Set ℂ))`.
All these original longitude points are in the chart's source by
`mem_tubeChart_source`, since `0 < wtR = 3`.

## Exact double locus

On Ω the coordinate `s` lies in `[-1/8, 2π+1/8]`. Equality of angular
coordinates therefore allows only differences `0`, `2π`, `-2π`.

`WI_re_add_im` supplies a particularly short inverse observation:

```
Re((t:ℂ)*WI s) + Im((t:ℂ)*WI s) = t/4.
```

Every collision forces the two `t` values to agree. If the `s` values agree,
the source points agree. If they differ by `2π`, the lower one necessarily
lies in `[-1/8,1/8]`; the lower strand has `WI=i/4`, the upper strand has
`WI=1/4`. Their complex coordinates agree only when `t=0`.

Consequently the exact collision specification is: for `p,q∈Ω`,

```
δ p = δ q ↔ p=q ∨
  ∃ r∈[-1/8,1/8],
    (p=(r,0) ∧ q=(r+2π,0)) ∨ (q=(r,0) ∧ p=(r+2π,0)).
```

The image double locus is `{((r:Angle),0) | r∈[-1/8,1/8]}`. Every nontrivial
fiber consists of exactly two points; no third lift fits in the `s` interval.
At `r=-1/8` the lower preimage is on the capsule boundary and the upper is
interior. At `r=1/8` the upper preimage is on the boundary and the lower is
interior. At intermediate `r`, both are interior. No two distinct boundary
points collide, so the boundary restriction is injective.

## Constraint on a subsequent four-dimensional graph lift

The capsule formula itself does not prove local flatness, embeddedness or the
required radial placement. In particular, a continuous additional height `h`
which is zero on the entire boundary and strictly positive everywhere in the
interior cannot separate the two sheets: the difference

```
h(r,0) - h(r+2π,0)
```

is negative at `r=-1/8` and positive at `r=1/8`, so it vanishes somewhere.
The same obstruction holds with uniformly negative interior height.

A lift allowed on both sides of the boundary's radial level is not subject to
that sign obstruction: the two clasp preimage arcs can be assigned opposite
height signs. The actual lift formula, its boundary agreement, source-correct
placement and a local-flatness chart remain Claude's proof task. This check
neither prescribes that implementation nor upgrades the clasped map to a flat disk.

The capsule also still needs its own homeomorphism to a standard closed
two-disk before serving as that parameter domain; the setwise boundary check
does not supply such a homeomorphism automatically.
