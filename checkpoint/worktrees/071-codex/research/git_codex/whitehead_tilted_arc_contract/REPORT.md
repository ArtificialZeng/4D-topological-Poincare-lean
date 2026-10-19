# M2: the original hook-B graph against one actual arc

Status: **PROPOSED CONTRACT, NOT A PROVED LEMMA.** Official Lean 4.35.0 elaborates the precise proposition in `TypeSmoke.lean` (exit 0, 2.88 seconds). No Claude source, task status or running session was changed. This proposal deliberately targets one actual arc, not caps, all descendant levels or the full disk-shrinking criterion.

## Source facts and the important simplification

Bounded sources inspected:

* `coord/handoffs/CLAUDE-HANDOFF-20261019-WHITEHEAD-HOOK-SLICES-12.md`;
* `research/git_claude/shrinking/WhiteheadHookSliceGeometry.lean`: the original committed hook formulas and split geometry from `cbbe60be`;
* `WhiteheadSpanningDiskSlice.lean` (`fc9cc79f`), only the actual stage convention and arc-angle API;
* `WhiteheadTube.lean`: constants, `WI`, `AI`, `WIII`, `AIII`, `ΘI`, `ΘIII`, `arcMap`;
* direct `TubeCharts.lean` frame definition and `LevelLoop.lean` clamp and core constants.

The actual map is

`arcMap W A cj θ ζ = ((θ : Real.Angle), W θ + wtr * frameMap (A θ) cj ζ)`

with `frameMap α false ζ = exp(iα) ζ`, `frameMap α true ζ = exp(iα) conjugate(ζ)`, and `wtr = 1/256`. The unwrapped arc angle is `ΘI s = 4s-3π+3/4` or `ΘIII s = 9π-3/4-4s`. Both the **core and frame are functions of this target angle**, not simply of `ζ` or the unscaled source parameter.

`WI` changes in `[47/128,49/128]`; `AI` turns from `π/2` to `0` in `[1/2,1]`. Therefore a generic tilted-slice proof cannot freeze either function globally. On the other hand, immediate hook A graph values lie in `[sW1,sW2]`, entirely above `1`. There `WI=lq` and `AI=0` (on III, `WIII=-lq`, `AIII=π`), so its next arc graphs have **explicit formulas** and require no fixed-point construction. Their exact slope factor is `wtr/4`.

The first useful genuinely implicit case is hook B. After the necessary real lift by **subtracting `2π`**, its graph values lie in

`J = [sW3-2π, sW4] ≈ [0.627,2.139]`.

On this interval `WI=lq` is constant, but `AI` can still turn. This is where a small-Lipschitz fixed-point argument is actually needed. Keeping the unshifted hook-B angle would give the wrong real interval for the chosen next-arc lift.

## One precise next contract

Suggested theorem name: `exists_actual_hookB_arcI_tilted_graph`.

The exact type-checked target is `WhiteheadTiltedArcContract.ActualHookBArcISpec`. Its only data are

```
a ε : ℝ
0 < a
a < hookDmin 2                 -- exactly 31/128
ε = -1 ∨ ε = 1
```

It defines the original split hook-B source graph, with its correct real lift,

```
g z = cB - 2*π + ε * arccos (a / hookD z) / κH
D = closedBall (0 : ℂ) 2
arcSource = ((fun s : ℝ => (s : Real.Angle)) '' Ioo sW4 sW1) ×ˢ D
```

and must produce `h : ℂ → ℝ` with all four substantive properties:

1. `LipschitzOnWith (1/8192) h D`;
2. for every `z∈D`, `sW4 < h z < sW1` and `ΘI(h z) ∈ J`;
3. the **literal unwrapped equation** `ΘI(h z) = g ((tubeChart ((h z : Angle), z)).2)`;
4. for every original arc-I parameter `sW4<s<sW1` and `z∈D`, the angle-graph equation for the actual `tubeChart` holds iff `s=h z`.

The final setwise output is the exact full arc-I intersection:

```
tubeChart '' arcSource ∩ {x | x.1 = (g x.2 : Real.Angle)} =
  tubeChart '' ((fun z : ℂ => ((h z : Real.Angle), z)) '' D)
```

There is **no assumed graph solution, contraction map, transversality, Lipschitz bound for the hook graph, desired intersection identity, or new stage chart**. All these relevant analytic facts must be derived from the actual formulas. The two sign values are the two already-separated polar branches, not alternative models.

## Why a uniform bound is available without lying about the cap

The full original hook graph on `closedBall 0 2` can have arbitrarily large slope as `a` approaches `hookDmin 2`. Do not claim a uniform Lipschitz bound there.

However every normal value produced by an actual arc from `‖ζ‖≤2` satisfies

`‖WI θ + wtr * frameMap (AI θ) false ζ‖ ≤ 1/4 + 2/256 = 33/128`.

Only this **smaller argument disk** is used by the next-stage graph equation. For `‖z‖≤33/128`, write `d = hookD z`. Then

```
d ≥ 1/4 - (33/128)/256 > 63/256,
0 < a < 31/128 = 62/256,
sqrt(d²-a²) > 11/256,
κH > 2.
```

On this small disk the real derivative in `Re z` has absolute value

`a*wtr / (κH*d*sqrt(d²-a²)) ≤ 31/693 < 1/16`.

Thus the author can prove `LipschitzOnWith (1/16) g (closedBall 0 (33/128))` directly, uniformly for **all of this original split range**. The numerical slack above is deliberately rational and conservative. This is not a cap theorem: the original hypothesis still excludes `a ≥ hookDmin 2`.

Use the one-dimensional scalar function of `t = Re z` on `[-33/128,33/128]`, the actual arccos derivative and the convex mean-value estimate, then compose with the real projection. There is no need for a new general two-dimensional inverse-function theorem.

The exact graph identification with the original split hook is elementary but should be recorded, not assumed: `hookSlice_cos` plus `φ∈[-π/2,π/2]` gives `φ=±arccos(a/hookD z)`; `hookBPoint_eq_tubeChart` gives source `cB+φ/κH`; subtracting `2π` preserves its `Real.Angle`. The inspected split theorem gives separation but does not itself name this two-graph set equality.

## The actual contraction and slope propagation

For each `ζ∈D`, work on the nonempty complete interval subtype `J`. Set

`Fζ(θ) = g (lq + wtr * frameMap (AI θ) false ζ)`.

The arccos range and original hook inverse parametrization prove `Fζ(J)⊆J`. This mapping property is a required proof, not an input of the contract. On `J`, `WI=lq` by the existing `WI_of_ge`; use that equality only after the interval bound has been established.

`AI` is globally `π`-Lipschitz by its existing clamp formula. Rotation satisfies

`‖frameMap α false ζ - frameMap β false ζ‖ ≤ |α-β|*‖ζ‖`.

Consequently `Fζ` has contraction constant at most

`(1/16) * wtr * 2 * π ≤ 1/512`,

using `π≤4`. Parameter variation satisfies

`dist (Fζ θ) (Fη θ) ≤ (1/16)*wtr*dist ζ η`.

Apply Mathlib's existing contracting fixed-point theorem on `J`, then its parameter-stability estimate. The fixed target angle `θ*(ζ)` has Lipschitz constant at most `1/2048` (using the looser contraction bound `≤1/2`). Recover the **original source angle**

`h ζ = (θ*(ζ) + 3π - 3/4)/4`.

This proves the requested conservative `1/8192` bound. No time, source-angle or frame normalization is silently changed.

For uniqueness on the **entire** original arc I, do not restrict the claim to a chosen small chart without accounting for other solutions. Existing `ΘI_mem` gives `ΘI s ∈ (θB,2π+θA)`; `g` on the small disk lies in `J ⊂ (θA,2π+θB)`. Their difference is strictly between `-2π` and `2π`, so actual angle equality implies real equality. It follows that any candidate lies in `J` and is the unique fixed point. This proves the whole-arc set identity.

## Ready existing API, not new infrastructure

The type smoke checks actual names and types:

* `tubeChart_arcI`, `WI_of_ge`, `AI_of_ge`;
* `ContractingWith.fixedPoint`, `fixedPoint_isFixedPt`, `fixedPoint_unique`, `fixedPoint_lipschitz_in_map` in Mathlib `Topology/MetricSpace/Contracting.lean`;
* `Real.hasDerivAt_arccos` in `Analysis/SpecialFunctions/Trigonometric/InverseDeriv.lean`;
* `Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le` in `Analysis/Calculus/MeanValue.lean`;
* `Complex.norm_exp_I_mul_ofReal_sub_one_le` in `Analysis/SpecialFunctions/Trigonometric/Bounds.lean` supplies the rotation difference estimate after factoring out a unit exponential.

`clamp01` is the already-defined `max 0 (min 1 x)`. Its 1-Lipschitz estimate can use min/max Lipschitz API; do not replace its definition. No new generic contraction library is needed.

## Downstream boundary

This task closes one real implicit next-stage branch, for both split signs and the complete original arc I. Arc III should later reuse the same estimates, with `WIII=-WI`, `AIII=π+AI`, conjugation, and affine inverse `(9π-3/4-θ)/4`. Immediate hook A is the simpler explicit special case described above.

For still later arcs whose lifted interval crosses `[47/128,49/128]`, `WI` is no longer constant. The true denominator is governed by

`Lip(g) * (Lip(WI) + wtr*R*Lip(AI))`,

not just the frame term. A slope output such as `1/8192` is small enough for reasonable explicit bounds (the formulas give a prospective global `Lip(WI)≤24`, `Lip(AI)≤π`), but those estimates and the correct lifted range still require proof at that consumer. The informal claim that tilt always decreases by exactly `wtr/4` is valid only when core and frame are frozen; it must not be asserted globally.

Caps, future encounters with hooks, interval re-lifting, compact component/interior nesting, all-depth diameter decay and the final Cantor-exit consumer remain separate actual obligations. This one-arc theorem does not settle M3/M4 or the Freedman theorem.

## Evidence and author-WIP protection

`TypeSmoke.lean` SHA-256 `7ac5562ac3544c2839d3115f8a8562f230a162e452e6a18cb16c62a70fbd9c89`; official435 exit 0, 2.8758s, no warnings. The source is a **definition of a proposed proposition**. Its standard-three-axiom query is not a proof audit of that proposition.

The prepared environment reuses Claude's existing `.lake/dev-objects` and other read-only dependency banks. It writes only this proposal scope's objects. It does not recompile the producer. During the bounded read, Claude's `WhiteheadHookSliceGeometry.lean` was already modified for M1 and receipt12 had advanced to 710 lines / 45 declarations / claimed compiler exit0. Those active author edits were preserved, not independently accepted or reviewed here. The task uses only previously introduced hook and arc APIs, so it does not occupy the M1 work.

Reproduce the specification check:

```
python3 /Users/zeng/Lean4D-worktrees/codex/research/git_codex/whitehead_tilted_arc_contract/compile.py /Users/zeng/Lean4D-worktrees/codex/research/git_codex/whitehead_tilted_arc_contract/TypeSmoke.lean TypeSmoke
```
