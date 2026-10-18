# Independent review: boundary lift and Euclidean start

**Result: PASS, with no mathematical defect or required source change found.**
Both complete frozen sources were read, together with the actual
`StartData` definition, `ActualEndpointClearing.exists_start_data`, the
tangent-range coordinate transport, and the Mathlib immersion composition
lemmas used here. Neither reviewed source was edited.

| Source | Public declarations | SHA-256 |
|---|---:|---|
| `LocalBoundaryLift.lean` | 2 | `28ef9e3ac75441786308eccc938cc7467f3d6331da9f4a1d76d5c98ac5575469` |
| `EuclideanDiskStartData.lean` | 3 | `936f9403ea2d8b33c87b3df585814dffa270a109ca4d4b297b7a105aebd8d48c` |

## Boundary lifting

At `LocalBoundaryLift.lean:21`, the hypothesis is genuinely
`ContDiffOn ℝ ∞ r V` for a fixed open `V` containing zero. It is not merely
`ContDiffAt ℝ ∞ r 0`. This matters: Mathlib
`Analysis/Calculus/ContDiff/Defs.lean:1013` does not provide a common smooth
neighborhood from the latter hypothesis at order infinity.

The proof chooses an actual complex ball around the marked real value
inside the chart target and an actual real neighborhood on which both
smoothness and closeness hold (`:27–39`). The bump support lies wholly in
that neighborhood. The formula
`ρ u = t + β u * (r u - t)` is globally smooth: on the bump support it
uses the fixed smooth open locus; off the closed support it equals a
constant on a neighborhood (`:40–51`). The bump equals one near zero,
giving an exact germ, and its values in `[0,1]` keep **every** coordinate
value inside the chosen target ball (`:52–69`). No global range condition
for `r` is assumed.

The second theorem composes the actual global real coordinate curve with
the given chart inverse (`:73–114`). Its full range lies in `a.source`;
its intermediate complex coordinate curve lies in `a.target` for all real
parameters, not just near zero. Nonzero `deriv r 0` transfers across the
exact germ to `ρ`, injectivity survives real inclusion into `ℂ`, and the
actual inverse partial diffeomorphism preserves immersion at zero. These
are derivative and chart-chain proofs, not a curve-immersion assumption.
The result does not claim immersion at every real parameter, global curve
injectivity, or existence of the input source chart.

## Euclidean start data

`tangentPlane_eq_range` (`EuclideanDiskStartData.lean:16`) accounts for
both source and target tangent trivializations. It is a range identity
for the same derivative, not a substituted desired tangent plane.

At `:32`, differentiability of the actual `d` at `p` and `f` at `x`
identifies the difference derivative with `(u,w) ↦ Dd(p)u - Df(x)w`.
If a vector belongs to both derivative ranges, the corresponding pair is
in its kernel; injectivity forces the pair and hence that vector to zero.
This proves genuine tangent-plane disjointness. No transversality chart
or start data is supplied as an input.

The final theorem (`:62–80`) converts the actual Euclidean derivative
injections into manifold differential immersions and consumes the proved
start-chart construction. Its ordinary-fiber hypothesis is explicitly
`∀ y : ℂ, f y = d p → y = x`: it concerns the **entire external source**,
not a local injectivity neighborhood. The existing construction returns
the source chart, global smooth endpoint parameterization, whole chart
formula, regular derivative, transverse tangent plane, and complete
fiber uniqueness required by `StartData`. These outputs are not assumed.
Only pointwise differentiability of `d` at this start is needed here; the
result does not assert a global filling, properness, or a clearing move.

## Fresh kernel and public-declaration check

`evidence/verification.json` records official Lean **4.35.0**, fresh
compilation of both full sources into the independent
`evidence/objects` directory, and all **5** public declarations. Both
source logs are empty. The axiom queries return only
`Classical.choice`, `Quot.sound`, and `propext`. There are no private
helpers in these sources and no proof placeholders, new axioms, or
unresolved declarations. Both source hashes match the author freezes;
all **30** explicitly tracked source/object/config/checker/toolchain
hashes remain unchanged.

Author copies of both reviewed objects were excluded from every fallback
path. `LocalBoundaryLift` was additionally compiled using a strict
Mathlib/package/toolchain-only path with no project, DG, or research
objects. The Euclidean start source reuses the recorded cached endpoint
and general-position prerequisites. This is a complete independent
review and fresh build of the two reviewed sources, with an explicit
cached-dependency scope; it is not a full transitive-library rebuild.

Reproduce with `python3 research/whitney_exit/lift-start-peer-review/verify.py`
using an empty generated `evidence/objects` directory. Exact commands,
environments, excluded author paths, inventory, logs, all five axiom
queries, and before/after hashes are retained in `evidence/`.
