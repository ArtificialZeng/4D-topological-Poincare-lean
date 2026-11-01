# Author report: actual curved-torus phase reduction

This packet proves the three frozen targets in `CurvedPhaseTarget.lean`.
Its status is author compilation with mechanical gates; independent semantic
acceptance is pending and cannot be supplied by this author.

## Mathematical statements and proof dependencies

The physical statement preserves the same original cap, chart, room, insertion
data `L`, integer frequency and actual epsilon. The root's actual original-chart
torus incidence first gives the two genuine curved equations. The algebra then
factors both equations by `v`: the radial component is `v * phaseReduced.fst`
and the curved normal expression is `v * phaseReduced.snd`. Splitting `v=0`
before cancellation proves the whole-rectangle classification. The final
`actual_curved_phase_physical` internally supplies the root public producer;
it has no successful-incidence assumption.

The epsilon-zero uniqueness proof treats the phase as a point of `Circle`,
independently of integer frequency. From `chi(1-Re z)=1`, the actual cutoff
bounds and `Re z <= 1` imply `chi>0` and `Re z<=0`. The second equation, with
`beta.re=0` and `beta.im!=0`, gives `Im z = 2v(1-Re z)`. Since `v>=0` and
`Im z<=1`, one has `v<=1/2`. The actual closed low-cutoff formula gives
`chi=1`, hence `Re z=0`; the true circle square identity and nonnegative
imaginary part give `Im z=1`, then `v=1/2`. Equality with `Circle.exp(pi/2)`
uses its actual real and imaginary parts. The reverse implication substitutes
these values. This includes `v=0` and makes no global exponential-injectivity
claim. The specified `[0,2]` interval is preserved.

The explicit real lift uses `cos t` and `sin t` and is proved exactly equal to
the circle-phase equations. Its slice and joint epsilon/point smoothness are
actual `ContDiff real infinity` proofs using the real smooth cutoff. The cutoff
derivative at `1/2` follows from the actual amplitude product derivative and
the actual amplitude derivative at the closed endpoint. It does not assume
that the cutoff is constant on an open neighborhood of `1/2`. The actual chain
rule then gives the Frechet derivative

```
(a,b) |-> (-a, beta.im*a + 2*beta.im*b).
```

The determinant is calculated through an explicit basis and real 2-by-2
matrix. It equals `-2*beta.im` and is nonzero under `norm beta=1`, `beta.re=0`.

## Provenance and checking

Raw freeze: `b2a94e2209ae0479dfb243b881fcc76646711b6f`.
All nine files in this raw freeze remain byte-for-byte unchanged. The exact
physical proof packet is `eee687281336fe3d1984558d341c01e5cc171404` and the
selected actual providers are recorded in `VERIFICATION.json`. Root physical
raw source is separately checked at
`2fb383d0be51c6f33bb55505450c2b037cfde208`.

All owned source modules use the official Lean 4.35 wrapper with unchanged
240-second, 8-GiB and 8-million-heartbeat limits. Every ordinary failed build,
warning-bearing successful attempt, source snapshot, log and environment
snapshot remains retained. The final seven successful receipts, aggregate
counts, failure counters and exact source/object hashes are listed in
`VERIFICATION.json` and `HANDOFF.md`.

Final receipts are Target001, Algebra003, Zero001, Jet005, Physical001,
Main001 and Audit001: all exit zero with no warnings. The gate reports
ALL49/private0/generated14/closure34348/37suppliers/3exactraw/1literal/std3.
The final local source/object/receipt/Git binder passed for all seven owned
modules and fourteen selected provider modules.

There were thirteen official compiler invocations and five ordinary failed
attempts: Algebra001/002 (coordinate simplification and norm-square coercion)
and Jet001/002/003 (derivative instance conversion and endpoint normalization).
Jet004 compiled successfully with ten style warnings; its source snapshot and
complete log are retained. Jet005 applies the suggested sequencing changes and
is the final warning-free derivative source. There were zero guard hits and
no unchanged killed retry. No final-module rebuild remains pending.

The Lean gate enumerates all declarations from the seven owned modules,
including private/generated declarations, and checks standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), safe/nonpartial ownership and no
implementation substitution. It checks all three final producer types against
the exact frozen raw constants and the expanded physical literal type. Its
actual value-and-type closure traversal fails on unknown constants and unsafe
constants, checks axioms, and requires the named mathematical suppliers to
occur. The joint smoothness theorem is an explicit additional closure root.

The separate local binder checks current source, before/after receipt hashes,
retained source snapshots, logs, environment archives, wrapper and actual
first-resolved objects. It verifies the inherited provider order and guards,
no shadowing by these new modules, exact raw Git bytes, and selected actual
provider source/object/receipt/Git bindings. It neither executes nor rewrites
foreign verifier scripts.

Inherited official/dependency objects and the first providers for
`NativeInteriorCharts` and `CapPairingCompletionCharts` are pinned with explicit
limits. This is not a fresh rebuild of the full library or every inherited
compatibility object. No unrecognized closure constant is silently skipped.

## Scope

The result is a prerequisite for a later uniform small-epsilon parameter
implicit-function theorem plus compact exclusion. Neither that perturbation
theorem nor all-integer-frequency genuine curved-torus intersection counts is
proved here. This packet does not supply an independent Whitney framing,
integer-zero/Whitney/DET/Casson conclusions, or the original theorem. Old flat
added-source counts are not relabeled as genuine curved-torus counts. All
other proof/reference scopes and frozen checkpoints are unchanged.
